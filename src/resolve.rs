//! Call resolution: each call site to the in-repo functions it may reach.
//! An edge is exact when the target is determined by the name's binding (a local or imported
//! def, a method on `self`'s own class or its bases, a qualified path); it is a may edge when only
//! the method name is known (`obj.m()` with `obj` untyped), in which case every in-repo method of
//! that name is a candidate. A call with no in-repo candidate is external. `self.x.m()` is typed
//! when every assignment to `self.x` is a constructor call: an in-repo class gives exact edges,
//! a call outside the repository gives none. In a sweep, an edge between two repositories needs
//! a module path (an import or a qualified name); a match by name stays in the caller's repository.

use crate::facts::*;
use std::collections::{HashMap, HashSet};

pub struct Graph {
    /// caller, callee, call site, exact
    pub edges: Vec<(Id, Id, Id, bool)>,
    /// For each call site, its targets.
    pub targets: HashMap<Id, Vec<(Id, bool)>>,
    /// Positional offset of argument 0 in the callee's parameters (1 when `self` is bound).
    pub offset: HashMap<(Id, Id), u32>,
    /// Calls by a method name more than `MAX_DISPATCH` in-repo methods share, not followed.
    pub wide: usize,
    /// What code in each file can name: the bound on every pairing of two functions by name.
    pub reach: Reach,
}

/// What code in one file can name in another. Every rule that pairs two functions by name and
/// not by a resolved call (a double with the production code it stands in for) pairs only within
/// this bound. Code reaches its own repository and language. Rust code reaches its own Cargo
/// package and the packages it depends on (normal, dev and build, transitively) by the manifests
/// scanned; a Rust file under no scanned manifest belongs to the package its path implies (the
/// directory above `src/`, `tests/`, `benches/` or `examples/`), which reaches no other.
pub struct Reach {
    /// The package of each Rust file, by index into `closure`.
    package: Vec<Option<usize>>,
    /// The packages each package reaches, itself included.
    closure: Vec<HashSet<usize>>,
}

/// The directory of a repository-relative path; "" at the top.
fn dir_of(path: &str) -> &str {
    path.rsplit_once('/').map(|(d, _)| d).unwrap_or("")
}

/// `dir` joined with a relative path, `.` and `..` resolved; None when it climbs above the top.
fn join(dir: &str, rel: &str) -> Option<String> {
    let mut parts: Vec<&str> = dir.split('/').filter(|p| !p.is_empty()).collect();
    for p in rel.split(['/', '\\']) {
        match p {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            p => parts.push(p),
        }
    }
    Some(parts.join("/"))
}

/// Whether `path` lies under directory `dir` ("" is the top).
fn under(path: &str, dir: &str) -> bool {
    dir.is_empty() || path.strip_prefix(dir).is_some_and(|r| r.starts_with('/'))
}

/// The package a Rust path implies without a manifest: the directory above its `src/` (or
/// `tests/`, `benches/`, `examples/`) directory.
fn implied_package(path: &str) -> &str {
    let mut at = 0;
    for part in path.split('/') {
        // A directory of that name, never the file's own name.
        if matches!(part, "src" | "tests" | "benches" | "examples") && at + part.len() < path.len()
        {
            return path[..at].trim_end_matches('/');
        }
        at += part.len() + 1;
    }
    dir_of(path)
}

impl Reach {
    pub fn new(f: &Facts) -> Reach {
        // Packages by (repository, root directory); a workspace root alone holds no code.
        let mut roots: Vec<(Id, String)> = vec![];
        let mut index: HashMap<(Id, String), usize> = HashMap::new();
        let mut add = |roots: &mut Vec<(Id, String)>, repo: Id, root: &str| -> usize {
            *index.entry((repo, root.to_string())).or_insert_with(|| {
                roots.push((repo, root.to_string()));
                roots.len() - 1
            })
        };
        for m in f.packages.iter().filter(|m| !m.name.is_empty()) {
            let file = &f.files[m.file as usize];
            add(&mut roots, file.repo, dir_of(&file.path));
        }
        let manifest_roots = roots.len();
        let mut package = vec![None; f.files.len()];
        for (i, file) in f.files.iter().enumerate() {
            if file.lang != Lang::Rust {
                continue;
            }
            // The deepest manifest above the file, else the package its path implies.
            let owner = roots[..manifest_roots]
                .iter()
                .enumerate()
                .filter(|(_, (repo, root))| *repo == file.repo && under(&file.path, root))
                .max_by_key(|(_, (_, root))| root.len())
                .map(|(k, _)| k);
            package[i] = Some(match owner {
                Some(k) => k,
                None => add(&mut roots, file.repo, implied_package(&file.path)),
            });
        }
        // Dependency edges: by path, else through the workspace's own entry, else by name.
        let mut edges: Vec<Vec<usize>> = vec![vec![]; roots.len()];
        let by_root = |repo: Id, root: &str| index_of(&roots, repo, root);
        for m in f.packages.iter().filter(|m| !m.name.is_empty()) {
            let file = &f.files[m.file as usize];
            let dir = dir_of(&file.path);
            let Some(from) = by_root(file.repo, dir) else {
                continue;
            };
            for (name, path) in &m.deps {
                let via_workspace = || {
                    f.packages
                        .iter()
                        .filter(|w| {
                            let wf = &f.files[w.file as usize];
                            wf.repo == file.repo && under(&file.path, dir_of(&wf.path))
                        })
                        .find_map(|w| {
                            let wdir = dir_of(&f.files[w.file as usize].path);
                            w.workspace_deps
                                .iter()
                                .find(|(n, _)| n == name)
                                .and_then(|(_, p)| p.as_deref().and_then(|p| join(wdir, p)))
                        })
                };
                let target = path
                    .as_deref()
                    .and_then(|p| join(dir, p))
                    .or_else(via_workspace)
                    .and_then(|root| by_root(file.repo, &root));
                match target {
                    Some(t) => edges[from].push(t),
                    None => edges[from].extend(f.packages.iter().filter_map(|o| {
                        let of = &f.files[o.file as usize];
                        (o.name == *name && of.repo == file.repo)
                            .then(|| by_root(of.repo, dir_of(&of.path)))
                            .flatten()
                    })),
                }
            }
        }
        let closure = (0..roots.len())
            .map(|start| {
                let mut seen = HashSet::from([start]);
                let mut queue = vec![start];
                while let Some(p) = queue.pop() {
                    for &q in &edges[p] {
                        if seen.insert(q) {
                            queue.push(q);
                        }
                    }
                }
                seen
            })
            .collect();
        Reach { package, closure }
    }

    /// Whether code in file `from` can name an item of file `to`.
    pub fn reaches(&self, f: &Facts, from: Id, to: Id) -> bool {
        let (a, b) = (&f.files[from as usize], &f.files[to as usize]);
        if a.repo != b.repo || a.lang != b.lang {
            return false;
        }
        match (self.package[from as usize], self.package[to as usize]) {
            (Some(p), Some(q)) => self.closure[p].contains(&q),
            _ => true,
        }
    }
}

fn index_of(roots: &[(Id, String)], repo: Id, root: &str) -> Option<usize> {
    roots.iter().position(|(r, d)| *r == repo && d == root)
}

/// The most in-repo methods a call by name alone is taken to reach.
pub const MAX_DISPATCH: usize = 8;

pub fn class_of(f: &Facts, func: Id) -> Option<Id> {
    let mut cur = f.funcs[func as usize].parent;
    while let Some(p) = cur {
        if f.funcs[p as usize].kind == ScopeKind::Class {
            return Some(p);
        }
        cur = f.funcs[p as usize].parent;
    }
    None
}

/// The crate a Rust file belongs to: the path up to its `src/` directory (`tools/x/src/a.rs` is
/// in `tools/x`).
fn crate_of(path: &str) -> &str {
    path.rfind("/src/")
        .map(|i| &path[..i])
        .or_else(|| path.starts_with("src/").then_some(""))
        .unwrap_or(path)
}

pub fn module_of_func(f: &Facts, func: Id) -> Id {
    let mut cur = func;
    while let Some(p) = f.funcs[cur as usize].parent {
        cur = p;
    }
    cur
}

pub fn build(f: &Facts) -> Graph {
    let mut by_name: HashMap<&str, Vec<Id>> = HashMap::new();
    let mut methods: HashMap<(&str, &str), Vec<Id>> = HashMap::new();
    let mut classes: HashMap<&str, Vec<Id>> = HashMap::new();
    let mut top: HashMap<(Id, &str), Id> = HashMap::new();
    let mut nested: HashMap<(Id, &str), Id> = HashMap::new();
    let mut subclasses: HashMap<&str, Vec<&str>> = HashMap::new();
    for (i, func) in f.funcs.iter().enumerate() {
        let i = i as Id;
        match func.kind {
            ScopeKind::Class => {
                classes.entry(&func.name).or_default().push(i);
                for b in &func.bases {
                    subclasses
                        .entry(b.rsplit('.').next().unwrap_or(b))
                        .or_default()
                        .push(&func.name);
                }
            }
            ScopeKind::Function => {
                by_name.entry(&func.name).or_default().push(i);
                if let Some(c) = &func.class {
                    methods
                        .entry((c.as_str(), func.name.as_str()))
                        .or_default()
                        .push(i);
                }
                if let Some(p) = func.parent {
                    let pk = f.funcs[p as usize].kind;
                    if pk == ScopeKind::Module && func.class.is_none() {
                        top.insert((func.file, func.name.as_str()), i);
                    } else if pk == ScopeKind::Function {
                        nested.insert((p, func.name.as_str()), i);
                    }
                }
            }
            ScopeKind::Module => {}
        }
    }
    let mut imports: HashMap<(Id, &str), &str> = HashMap::new();
    for (file, local, target) in &f.imports {
        imports.insert((*file, local.as_str()), target.trim_start_matches('.'));
    }
    // Every dotted suffix of every module path, to its files: `a.b.c` is found as `c`, `b.c`, `a.b.c`.
    let mut module_index: HashMap<String, Vec<Id>> = HashMap::new();
    for (i, x) in f.files.iter().enumerate() {
        let m = x.module.replace("::", ".");
        let mut rest = m.as_str();
        loop {
            module_index
                .entry(rest.to_string())
                .or_default()
                .push(i as Id);
            match rest.split_once('.') {
                Some((_, r)) => rest = r,
                None => break,
            }
        }
    }
    // In a sweep two repositories can hold the same module path; the caller's own repository wins.
    let file_for_module = |m: &str, from: Id| -> Option<Id> {
        let repo = f.files[from as usize].repo;
        module_index
            .get(&m.replace("::", "."))?
            .iter()
            .min_by_key(|i| (f.files[**i as usize].repo != repo, **i))
            .copied()
    };
    // Methods of a class and its in-repo bases, nearest first.
    let lookup = |class: &str, name: &str| -> Vec<Id> {
        let mut seen = vec![class.to_string()];
        let mut queue = vec![class.to_string()];
        while let Some(c) = queue.pop() {
            if let Some(m) = methods.get(&(c.as_str(), name)) {
                return m.clone();
            }
            for cid in classes.get(c.as_str()).into_iter().flatten() {
                for b in &f.funcs[*cid as usize].bases {
                    let b = b.rsplit('.').next().unwrap_or(b).to_string();
                    if !seen.contains(&b) {
                        seen.push(b.clone());
                        queue.push(b);
                    }
                }
            }
        }
        vec![]
    };
    let overrides = |class: &str, name: &str| -> Vec<Id> {
        let mut out = vec![];
        let mut queue: Vec<&str> = subclasses.get(class).cloned().unwrap_or_default();
        let mut seen: Vec<&str> = vec![];
        while let Some(c) = queue.pop() {
            if seen.contains(&c) {
                continue;
            }
            seen.push(c);
            out.extend(methods.get(&(c, name)).cloned().unwrap_or_default());
            queue.extend(subclasses.get(c).cloned().unwrap_or_default());
        }
        out
    };
    let init_of = |class_name: &str| -> Vec<Id> {
        lookup(class_name, "__init__")
            .into_iter()
            .chain(lookup(class_name, "new"))
            .collect()
    };

    // The types an attribute `self.x` is given: every assignment is a constructor call (an in-repo
    // class, or a call to code outside the repository) or `None`. Any other value leaves it untyped.
    let call_at: HashMap<Id, &Call> = f.calls.iter().map(|c| (c.site, c)).collect();
    let mut attr_types: HashMap<(String, String), Option<Vec<String>>> = HashMap::new();
    for a in &f.assigns {
        let Some(attr) = a.target.strip_prefix("self.").filter(|x| !x.contains('.')) else {
            continue;
        };
        let func = f.sites[a.site as usize].func;
        let Some(cl) = class_of(f, func)
            .map(|k| f.funcs[k as usize].name.clone())
            .or_else(|| f.funcs[func as usize].class.clone())
        else {
            continue;
        };
        let text = a.value.text.trim();
        let entry = attr_types
            .entry((cl, attr.to_string()))
            .or_insert_with(|| Some(vec![]));
        if text == "None" {
            continue;
        }
        let top = a
            .value
            .calls
            .first()
            .and_then(|s| call_at.get(s))
            .filter(|c| text.starts_with(&format!("{}(", c.full)) && text.ends_with(')'));
        let kind = top.and_then(|c| {
            let n = c.full.rsplit('.').next().unwrap_or(&c.full);
            if classes.contains_key(n) {
                Some(n.to_string())
            } else if !by_name.contains_key(n) && !classes.contains_key(n) {
                Some(String::new()) // outside the repository
            } else {
                None
            }
        });
        match (entry.as_mut(), kind) {
            (Some(v), Some(k)) => {
                if !v.contains(&k) {
                    v.push(k);
                }
            }
            _ => *entry = None,
        }
    }
    // The attribute's types seen from `class` and its in-repo bases.
    let attr_type = |class: &str, attr: &str| -> Option<Vec<String>> {
        let mut queue = vec![class.to_string()];
        let mut seen = vec![];
        while let Some(c) = queue.pop() {
            if seen.contains(&c) {
                continue;
            }
            if let Some(t) = attr_types.get(&(c.clone(), attr.to_string())) {
                return t.clone();
            }
            for cid in classes.get(c.as_str()).into_iter().flatten() {
                queue.extend(
                    f.funcs[*cid as usize]
                        .bases
                        .iter()
                        .map(|b| b.rsplit('.').next().unwrap_or(b).to_string()),
                );
            }
            seen.push(c);
        }
        None
    };

    // Names whose value is known to come from code outside the repository, so `x.m()` reaches no
    // in-repo method of that name: a name every assignment of which is a call outside the repository
    // (`pattern = re.compile(..)`, in its function or at module level), and the loop variable over a
    // module-level collection whose every element is such a call (`for name, pattern in
    // PATTERNS.items()` with `PATTERNS = {"a": re.compile(..), ..}`).
    let external_call = |c: &Call| {
        let n = c.full.rsplit('.').next().unwrap_or(&c.full);
        !by_name.contains_key(n) && !classes.contains_key(n)
    };
    // (scope, name) to whether every assignment so far is an external value, a scope being the
    // function or, at module level, the module.
    let mut direct: HashMap<(Id, &str), bool> = HashMap::new();
    let mut collection: HashMap<(Id, &str), bool> = HashMap::new();
    for a in &f.assigns {
        if a.target.contains('.') {
            continue;
        }
        let scope = f.sites[a.site as usize].func;
        let text = a.value.text.trim();
        let calls: Vec<&Call> = a
            .value
            .calls
            .iter()
            .filter_map(|s| call_at.get(s).copied())
            .collect();
        let top_external = calls.first().is_some_and(|c| {
            text.starts_with(&format!("{}(", c.full)) && text.ends_with(')') && external_call(c)
        });
        let all_external = !calls.is_empty()
            && calls.iter().all(|c| external_call(c))
            && text.starts_with(['{', '[', '(']);
        let d = direct.entry((scope, a.target.as_str())).or_insert(true);
        *d &= top_external;
        let k = collection.entry((scope, a.target.as_str())).or_insert(true);
        *k &= all_external;
    }
    let mut external_names: std::collections::HashSet<(Id, String)> =
        std::collections::HashSet::new();
    for ((scope, name), ok) in &direct {
        if *ok && f.funcs[*scope as usize].kind != ScopeKind::Class {
            external_names.insert((*scope, name.to_string()));
        }
    }
    for l in f.loops.iter().filter(|l| !l.target.is_empty()) {
        let site = &f.sites[l.site as usize];
        if f.files[site.file as usize].lang != Lang::Python {
            continue;
        }
        let base = l
            .iter
            .trim_end_matches(".items()")
            .trim_end_matches(".values()");
        let module = module_of_func(f, site.func);
        if collection.get(&(module, base)).copied().unwrap_or(false)
            && !direct.contains_key(&(site.func, l.target.as_str()))
        {
            external_names.insert((site.func, l.target.clone()));
        }
    }
    let is_external_recv = |caller: Id, recv: &str| -> bool {
        !recv.contains(['.', ':'])
            && (external_names.contains(&(caller, recv.to_string()))
                || (!direct.contains_key(&(caller, recv))
                    && external_names.contains(&(module_of_func(f, caller), recv.to_string()))))
    };

    let mut g = Graph {
        edges: vec![],
        targets: HashMap::new(),
        offset: HashMap::new(),
        wide: 0,
        reach: Reach::new(f),
    };
    for c in &f.calls {
        let site = &f.sites[c.site as usize];
        let caller = site.func;
        let file = site.file;
        let lang = f.files[file as usize].lang;
        let class = class_of(f, caller)
            .map(|k| f.funcs[k as usize].name.clone())
            .or_else(|| f.funcs[caller as usize].class.clone());
        let mut out: Vec<(Id, bool)> = vec![];
        // Targets reached through a module path, the only edges allowed between repositories.
        let mut by_module: Vec<Id> = vec![];
        let mut bound_self = false;
        let recv = c.recv.as_str();
        let name = c.name.as_str();
        if recv.is_empty() {
            let mut cur = Some(caller);
            while let Some(s) = cur {
                if let Some(t) = nested.get(&(s, name)) {
                    out.push((*t, true));
                    break;
                }
                cur = f.funcs[s as usize]
                    .parent
                    .filter(|p| f.funcs[*p as usize].kind == ScopeKind::Function);
            }
            if out.is_empty()
                && let Some(t) = top.get(&(file, name))
            {
                out.push((*t, true));
            }
            if out.is_empty()
                && classes
                    .get(name)
                    .is_some_and(|v| v.iter().any(|k| f.funcs[*k as usize].file == file))
            {
                out.extend(init_of(name).into_iter().map(|t| (t, true)));
                bound_self = true;
            }
            if out.is_empty()
                && let Some(target) = imports.get(&(file, name))
            {
                let (m, n) = target.rsplit_once('.').unwrap_or(("", target));
                if let Some(mf) = file_for_module(m, file)
                    && let Some(t) = top.get(&(mf, n))
                {
                    out.push((*t, true));
                    by_module.push(*t);
                } else if classes.contains_key(n) {
                    out.extend(init_of(n).into_iter().map(|t| (t, true)));
                    bound_self = true;
                }
            }
            if out.is_empty() && lang == Lang::Rust {
                // A bare name reaches a function of the caller's own crate; another crate's
                // function is reached through a `use` path, resolved above.
                let krate = crate_of(&f.files[file as usize].path);
                let cands: Vec<Id> = by_name
                    .get(name)
                    .cloned()
                    .unwrap_or_default()
                    .into_iter()
                    .filter(|t| {
                        let tf = &f.funcs[*t as usize];
                        tf.class.is_none() && crate_of(&f.files[tf.file as usize].path) == krate
                    })
                    .collect();
                let exact = cands.len() == 1;
                out.extend(cands.into_iter().map(|t| (t, exact)));
            }
        } else if matches!(recv, "self" | "cls" | "super()" | "Self") {
            if let Some(cl) = &class {
                let found = if recv == "super()" {
                    classes
                        .get(cl.as_str())
                        .into_iter()
                        .flatten()
                        .flat_map(|k| f.funcs[*k as usize].bases.clone())
                        .flat_map(|b| lookup(b.rsplit('.').next().unwrap_or(&b), name))
                        .collect()
                } else {
                    lookup(cl, name)
                };
                out.extend(found.into_iter().map(|t| (t, true)));
                if recv != "super()" {
                    for t in overrides(cl, name) {
                        if !out.iter().any(|(x, _)| *x == t) {
                            out.push((t, false));
                        }
                    }
                }
                bound_self = lang == Lang::Python && recv != "Self";
            }
        } else if let Some(types) = recv
            .strip_prefix("self.")
            .filter(|x| !x.contains('.') && lang == Lang::Python)
            .and_then(|attr| class.as_deref().and_then(|cl| attr_type(cl, attr)))
            .filter(|v| !v.is_empty())
        {
            // `self.x.m()` where every value `self.x` is given has a known type.
            for ty in types.iter().filter(|t| !t.is_empty()) {
                out.extend(lookup(ty, name).into_iter().map(|t| (t, true)));
                for t in overrides(ty, name) {
                    if !out.iter().any(|(x, _)| *x == t) {
                        out.push((t, false));
                    }
                }
            }
            bound_self = true;
        } else {
            let head = recv.split(['.', ':']).next().unwrap_or(recv);
            let module_target = imports
                .get(&(file, head))
                .copied()
                .map(str::to_string)
                .or_else(|| (lang == Lang::Rust).then(|| recv.to_string()));
            let mut done = false;
            if let Some(m) = module_target
                && let Some(mf) = file_for_module(
                    &format!("{}{}", m, recv[head.len()..].replace("::", ".")),
                    file,
                )
                && let Some(t) = top.get(&(mf, name))
            {
                out.push((*t, true));
                by_module.push(*t);
                done = true;
            }
            let type_name = recv.rsplit(['.', ':']).next().unwrap_or(recv);
            if !done && classes.contains_key(type_name)
                || (!done && lang == Lang::Rust && methods.contains_key(&(type_name, name)))
            {
                let found = lookup(type_name, name);
                if !found.is_empty() {
                    out.extend(found.into_iter().map(|t| (t, true)));
                    done = true;
                }
            }
            if !done && lang == Lang::Python && is_external_recv(caller, recv) {
                done = true; // the receiver is a value from outside the repository
            }
            if !done {
                let here = &f.files[file as usize];
                let cands: Vec<Id> = by_name
                    .get(name)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|&t| {
                        let tf = &f.funcs[t as usize];
                        let there = &f.files[tf.file as usize];
                        tf.class.is_some() && there.repo == here.repo && there.lang == lang
                    })
                    .collect();
                // A name many methods share says nothing about the target; following every one
                // would make the graph quadratic. Such calls are counted and reported.
                if cands.len() > MAX_DISPATCH {
                    g.wide += 1;
                } else {
                    out.extend(cands.into_iter().map(|t| (t, false)));
                }
                bound_self = lang == Lang::Python;
            }
        }
        // An edge stays in the caller's language, and in its repository (and for Rust its crate)
        // unless a module path resolved it.
        let here = &f.files[file as usize];
        out.retain(|(t, _)| {
            let there = &f.files[f.funcs[*t as usize].file as usize];
            let local = there.repo == here.repo
                && (lang != Lang::Rust || crate_of(&there.path) == crate_of(&here.path));
            there.lang == lang && (local || by_module.contains(t))
        });
        for (t, exact) in &out {
            g.edges.push((caller, *t, c.site, *exact));
            let first = f.funcs[*t as usize].params.first().map(|p| p.name.as_str());
            if bound_self && matches!(first, Some("self") | Some("cls")) {
                g.offset.insert((c.site, *t), 1);
            }
        }
        g.targets.insert(c.site, out);
    }
    g
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang;

    /// Facts of a tree of (path, text), as the loader absorbs them.
    fn facts(files: &[(&str, &str)]) -> Facts {
        let mut f = Facts::default();
        for (rel, text) in files {
            let l = lang::lang_of(std::path::Path::new(rel)).unwrap();
            f.absorb(lang::extract(rel, text, l));
        }
        f
    }

    fn file(f: &Facts, path: &str) -> Id {
        f.files.iter().position(|x| x.path == path).unwrap() as Id
    }

    #[test]
    fn reach_follows_the_cargo_graph_and_nothing_else() {
        let f = facts(&[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"tools/*\"]\n\n[workspace.dependencies]\nshared = { path = \"tools/shared\" }\n",
            ),
            (
                "tools/app/Cargo.toml",
                "[package]\nname = \"app\"\n\n[dependencies]\nlib = { path = \"../lib\" }\n\n[dev-dependencies]\nshared = { workspace = true }\n",
            ),
            (
                "tools/lib/Cargo.toml",
                "[package]\nname = \"lib\"\n\n[target.'cfg(unix)'.dependencies]\nbase = \"0.1\"\n",
            ),
            ("tools/base/Cargo.toml", "[package]\nname = \"base\"\n"),
            ("tools/shared/Cargo.toml", "[package]\nname = \"shared\"\n"),
            ("tools/other/Cargo.toml", "[package]\nname = \"other\"\n"),
            ("tools/app/src/main.rs", "fn main() {}\n"),
            ("tools/app/tests/flow.rs", "fn t() {}\n"),
            ("tools/lib/src/lib.rs", "pub fn run() {}\n"),
            ("tools/base/src/lib.rs", "pub fn run() {}\n"),
            ("tools/shared/src/lib.rs", "pub fn run() {}\n"),
            ("tools/other/src/lib.rs", "pub fn run() {}\n"),
            ("loose/src/a.rs", "pub fn run() {}\n"),
            ("loose/tests/b.rs", "fn t() {}\n"),
            ("py/app.py", "def run():\n    pass\n"),
        ]);
        let r = Reach::new(&f);
        let reaches = |a: &str, b: &str| r.reaches(&f, file(&f, a), file(&f, b));
        let test = "tools/app/tests/flow.rs";
        // Its own package, a path dependency, its dependency's dependency by name, and a
        // workspace dependency.
        assert!(reaches(test, "tools/app/src/main.rs"));
        assert!(reaches(test, "tools/lib/src/lib.rs"));
        assert!(reaches(test, "tools/base/src/lib.rs"));
        assert!(reaches(test, "tools/shared/src/lib.rs"));
        // Never a package it does not depend on, nor back up the graph, nor another language.
        assert!(!reaches(test, "tools/other/src/lib.rs"));
        assert!(!reaches("tools/lib/src/lib.rs", "tools/app/src/main.rs"));
        assert!(!reaches(test, "py/app.py"));
        // Without a manifest a path implies its package, which reaches no other.
        assert!(reaches("loose/tests/b.rs", "loose/src/a.rs"));
        assert!(!reaches("loose/tests/b.rs", "tools/lib/src/lib.rs"));
        assert_eq!(implied_package("tools/x/src/a/b.rs"), "tools/x");
        assert_eq!(implied_package("src/main.rs"), "");
        assert_eq!(implied_package("tools/x/tests.rs"), "tools/x");
    }
}

#[cfg(test)]
mod receiver_types {
    use super::*;
    use crate::lang::extract;

    const SRC: &str = r#"import re

PATTERNS = {
    "a": re.compile(r"x"),
    "b": re.compile(r"y"),
}
MIXED = {"a": re.compile(r"x"), "b": Local()}
ONE = re.compile(r"z")


class Local:
    def search(self, text):
        return text


def over_items(text):
    for name, pattern in PATTERNS.items():
        if pattern.search(text):
            return name


def over_values(text):
    for pattern in PATTERNS.values():
        pattern.search(text)


def over_mixed(text):
    for name, thing in MIXED.items():
        thing.search(text)


def local_compile(text):
    rx = re.compile(r"q")
    return rx.search(text)


def reassigned(text, other):
    rx = re.compile(r"q")
    rx = other
    return rx.search(text)


def module_global(text):
    return ONE.search(text)


def untyped(obj, text):
    return obj.search(text)
"#;

    /// The in-repo targets of the `search` call made in function `func`.
    fn targets(func: &str) -> Vec<(Id, bool)> {
        let f = extract("pkg/m.py", SRC, Lang::Python);
        let g = build(&f);
        let call = f
            .calls
            .iter()
            .find(|c| {
                c.name == "search" && f.funcs[f.sites[c.site as usize].func as usize].name == func
            })
            .unwrap_or_else(|| panic!("no search call in {func}"));
        g.targets[&call.site].clone()
    }

    #[test]
    fn a_loop_variable_over_a_collection_of_outside_calls_reaches_nothing_in_the_repository() {
        assert!(targets("over_items").is_empty());
        assert!(targets("over_values").is_empty());
    }

    #[test]
    fn a_name_bound_to_an_outside_call_reaches_nothing_in_the_repository() {
        assert!(targets("local_compile").is_empty());
        assert!(targets("module_global").is_empty());
    }

    #[test]
    fn a_collection_holding_an_in_repo_value_still_dispatches_by_name() {
        assert!(!targets("over_mixed").is_empty());
    }

    #[test]
    fn a_name_assigned_anything_else_still_dispatches_by_name() {
        assert!(!targets("reassigned").is_empty());
        assert!(!targets("untyped").is_empty());
    }
}
