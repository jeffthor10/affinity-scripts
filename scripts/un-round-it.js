/**
 * name: Un-Round It
 * description: Returns rounded corners back to their original sharp corner shape. Works on corners that were rounded with the Corner Tool, it also works on shapes converted to curves and even compound shapes too! Select the shape and it will Un-Round every non-sharp corner, or select individual corners or adjacent nodes to Un-Round specific corners. It also removes redundant nodes and handles left behind, but doesn't alter the shape in any other way.
 * version: 1.0.0
 * author: jeffthor10
 */

'use strict';

const { CompoundCommandBuilder, DocumentCommand } = require('/commands.js');
const { Document } = require('/document.js');
const { CurveBuilder, PolyCurve, CurveCornerType } = require('/geometry.js');
const { SubSelectionType } = require('/selections.js');

const DEG = Math.PI / 180;
const OPT = { edgeTol: 12 * DEG, minAngle: 10 * DEG };

const sub = (a, b) => ({ x: a.x - b.x, y: a.y - b.y });
const cross = (a, b) => a.x * b.y - a.y * b.x;
const len = v => Math.hypot(v.x, v.y);
const dist = (a, b) => Math.hypot(b.x - a.x, b.y - a.y);
const samePoint = (a, b) => Math.abs(a.x - b.x) < 1e-6 && Math.abs(a.y - b.y) < 1e-6;
function unit(v) { const l = len(v); return l < 1e-9 ? null : { x: v.x / l, y: v.y / l }; }
function wrapAngle(a) { if (!isFinite(a)) return 0; while (a > Math.PI) a -= 2 * Math.PI; while (a <= -Math.PI) a += 2 * Math.PI; return a; }
function bezPoint(s, t) {
    const u = 1 - t, a = u * u * u, b = 3 * u * u * t, c = 3 * u * t * t, d = t * t * t;
    return { x: a * s.p0.x + b * s.c1.x + c * s.c2.x + d * s.p3.x, y: a * s.p0.y + b * s.c1.y + c * s.c2.y + d * s.p3.y };
}
function bezDeriv(s, t) {
    const u = 1 - t;
    return {
        x: 3 * (u * u * (s.c1.x - s.p0.x) + 2 * u * t * (s.c2.x - s.c1.x) + t * t * (s.p3.x - s.c2.x)),
        y: 3 * (u * u * (s.c1.y - s.p0.y) + 2 * u * t * (s.c2.y - s.c1.y) + t * t * (s.p3.y - s.c2.y))
    };
}
function derivDir(s, t) {
    for (let k = 0; k < 8; ++k) {
        const tt = t < 0.5 ? Math.min(0.5, t + k * 0.004) : Math.max(0.5, t - k * 0.004);
        const d = unit(bezDeriv(s, tt));
        if (d) return d;
    }
    return unit(sub(s.p3, s.p0));
}
function analyseSegment(s, edgeTol) {
    const chord = dist(s.p0, s.p3);
    const N = 20;
    let L = 0, prev = s.p0;
    for (let i = 1; i <= N; ++i) { const q = bezPoint(s, i / N); L += dist(prev, q); prev = q; }
    const dead = L < 1e-4;
    let straight = false, dir0 = null, dir1 = null;
    if (chord > 1e-6) {
        const d = unit(sub(s.p3, s.p0));
        const dev = q => Math.abs(cross(sub(q, s.p0), d));
        straight = Math.max(dev(s.c1), dev(s.c2)) <= 1e-3 * chord + 1e-4;
        if (straight) { dir0 = d; dir1 = d; }
    }
    let h0 = 0, h1 = 0, turn = 0, absTurn = 0;
    if (!dead) {
        if (!straight) { dir0 = derivDir(s, 0); dir1 = derivDir(s, 1); }
        if (straight) { if (dir0) h0 = h1 = Math.atan2(dir0.y, dir0.x); }
        else {
            let last = null;
            for (let i = 0; i <= N; ++i) {
                const d = derivDir(s, i / N);
                if (!d) continue;
                const h = Math.atan2(d.y, d.x);
                if (last === null) h0 = h; else { const dh = wrapAngle(h - last); turn += dh; absTurn += Math.abs(dh); }
                last = h;
            }
            if (last !== null) h1 = last;
        }
    }
    const edge = !dead && !!dir0 && !!dir1 && (straight || absTurn <= edgeTol);
    return { chord, len: L, dead, straight, dir0, dir1, h0, h1, turn, absTurn, edge };
}
function findRuns(infos, closed) {
    const m = infos.length, runs = [];
    if (closed) {
        const start = infos.findIndex(x => x.edge);
        if (start < 0) return runs;
        let cur = [];
        for (let k = 1; k < m; ++k) {
            const idx = (start + k) % m;
            if (infos[idx].edge) { if (cur.length) runs.push(cur); cur = []; } else cur.push(idx);
        }
        if (cur.length) runs.push(cur);
    } else {
        let cur = [];
        for (let k = 0; k < m; ++k) {
            if (infos[k].edge) { if (cur.length && cur[0] > 0) runs.push(cur); cur = []; } else cur.push(k);
        }
    }
    return runs;
}
function evaluateRun(run, infos, pts, opt) {
    const m = infos.length, n = pts.length;
    const first = run[0], last = run[run.length - 1];
    const prevIdx = (first - 1 + m) % m, nextIdx = (last + 1) % m;
    const live = run.filter(j => !infos[j].dead);
    if (!live.length) return null;
    let net = 0, abs = 0;
    for (let q = 0; q < live.length; ++q) {
        const s = infos[live[q]];
        net += s.turn; abs += Math.abs(s.turn);
        if (q > 0) { const jump = wrapAngle(s.h0 - infos[live[q - 1]].h1); net += jump; abs += Math.abs(jump); }
    }
    const absNet = Math.abs(net);
    if (absNet < opt.minAngle || absNet > 170 * DEG) return null;
    if (abs - absNet > 8 * DEG + 0.15 * absNet) return null;
    const dIn = infos[prevIdx].dir1, dOut = infos[nextIdx].dir0;
    if (!dIn || !dOut) return null;
    const cr = cross(dIn, dOut);
    if (Math.abs(cr) < 1e-3 || Math.sign(cr) !== Math.sign(net)) return null;
    const P = pts[first].anchor, Q = pts[(last + 1) % n].anchor;
    const w = sub(Q, P);
    const t = cross(w, dOut) / cr;
    const u = -cross(dIn, w) / cr;
    const chord = len(w);
    if (!isFinite(t) || !isFinite(u)) return null;
    if (t < -1e-6 || u > 1e-6) return null;
    if (t > 4 * chord + 1e-6 || -u > 4 * chord + 1e-6) return null;
    return { first, last, prevIdx, nextIdx, C: { x: P.x + dIn.x * t, y: P.y + dIn.y * t } };
}
// selAnchors: null = whole curve (full clean-up); Set of anchor indices = only corners touching them.
function uncornerPts(pts, closed, opt, selAnchors) {
    const n0 = pts.length;
    if (n0 < 2) return null;
    const n = n0, m = closed ? n : n - 1;
    const segInfos = (P) => {
        const nn = P.length, mm = closed ? nn : nn - 1, o = [];
        for (let j = 0; j < mm; ++j) {
            const a = P[j], b = P[(j + 1) % nn];
            o.push(analyseSegment({ p0: a.anchor, c1: a.right, c2: b.left, p3: b.anchor }, opt.edgeTol));
        }
        return o;
    };
    const infos = segInfos(pts);
    const groups = [];
    if (n >= 3) for (const run of findRuns(infos, closed)) {
        const g = evaluateRun(run, infos, pts, opt);
        if (!g) continue;
        if (selAnchors) {
            let hit = false;
            const total = ((g.last - g.first + m) % m) + 2;
            for (let c = 0, k = g.first; c < total; ++c, k = (k + 1) % n) if (selAnchors.has(k)) { hit = true; break; }
            if (!hit) continue;
        }
        groups.push(g);
    }
    const owner = new Array(n).fill(null);
    for (const g of groups) {
        let k = g.first;
        const total = ((g.last - g.first + m) % m) + 2;
        for (let c = 0; c < total && c <= n; ++c, k = (k + 1) % n) owner[k] = g;
    }
    const out = [], cornerIdx = [];
    for (let i = 0; i < n; ++i) {
        const g = owner[i];
        if (g) {
            if (g.first !== i) continue;
            const C = g.C;
            cornerIdx.push(out.length);
            out.push({ anchor: C,
                left: infos[g.prevIdx].straight ? C : pts[g.first].left,
                right: infos[g.nextIdx].straight ? C : pts[(g.last + 1) % n].right });
        } else out.push({ anchor: pts[i].anchor, left: pts[i].left, right: pts[i].right });
    }
    let handles = 0;
    const retractSeg = (a, b) => {
        if (!samePoint(a.right, a.anchor)) { a.right = { x: a.anchor.x, y: a.anchor.y }; handles++; }
        if (!samePoint(b.left, b.anchor)) { b.left = { x: b.anchor.x, y: b.anchor.y }; handles++; }
    };
    {
        const nn = out.length, mm = closed ? nn : nn - 1;
        const inf = segInfos(out);
        if (selAnchors) {
            for (const c of cornerIdx) for (const j of [(c - 1 + nn) % nn, c]) {
                if (j >= mm || !inf[j] || !inf[j].straight) continue;
                retractSeg(out[j], out[(j + 1) % nn]);
            }
        } else {
            for (let j = 0; j < mm; ++j) if (inf[j].straight) retractSeg(out[j], out[(j + 1) % nn]);
        }
    }
    let removedMid = 0;
    if (!selAnchors) {
        for (let guard = 0, again = true; again && guard < 1000; ++guard) {
            again = false;
            const nn = out.length;
            if (nn < 3) break;
            const mm = closed ? nn : nn - 1;
            const inf = segInfos(out);
            for (let i = 0; i < nn && !again; ++i) {
                if (!closed && (i === 0 || i === nn - 1)) continue;
                const a = inf[(i - 1 + mm) % mm], b = inf[i % mm];
                if (!a || !b) continue;
                const prevN = out[(i - 1 + nn) % nn];
                const coincide = a.dead && samePoint(prevN.right, prevN.anchor) && samePoint(out[i].left, out[i].anchor);
                const mid = a.straight && b.straight && a.dir1 && b.dir0 && Math.abs(cross(a.dir1, b.dir0)) < 1e-3 && (a.dir1.x * b.dir0.x + a.dir1.y * b.dir0.y) > 0;
                if (mid || coincide) {
                    if (coincide) prevN.right = out[i].right;
                    out.splice(i, 1);
                    removedMid++; again = true;
                }
            }
        }
    }
    if (!groups.length && !handles && !removedMid) return null;
    return { pts: out, closed };
}
function decompose(curve) {
    const bez = curve.beziers.toArray();
    if (bez.length == 0) return null;
    const closed = curve.isClosed;
    const wraps = closed && samePoint(bez[bez.length - 1].end, bez[0].start);
    const pts = bez.map(b => ({ anchor: { x: b.start.x, y: b.start.y }, left: null, right: { x: b.c1.x, y: b.c1.y } }));
    if (!wraps) pts.push({ anchor: { x: bez[bez.length - 1].end.x, y: bez[bez.length - 1].end.y }, left: null, right: null });
    for (let i = 0; i < bez.length; ++i) pts[(i + 1) % pts.length].left = { x: bez[i].c2.x, y: bez[i].c2.y };
    for (const p of pts) { p.left ??= { x: p.anchor.x, y: p.anchor.y }; p.right ??= { x: p.anchor.x, y: p.anchor.y }; }
    return { pts, closed };
}
function rebuild(pts, closed) {
    const b = CurveBuilder.create().beginXY(pts[0].anchor.x, pts[0].anchor.y);
    const segments = closed ? pts.length : pts.length - 1;
    for (let i = 0; i < segments; ++i) {
        const p = pts[i], q = pts[(i + 1) % pts.length];
        b.addBezierXY(p.right.x, p.right.y, q.left.x, q.left.y, q.anchor.x, q.anchor.y);
    }
    if (closed) b.close();
    return b.createCurve();
}
// Corner-tool (live) radii -> None. onlyAnchors: wrapped anchor indices, or null for every corner.
function resetLiveCorners(curve, onlyAnchors, total) {
    let any = false;
    const cl = curve.clone();
    const closed = cl.isClosed;
    for (let i = 0; i < cl.pointCount + 1; ++i) {
        let cd; try { cd = cl.getCorner(i); } catch (e) { continue; }
        if (cd.type.value !== 0 && cd.radius > 0) {
            if (onlyAnchors && !onlyAnchors.has(closed ? i % total : i)) continue;
            try { cl.setCorner(i, { type: CurveCornerType.None, radius: 0 }, true); any = true; } catch (e) {}
        }
    }
    return any ? cl : null;
}
function processPoly(polyCurve, opt, selMap) {
    const poly = PolyCurve.create();
    let changed = false, ci = 0;
    for (const c of polyCurve) {
        const raw = selMap ? (selMap.get(ci) || null) : null;
        ci++;
        if (selMap && !raw) { poly.addCurve(c.clone()); continue; }
        // Affinity numbers nodes by point (3 per anchor) and the closing node of a closed curve repeats node 0.
        const total = Math.max(1, Math.round((c.pointCount - 1) / 3));
        const sel = raw ? new Set([...raw].map(a => c.isClosed ? a % total : a)) : null;
        let cur = c, did = false;
        const lc = resetLiveCorners(c, sel, total);
        if (lc) { cur = lc; did = true; }
        const d = decompose(cur);
        const r = d ? uncornerPts(d.pts, d.closed, opt, sel) : null;
        if (r) { cur = rebuild(r.pts, r.closed); did = true; }
        poly.addCurve(did ? cur : c.clone());
        changed = changed || did;
    }
    return changed ? poly : null;
}
function collect(node, acc) {
    if (node.isPolyCurveNode) acc.push(node);
    else { try { node.children.toArray().forEach(c => collect(c, acc)); } catch (e) {} }
    return acc;
}
function gatherTargets(doc) {
    const targets = [];
    const sel = doc.selection;
    for (let i = 0; i < sel.length; ++i) {
        const item = sel.at(i), node = item.node;
        if (!node) continue;
        if (node.isPolyCurveNode) {
            let ss = null;
            try { ss = item.getSubSelectionOfType(SubSelectionType.CurveNode); } catch (e) {}
            if (ss && !ss.isEmpty) {
                const map = new Map();
                for (const it of ss.items) {
                    if (!map.has(it.curveID)) map.set(it.curveID, new Set());
                    map.get(it.curveID).add(Math.round(it.nodeID / 3));
                }
                targets.push({ node, selMap: map });
            } else targets.push({ node, selMap: null });
        } else collect(node, []).forEach(n => targets.push({ node: n, selMap: null }));
    }
    return targets;
}

function main() {
    const doc = Document.current;
    if (!doc) { alert("This script requires an open document"); return; }
    const targets = gatherTargets(doc);
    if (!targets.length) { alert("Select one or more curves, compound shapes or corner nodes first"); return; }
    const cmds = [];
    for (const { node, selMap } of targets) {
        const poly = processPoly(node.polyCurve.clone(), OPT, selMap);
        if (poly) cmds.push(DocumentCommand.createSetCurves(node.curvesInterface, poly));
    }
    if (!cmds.length) { console.log('No rounded corners found'); return; }
    const b = CompoundCommandBuilder.create();
    cmds.forEach(c => b.addCommand(c));
    doc.executeCommand(b.createCommand(), false);
    console.log('Un-Round It: updated ' + cmds.length + ' curve layer(s)');
}
main();