/**
 * name: Boolean-Add Fixer
 * description: Removes residual artifacts from objects after using Boolean operators. It will remove added/overlapping artifacts and also fill-in any holes made in the object. In cases with heavy artifacting, you may need to manually edit or re-apply the Boolean-Add operator for an optimal result.
 * version: 1.0.0
 * author: jeffthor10
 */

// Optional tuning:
const PREVIEW_ONLY = false;              // set true to just log the plan without changing anything
const FLATTEN_TOLERANCE = 0.1;           // curve-to-polygon flattening accuracy
const DEGENERATE_FLOOR = 0.05;           // px^2 -- anything this small is always an artifact, excluded from analysis
const MIN_GAP_RATIO = 2.0;               // require at least this size multiple between artifact cluster and real cluster
const MIN_SAMPLES_FOR_GAP = 4;           // don't trust gap detection with fewer non-degenerate candidates than this
const CIRCULARITY_WARNING_THRESHOLD = 0.35; // holes below this (4*pi*area/perimeter^2) get flagged as possible merge artifacts

const { Document } = require('/document');
const { PolyCurve, Polygon } = require('/geometry');
const { DocumentCommand } = require('/commands');

function polygonAreaAndPerimeter(polygon) {
    const n = polygon.pointCount;
    let area = 0, perim = 0;
    const pts = [];
    for (let i = 0; i < n; i++) pts.push(polygon.getPoint(i));
    for (let i = 0; i < n; i++) {
        const p1 = pts[i], p2 = pts[(i + 1) % n];
        area += (p1.x * p2.y - p2.x * p1.y);
        perim += Math.hypot(p2.x - p1.x, p2.y - p1.y);
    }
    return { area: Math.abs(area) / 2, perim };
}

// Proper segment-intersection test (excluding shared endpoints) used to
// verify a contour is actually simple (non-self-crossing) after cleanup.
function segmentsIntersect(p1, p2, p3, p4) {
    function cross(o, a, b) { return (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x); }
    const d1 = cross(p3, p4, p1), d2 = cross(p3, p4, p2);
    const d3 = cross(p1, p2, p3), d4 = cross(p1, p2, p4);
    return ((d1 > 0 && d2 < 0) || (d1 < 0 && d2 > 0)) && ((d3 > 0 && d4 < 0) || (d3 < 0 && d4 > 0));
}

function countSelfIntersections(curve) {
    const polygon = new Polygon(curve.generatePolygon(FLATTEN_TOLERANCE));
    const n = polygon.pointCount;
    const pts = [];
    for (let i = 0; i < n; i++) pts.push(polygon.getPoint(i));
    let count = 0;
    for (let i = 0; i < n; i++) {
        const a1 = pts[i], a2 = pts[(i + 1) % n];
        for (let j = i + 2; j < n; j++) {
            if (i === 0 && j === n - 1) continue; // adjacent segments sharing the wrap-around vertex
            const b1 = pts[j], b2 = pts[(j + 1) % n];
            if (segmentsIntersect(a1, a2, b1, b2)) count++;
        }
    }
    return count;
}

function processNode(node) {
    let curvesInterface;
    try {
        curvesInterface = node.curvesInterface;
        if (!curvesInterface || !curvesInterface.isMutable) return;
    } catch (e) {
        return; // node type has no curves interface (e.g. raster, text frame, etc.)
    }

    const polyCurve = curvesInterface.polyCurve;
    if (polyCurve.curveCount < 2) return; // nothing to do -- only one sub-path total

    const infos = [];
    for (let i = 0; i < polyCurve.curveCount; i++) {
        const curve = polyCurve.at(i);
        const polygon = new Polygon(curve.generatePolygon(FLATTEN_TOLERANCE));
        const { area, perim } = polygonAreaAndPerimeter(polygon);
        const circularity = perim > 0 ? (4 * Math.PI * area) / (perim * perim) : 1;
        infos.push({ index: i, curve, area, circularity });
    }

    // Always protect the single largest sub-path -- the shape's main body.
    let maxArea = -1, maxIdx = -1;
    infos.forEach(info => { if (info.area > maxArea) { maxArea = info.area; maxIdx = info.index; } });

    const label = node.userDescription || node.defaultDescriptionForDisplay || "(unnamed)";
    const others = infos.filter(info => info.index !== maxIdx).sort((a, b) => a.area - b.area);
    const analysisSet = others.filter(o => o.area >= DEGENERATE_FLOOR);

    // Find the biggest multiplicative jump in area -- but only trust it with
    // enough candidates. With just a few holes, "the biggest gap" is often
    // just noise between otherwise-legitimate content, and can end up
    // deleting real design elements while leaving the actual artifact alone.
    let cutoffArea = -1;
    if (analysisSet.length >= MIN_SAMPLES_FOR_GAP) {
        const logs = analysisSet.map(o => Math.log(o.area));
        let bestGapLog = -Infinity, bestK = -1;
        for (let k = 0; k < logs.length - 1; k++) {
            const gap = logs[k + 1] - logs[k];
            if (gap > bestGapLog) { bestGapLog = gap; bestK = k; }
        }
        const gapRatio = bestK >= 0 ? Math.exp(bestGapLog) : 0;
        if (bestK >= 0 && gapRatio >= MIN_GAP_RATIO) {
            cutoffArea = analysisSet[bestK].area;
            console.log(`[${label}] detected gap at ${gapRatio.toFixed(2)}x between area ${cutoffArea.toFixed(3)} and ${analysisSet[bestK + 1].area.toFixed(3)}`);
        } else {
            console.log(`[${label}] no clear size gap found (best=${gapRatio.toFixed(2)}x, need ${MIN_GAP_RATIO}x) -- only removing degenerate slivers under ${DEGENERATE_FLOOR}px^2`);
        }
    } else {
        console.log(`[${label}] only ${analysisSet.length} non-degenerate candidate(s) (need ${MIN_SAMPLES_FOR_GAP}+) -- skipping size-gap detection, only removing degenerate slivers under ${DEGENERATE_FLOOR}px^2`);
    }

    let removedCount = 0;
    const keep = infos.filter(info => {
        if (info.index === maxIdx) return true;
        if (info.area < DEGENERATE_FLOOR || info.area <= cutoffArea) {
            console.log(`[${label}] ${PREVIEW_ONLY ? "would remove" : "removing"} sub-path #${info.index}: area=${info.area.toFixed(3)}px^2`);
            removedCount++;
            return false;
        }
        return true;
    });

    if (removedCount === 0) {
        console.log(`[${label}] no artifacts found`);
    }

    // Flag (never auto-delete) any surviving hole that is unusually thin or
    // elongated for a hole of its size. Real design holes (letter counters,
    // deliberate cutouts) are reasonably compact; a dot or similar small
    // isolated glyph piece swallowed by a botched boolean union typically
    // leaves behind a thin sliver-shaped gap that can be similar in AREA to
    // genuine holes (so the size-based logic above will keep it) but is
    // clearly distinguishable by shape. Auto-deleting it isn't safe either --
    // it would just swap one visible defect for another -- so this is
    // surfaced for manual review instead.
    keep.forEach(info => {
        if (info.index !== maxIdx && info.area >= DEGENERATE_FLOOR && info.circularity < CIRCULARITY_WARNING_THRESHOLD) {
            console.log(`[${label}] WARNING: sub-path #${info.index} (area=${info.area.toFixed(2)}, circularity=${info.circularity.toFixed(3)}) is unusually thin/elongated for a hole this size -- likely a merge artifact (e.g. an "i"/"j" dot partly swallowed by a boolean union), not a real design hole. This script won't delete it automatically since that could just create the opposite defect -- review and fix manually (e.g. redraw the dot, or re-run Boolean Add after adjusting the source geometry).`);
        }
    });

    if (PREVIEW_ONLY) {
        console.log(`[${label}] PREVIEW: would remove ${removedCount} of ${infos.length}, keep ${keep.length}`);
        return;
    }

    if (removedCount > 0) {
        const newPolyCurve = PolyCurve.create();
        keep.forEach(info => newPolyCurve.addCurve(info.curve));
        const cmd = DocumentCommand.createSetCurves(curvesInterface, newPolyCurve);
        doc.executeCommand(cmd);
        console.log(`[${label}] removed ${removedCount} artifact(s), ${keep.length} sub-path(s) remain`);
    }

    // Self-check: sub-path removal can only ever fix artifacts that exist as
    // their OWN separate sub-path. A rarer failure mode leaves corruption
    // baked directly into a single contour's own path as genuine geometric
    // self-intersections (visible as small notches/bites with no separate
    // hole sub-path to delete). Detect and flag that case rather than
    // silently reporting success when it's still present.
    const finalPolyCurve = node.polyCurve;
    let totalSelfIntersections = 0;
    for (let i = 0; i < finalPolyCurve.curveCount; i++) {
        totalSelfIntersections += countSelfIntersections(finalPolyCurve.at(i));
    }
    if (totalSelfIntersections > 0) {
        console.log(`[${label}] WARNING: ${totalSelfIntersections} self-intersection(s) remain in the contour geometry itself. These are not separate sub-paths and this script cannot remove them -- they'll need manual node editing or a re-run of Boolean Add in Affinity's UI.`);
    }
}

const doc = Document.current;
if (!doc) throw new Error("No current document");

const nodes = doc.selection.nodes;
if (nodes.length === 0) {
    console.log("Nothing selected -- select the shape(s) you want cleaned up first.");
} else {
    nodes.forEach(processNode);
}
