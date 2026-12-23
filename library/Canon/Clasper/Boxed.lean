/-
Claspers with boxes, after Habiro, Claspers and finite type invariants of links, §2.2.
-/
import Canon.Clasper.Graph

/-!
# Claspers

A clasper for a link is a surface decomposed into constituents of four kinds, leaves,
disk-leaves, nodes and boxes, and into edges, which are bands joining them.  A box, like a node,
is a disc with three incident ends which the link does not meet; what makes it a box is that one
of its three ends is singled out, its output end.  A clasper is therefore given here by the same
surface with its boxes counted as nodes, which is a graph clasper, together with the set of the
discs that are boxes and the output end of each box.

## Main definitions

* `Clasper.GraphClasper.endsAt`: the ends of the edges at a disc with three incident ends.
* `Clasper.BoxedClasper o γ`: claspers for `γ`, boxes allowed.
-/

open scoped Manifold

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The ends of edges at the disc `v` of a graph clasper that has three incident ends: an end is
a connected component of the intersection of an edge with the disc. -/
def GraphClasper.endsAt (G : GraphClasper o γ) (v : Fin G.numNodes) : Set (Set M) :=
  {A | ∃ (e : Fin G.numEdges) (x : M), x ∈ G.edge e ∩ G.node v ∧
    A = connectedComponentIn (G.edge e ∩ G.node v) x}

/-- A clasper for the set `γ` (in the source: a link) in the oriented manifold `(M, o)`: a compact
surface embedded in the interior of `M` and decomposed into leaves, disk-leaves, nodes, boxes and
edges.  The leaves are annuli, the disk-leaves, the nodes and the boxes are discs, and the edges
are bands; a leaf and a disk-leaf have one incident end of an edge, a node and a box have three,
and one of the three ends incident to a box is singled out, its output end; the other two are
its input ends.  The set `γ` does not meet the leaves, the nodes, the boxes and the edges, and
it crosses the disk-leaves transversely.

The data are a graph clasper, which is the surface with the boxes counted among the nodes, the
set `boxes` of those of its discs with three ends that are boxes, the others being the nodes of
the clasper, and for each box one of the ends of edges at it, its output end.

See more: habiro-claspers p.10
See more: habiro-claspers p.11
See more: habiro-claspers p.10 ; habiro-claspers p.11
Convention: the source's 3-manifolds are always oriented (its standing convention, §1.1, habiro-claspers p.6, 33-35), so `M` has an orientation `o`, which enters only through the charts of the underlying graph clasper; the surface is not oriented; boxes and nodes are numbered together, `boxes` tells them apart. -/
structure BoxedClasper (o : Manifold.Orientation I M) (γ : Set M) extends GraphClasper o γ where
  /-- The discs with three incident ends that are boxes; the others are nodes. -/
  boxes : Set (Fin numNodes)
  /-- The output end of a box. -/
  outputEnd : boxes → Set M
  /-- The output end of a box is one of the ends of edges at the box. -/
  outputEnd_mem : ∀ v : boxes, outputEnd v ∈ toGraphClasper.endsAt v

end Clasper
