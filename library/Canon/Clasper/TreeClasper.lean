/-
Tree claspers for a link in an oriented 3-manifold and the admissible, strict and simple ones
among them, after Habiro, Claspers and finite type invariants of links, §3.1.
-/
import Canon.Clasper.Graph

/-!
# Tree claspers

A tree clasper is a graph clasper whose surface is connected and whose nodes and edges together
form a simply connected set: its constituents, joined by the edges, are the vertices of a tree,
with the leaves and the disk-leaves at the ends of the branches.

## Main definitions

* `Clasper.TreeClasper o γ`: the tree claspers for the set `γ` in the oriented manifold
  `(M, o)`, as graph claspers with the property `Clasper.GraphClasper.IsTree`.
* `Clasper.TreeClasper.IsAdmissible`: the tree clasper has a disk-leaf.
* `Clasper.TreeClasper.IsStrict`: it is admissible and has no leaves, so that every branch ends
  at a disk-leaf.
* `Clasper.TreeClasper.IsSimple`: it is strict and each disk-leaf meets `γ` in one point only.

For a graph clasper, which may have several components, `Clasper.GraphClasper.IsAdmissible` asks
for a disk-leaf in each component and `Clasper.GraphClasper.IsStrict` for that and no leaves.
On a tree clasper these agree with the properties defined here; the tests prove it.
-/

open scoped Manifold

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A tree clasper for the set `γ` (in the source: a link) in the oriented manifold `(M, o)`: a
graph clasper for `γ`, that is a clasper without boxes, which is connected and in which the nodes
and the edges together form a simply connected set.

See more: habiro-claspers p.18; habiro-claspers p.18 -/
structure TreeClasper (o : Manifold.Orientation I M) (γ : Set M) extends GraphClasper o γ where
  /-- The surface is connected, and the union of the nodes and the edges is simply connected. -/
  isTree : toGraphClasper.IsTree

namespace TreeClasper

variable {o : Manifold.Orientation I M} {γ : Set M}

/-- A tree clasper is admissible if it has at least one disk-leaf.

See more: habiro-claspers p.18
See more: habiro-claspers p.19; habiro-claspers p.18 -/
def IsAdmissible (T : TreeClasper o γ) : Prop :=
  0 < T.numDiskLeaves

/-- A tree clasper is strict if it is admissible and has no leaves.

See more: habiro-claspers p.18; habiro-claspers p.18 -/
def IsStrict (T : TreeClasper o γ) : Prop :=
  T.IsAdmissible ∧ T.numLeaves = 0

/-- A tree clasper for `γ` is simple, in full a simple strict tree clasper, if it is strict and
each of its disk-leaves meets `γ` in exactly one point.

See more: habiro-claspers p.18; habiro-claspers p.18 ; habiro-claspers p.11 -/
def IsSimple (T : TreeClasper o γ) : Prop :=
  T.IsStrict ∧ T.toGraphClasper.IsSimple

end TreeClasper

end Clasper
