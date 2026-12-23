/-
Basic claspers, after Habiro, Claspers and finite type invariants of links, §2.1.
-/
import Canon.Clasper.Graph

/-!
# Basic claspers

A basic clasper is the simplest clasper: two annuli joined by a band.  Here it is a graph clasper
(`Clasper.GraphClasper`) for the empty set whose constituents are two leaves and which has one
edge.  The tests in `Sanity.lean` show that the surface of a basic clasper is an embedded copy of
a fixed pair of pants in the plane, with the two annuli and the band as its pieces.

## Main definitions

* `Clasper.GraphClasper.IsBasic C`: the graph clasper `C` for the empty set is a basic clasper.
-/

open scoped Manifold

namespace Clasper

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A basic clasper in the oriented manifold `(M, o)`: a graph clasper for the empty set that has
exactly two leaves and exactly one edge, and neither disk-leaves nor nodes.  The surface is then
the union of the two leaves, which are annuli, and of the edge, which is a band with one end on
each of the two leaves; it lies in the interior of `M` and carries no orientation.

See more: habiro-claspers p.7
See more: habiro-claspers p.4
See more: habiro-claspers p.7 -/
def IsBasic (C : GraphClasper o (∅ : Set M)) : Prop :=
  C.numLeaves = 2 ∧ C.numEdges = 1 ∧ C.numDiskLeaves = 0 ∧ C.numNodes = 0

end GraphClasper

end Clasper
