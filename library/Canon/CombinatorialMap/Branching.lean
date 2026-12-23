import Canon.CombinatorialMap.Basic

/-!
# Trivalent maps and branchings

A cell decomposition of a surface is trivalent when three ends of edges meet at every vertex;
these are the cell decompositions dual to triangulations (in the wide sense, where a triangle may
meet itself along its sides). An orientation of the edges of a combinatorial map is recorded by
choosing, for each edge, the dart at which the edge starts.

## Main definitions

* `CombinatorialMapB.IsTrivalent`: every vertex has exactly three darts.
* `CombinatorialMapB.IsBranching`: an orientation of the edges in which no vertex is a source or
  a sink.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D]

/-- A combinatorial map is trivalent when every vertex has exactly three darts: turning three
times around a vertex brings each dart back to itself, and no dart is alone at its vertex. An
edge may have both its ends at the same vertex.

See more: standard textbooks -/
def IsTrivalent (M : CombinatorialMapB D V E F) : Prop :=
  ∀ d, M.rot (M.rot (M.rot d)) = d ∧ M.rot d ≠ d

instance instDecidableIsTrivalent [Fintype D] [DecidableEq D] (M : CombinatorialMapB D V E F) :
    Decidable M.IsTrivalent := by
  unfold IsTrivalent
  infer_instance

/-- A branching of a combinatorial map: an orientation of its edges for which no vertex is a
source or a sink. The orientation is given by the function `dir`, which sends each edge to the
dart at which the edge starts (its tail); a dart `d` leaves its vertex when `dir (M.edge d) = d`
and enters it otherwise. The conditions are that `dir e` is one of the two darts of `e`, and that
at every vertex some dart leaves and some dart enters. At a vertex with three darts this leaves
two kinds of vertices: one edge in and two out, or two in and one out.

On a trivalent map this is a branching of the dual triangulation in the usual sense: turning
each oriented edge by a quarter turn orients the sides of the triangles, and a vertex is a source
or a sink exactly when the sides of its triangle form an oriented cycle.

See more: standard textbooks
Convention: the orientation is stored as the tail dart of each edge; a dart of a loop leaves at one end and enters at the other. -/
def IsBranching (M : CombinatorialMapB D V E F) (dir : E → D) : Prop :=
  (∀ e, M.edge (dir e) = e) ∧
    ∀ v, (∃ d, M.vert d = v ∧ dir (M.edge d) = d) ∧ ∃ d, M.vert d = v ∧ dir (M.edge d) ≠ d

instance instDecidableIsBranching [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (M : CombinatorialMapB D V E F) (dir : E → D) :
    Decidable (M.IsBranching dir) := by
  unfold IsBranching
  infer_instance

end CombinatorialMapB
