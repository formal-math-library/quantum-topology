/-
The state graph of a Kauffman state of a link diagram.
-/
import Canon.Diagram.Circle
import Mathlib.Combinatorics.Graph.Basic

/-!
# State graphs

A state of a link diagram turns the diagram into a collection of circles.  Its state graph has
these circles as vertices and the crossings of the diagram as edges.  For an alternating diagram
the circles of the all-`A` state and of the all-`B` state bound the faces of the two colours of
the checkerboard colouring, and the two state graphs are the two checkerboard (Tait) graphs.

## Main definitions

* `Diagram.PD.stateGraph`: the state graph of a state, a multigraph on the circles of the state
  with the crossings as edges.
-/

namespace Diagram

namespace PD

/-- The state graph `G_σ` of a state `s` of a link diagram: a multigraph with one vertex for each
circle of the state and one edge for each crossing.  The smoothing replaces a crossing `c` by two
arcs, one through the dart `(c, 0)` and one through the opposite dart `(c, 2)`, and the edge `c`
joins the circles that contain these two arcs.  It is a loop when both arcs lie on one circle,
and several crossings between the same two circles give parallel edges.

See more: futer-kalfagianni-purcell-slopes p.2
Convention: as in `Diagram.PD.smooth`, a state has the value `true` at the crossings that get the `B`-smoothing, so the constant state `true` gives the all-`B` state graph and the constant state `false` the all-`A` state graph. -/
def stateGraph (D : PD) (s : D.State) : Graph (D.Circle s) (Fin D.numCrossings) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink c u v := s(u, v) = s(D.dartCircle s (c, 0), D.dartCircle s (c, 2))
  isLink_symm := by
    intro c _
    refine ⟨fun u v h => ?_⟩
    show s(v, u) = _
    rw [Sym2.eq_swap]
    exact h
  eq_or_eq_of_isLink_of_isLink := by
    intro c u v x y h h'
    have h2 : s(u, v) = s(x, y) := h.trans h'.symm
    rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact Or.inl h3
    · exact Or.inr h3
  edge_mem_iff_exists_isLink := by
    intro c
    exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => Set.mem_univ c⟩
  left_mem_of_isLink := by
    intro c u v _
    exact Set.mem_univ u

open scoped Graph

/-- Whether a crossing joins two given circles in the state graph can be decided. -/
instance instDecidableIsLinkStateGraph (D : PD) (s : D.State) (c : Fin D.numCrossings)
    (u v : D.Circle s) : Decidable ((D.stateGraph s).IsLink c u v) := by
  unfold stateGraph
  infer_instance

/-- Whether a circle is a vertex of the state graph can be decided. -/
instance instDecidableMemVertexSetStateGraph (D : PD) (s : D.State) (u : D.Circle s) :
    Decidable (u ∈ V(D.stateGraph s)) := by
  unfold stateGraph
  infer_instance

/-- Whether a crossing is an edge of the state graph can be decided. -/
instance instDecidableMemEdgeSetStateGraph (D : PD) (s : D.State) (c : Fin D.numCrossings) :
    Decidable (c ∈ E(D.stateGraph s)) := by
  unfold stateGraph
  infer_instance

end PD

end Diagram
