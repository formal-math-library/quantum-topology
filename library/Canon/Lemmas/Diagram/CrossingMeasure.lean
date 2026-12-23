/-
The crossing measure by the connected components of the diagram.
-/
import Canon.Diagram.CrossingMeasure
import Canon.Lemmas.Diagram.Checkerboard
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The crossing measure and connected components

## Main result

* `Diagram.PD.crossingMeasure_eq`: the crossing measure of a diagram is the number of its vertices
  plus the number of its connected components minus one.
-/

namespace Diagram.PD

variable (D : PD)

/-- The crossing measure of a link diagram is the number of its vertices plus the number of its
connected components minus one.  Those with vertices are the components of the graph whose edges
are the arcs between crossings, and those without vertices are the loops. -/
theorem crossingMeasure_eq :
    D.crossingMeasure = D.numCrossings + ((Nat.card (SimpleGraph.fromRel fun c c' : D.Crossing =>
      ∃ i j, D.edge (c, i) = (c', j)).ConnectedComponent : ℤ) + D.loops) - 1 := by
  have hadj : ∀ c c' : D.Crossing, (∃ i j, D.edge (c, i) = (c', j)) ↔ D.Adj c c' := fun c c' =>
    ⟨fun ⟨i, j, h⟩ => ⟨i, congrArg Prod.fst h⟩, fun ⟨i, h⟩ => ⟨i, _, Prod.ext h rfl⟩⟩
  rw [crossingMeasure, numPieces_eq_card]
  congr 4
  refine Nat.card_congr (Quot.congrRight fun a b => ?_)
  rw [SimpleGraph.reachable_iff_reflTransGen]
  refine ⟨fun h => ?_, fun h => Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h⟩
  · induction h with
    | refl => exact .refl
    | @tail b c _ h ih =>
      by_cases e : b = c
      · exact e ▸ ih
      · exact ih.tail ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, .inl ((hadj b c).2 h)⟩)
  · rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
    · exact (hadj a b).1 h
    · exact D.adj_symm ((hadj b a).1 h)

end Diagram.PD
