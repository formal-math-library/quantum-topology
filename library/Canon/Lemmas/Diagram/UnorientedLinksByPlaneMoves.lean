/-
Two links are equivalent without directions exactly when their plane diagrams are.
-/
import Canon.Lemmas.Diagram.LinksByPlaneMoves
import Canon.Lemmas.Diagram.UnorientedMoveRelations

/-!
# Unoriented links and the moves of their plane diagrams

## Main results

* `Diagram.PlaneDiagram.unorientedReidemeisterEquivalent_iff_link`: Reidemeister's theorem for links
  without directions.
-/

open scoped Manifold

namespace Diagram.PlaneDiagram

/-- **Reidemeister's theorem for unoriented links.**  Two plane diagrams of links in `ℝ³` are
Reidemeister equivalent as diagrams without directions if and only if the links are equivalent as
unoriented links: isotopic after a new numbering of the components and the reversal of some of
them. -/
theorem unorientedReidemeisterEquivalent_iff_link {n : ℕ} {D D' : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L') :
    D.UnorientedReidemeisterEquivalent D' ↔ L.UnorientedEquivalent L' :=
  ⟨fun h => h.unorientedEquivalent hD hD', fun ⟨σ, ε, h⟩ =>
    (ReidemeisterEquivalent.unorientedReidemeisterEquivalent
      (.rel _ _ (.inl (planeIsotopic_reindex D σ)))).trans
        ((unorientedReidemeisterEquivalent_reorient _ ε).trans
          (((hD.reindex σ).reorient ε).reidemeisterEquivalent hD'
            h.equivalent).unorientedReidemeisterEquivalent)⟩

end Diagram.PlaneDiagram
