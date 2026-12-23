/-
What the tower bound on Reidemeister moves reduces to.
-/
import Canon.Diagram.MoveBound.Statements
import Canon.Diagram.MoveBound.Proofs.Chain
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Reductions of the Coward–Lackenby theorem

The theorem on the number of Reidemeister moves is a conjunction of a clause for oriented and one
for unoriented links.  Both follow from a bound for oriented links, in the shape
`LowDimensionalTopology.JoinedWithin`.

* `LowDimensionalTopology.reidemeisterMoves_le_of_oriented`: both clauses from the oriented tower bound.
-/

open scoped Manifold

namespace LowDimensionalTopology

open Diagram

/-- Diagrams `A` and `A'` are joined by at most `m` Reidemeister steps, the last diagram being
plane isotopic to `A'` with its directions. -/
def JoinedWithin {k : ℕ} (m : ℕ) (A A' : PlaneDiagram k) : Prop :=
  ∃ m' ≤ m, ∃ E : Fin (m' + 1) → PlaneDiagram k, E 0 = A ∧
    (∀ i : Fin m', (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
    (E (Fin.last m')).PlaneIsotopic A'

/-- **Both clauses from the oriented one.**  If connected diagrams of equivalent oriented links
with `N > 0` crossings together are joined within `exp⁽ᶜ^ᴺ⁾(N)` steps, then the upper bound of
Coward and Lackenby holds, for oriented and for unoriented links. -/
theorem reidemeisterMoves_le_of_oriented
    (hB : ∀ (k : ℕ) (A A' : PlaneDiagram k)
      (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      A.IsDiagramOf L → A'.IsDiagramOf L' → A.IsConnected → A'.IsConnected →
      0 < A.crossingNumber + A'.crossingNumber → L.Equivalent L' →
      JoinedWithin (iteratedExp ((10 ^ 1000000) ^ (A.crossingNumber + A'.crossingNumber))
        (A.crossingNumber + A'.crossingNumber)) A A')
    {k : ℕ} (L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D₁ D₂ : PlaneDiagram k) (hD₁ : D₁.IsDiagramOf L₁) (hD₂ : D₂.IsDiagramOf L₂)
    (hc₁ : D₁.IsConnected) (hc₂ : D₂.IsConnected) (n : ℕ)
    (hn : D₁.crossingNumber + D₂.crossingNumber = n) (hpos : 0 < n) :
    (L₁.Equivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).PlaneIsotopic D₂) ∧
    (L₁.UnorientedEquivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).UnorientedPlaneIsotopic D₂) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst hn
    exact hB k D₁ D₂ L₁ L₂ hD₁ hD₂ hc₁ hc₂ hpos h
  · exact exists_steps_unoriented_of_oriented (B := fun N => iteratedExp ((10 ^ 1000000) ^ N) N)
      hB hD₁ hD₂ hc₁ hc₂ hn hpos h

end LowDimensionalTopology
