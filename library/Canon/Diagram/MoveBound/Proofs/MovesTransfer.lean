/-
Counted grid moves transfer pictures.
-/
import Canon.Diagram.MoveBound.Proofs.Transfers
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.MovesWithin

/-!
# Transfers along counted grid moves

Counted grid moves transfer pictures within the sum of their costs, one cost for each kind.

## Main results

* `LowDimensionalTopology.transfers_of_movesWithin`
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open GridPicture GridMoves

/-- **Counted grid moves transfer pictures** within the sum of their costs. -/
theorem transfers_of_movesWithin {N B C₁ C₂ C₃ a b c n m : ℕ} {G : Grid.Diagram n}
    {G' : Grid.Diagram m} (hB : pictureBound N ≤ B)
    (hcomm : ∀ {k : ℕ} {H H' : Grid.Diagram k}, k ≤ N → H.IsCommutation H' →
      Transfers C₁ B H H')
    (hcyc : ∀ {k : ℕ} {H H' : Grid.Diagram k}, k ≤ N → H.IsCyclicPermutation H' →
      Transfers C₂ B H H')
    (hstab : ∀ {k : ℕ} {H : Grid.Diagram k} {H' : Grid.Diagram (k + 1)}, k + 1 ≤ N →
      H.IsStabilization H' → Transfers C₃ B H H' ∧ Transfers C₃ B H' H)
    (h : MovesWithin N a b c G G') : Transfers (C₁ * a + C₂ * b + C₃ * c) B G G' := by
  induction h with
  | refl _ _ _ hn G => exact Transfers.refl ((pictureBound_mono hn).trans hB)
  | commutation h h' ih =>
    exact ((hcomm h'.le.1 h).trans ih).mono (le_of_eq (by ring))
  | cyclicPermutation h h' ih =>
    exact ((hcyc h'.le.1 h).trans ih).mono (le_of_eq (by ring))
  | stabilisation h h' ih =>
    exact ((hstab h'.le.1 h).1.trans ih).mono (le_of_eq (by ring))
  | destabilisation h hn h' ih =>
    exact ((hstab hn h).2.trans ih).mono (le_of_eq (by ring))

end LowDimensionalTopology
