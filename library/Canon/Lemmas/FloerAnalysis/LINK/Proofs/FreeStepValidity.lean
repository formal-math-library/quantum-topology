/-
Free stabilisations of admissible balanced diagrams are valid.
-/
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerHomology
import Canon.Lemmas.FloerAnalysis.INV.StabilisedAdmissible
import Canon.Lemmas.FloerAnalysis.LINK.BalancedFreeStep
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.StepValidity

/-!
# Validity along free stabilisations

A free stabilisation of an admissible diagram is admissible; with the balance of free steps this
makes the stabilisation of a balanced admissible diagram valid.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsFreeStep.isAdmissible`: admissibility.
-/

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {P : LinkPointed k} {Q : LinkPointed (k + 1)} {comp : Fin k → Fin r} {i : Fin k}

/-- A free stabilisation of an admissible diagram is admissible. -/
theorem IsFreeStep.isAdmissible (hQ : P.IsFreeStep i Q) (hP : P.D.IsAdmissible) :
    Q.D.IsAdmissible := by
  obtain ⟨ψ, O, h, e, he, -⟩ := hQ
  exact INV.isAdmissible_of_areDiffeomorphic (D := h.stabilised) (z := ∅) ⟨e, he, rfl⟩
    (INV.isAdmissible_stabilised h hP)

end FloerAnalysis.Link.LinkPointed

end
