/-
The framings of the closure of the trivial braid.
-/
import Canon.Lemmas.Braid.ClosureFraming

/-!
# The linking matrix of the closure of the empty word

## Main results

* `Braid.linkingMatrix_self_nil`: its diagonal vanishes.
-/

open scoped Manifold ContDiff
open Metric unitInterval FundamentalGroup

noncomputable section

namespace Braid

open ClosedBraid Knot ReshetikhinTuraev

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} {f : Fin m → Fin n}

/-- The diagonal of the linking matrix of the closure of the empty word vanishes. -/
theorem linkingMatrix_self_nil (hf : ∀ k : Fin n, ∃! c : Fin m,
    (strandPerm ([] : List (Fin (n - 1) × Bool))).SameCycle (f c) k) (c : Fin m) :
    linkingMatrix ([] : List (Fin (n - 1) × Bool)) (Component.mk _ (f c))
      (Component.mk _ (f c)) = 0 := by
  choose lab hlab huniq using hf
  rw [linkingMatrix_self_eq_weightedExponent (fun k => ⟨lab k, hlab k, huniq k⟩)
    (lab := lab) (fun k => rfl)
    (fun c => (huniq (f c) c (Equiv.Perm.SameCycle.refl _ _)).symm) c, weightedExponent_nil]

end Braid

end
