/-
Undecided classes of the torus.
-/
import Canon.Lemmas.FerromagneticPoint.BestGuess
import Canon.Lemmas.FerromagneticPoint.TorusClasses

/-!
# An undecided class of the torus

If the likelihoods of two classes of boundary conditions are comparable with positive probability,
then the error of the boundary conditions is not small.

## Main result

* `AdditionalLemmas.RandomBond.le_wallError`: a lower bound for the error.
-/

open Finset TorusChain
open ComparisonTheorems.RandomBond
open scoped Classical
open ToricCode (edgeFaces)

namespace AdditionalLemmas.RandomBond

variable {L : ℕ} [NeZero L] {q κ : ℝ}

/-- The likelihood when no spin is told. -/
theorem toldWeight_empty (q : ℝ) (t : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    toldWeight (edgeFaces L) (fun _ => q) ∅ t = classWeight q (toEdgeEquiv L t) := by
  rw [toldWeight_eq_sum, classWeight]
  refine sum_congr (by ext; simp) fun σ _ => ?_
  rw [noise_eq_chainProb, map_add, toEdgeEquiv_cut]

/-- **An undecided class.** If the likelihoods of two classes of boundary conditions are comparable
with positive probability, then the error of the boundary conditions is not small. -/
theorem le_wallError (hq : 0 < q ∧ q < 1) (hκ : 0 < κ) {k : Fin 2 → ZMod 2} (hk : k ≠ 0)
    (h : κ ≤ ∑ t with κ * toldWeight (edgeFaces L) (fun _ => q) ∅ t ≤
      toldWeight (edgeFaces L) (fun _ => q) ∅ (t + seamBonds L k), noise (fun _ => q) t) :
    κ ^ 2 / (κ + 1) ≤ wallError L q := by
  have h₁ : κ ≤ ∑ z : Edge L → ZMod 2 with Unclear q (Real.log κ⁻¹) z, chainProb q z := by
    refine h.trans ?_
    simp only [sum_filter]
    rw [← Equiv.sum_comp (toEdgeEquiv L).toEquiv]
    refine sum_le_sum fun t _ => ?_
    have h₂ : 0 ≤ noise (fun _ => q) t := noise_nonneg (fun _ => hq.1.le) (fun _ => hq.2.le) t
    rw [noise_eq_chainProb] at h₂ ⊢
    split_ifs with h₃ h₄ h₄
    · exact le_rfl
    · refine absurd ⟨k, hk, ?_⟩ h₄
      rw [Real.exp_log (inv_pos.2 hκ), ← div_eq_inv_mul, le_div_iff₀' hκ]
      rw [toldWeight_empty, toldWeight_empty, map_add] at h₃
      exact h₃
    · exact h₂
    · exact le_rfl
  have h₂ := h₁.trans (sum_unclear_le_wallError hq.1 hq.2 _)
  rw [Real.exp_log (inv_pos.2 hκ), ← div_le_iff₀' (by positivity)] at h₂
  refine le_of_eq_of_le ?_ h₂
  field_simp

end AdditionalLemmas.RandomBond
