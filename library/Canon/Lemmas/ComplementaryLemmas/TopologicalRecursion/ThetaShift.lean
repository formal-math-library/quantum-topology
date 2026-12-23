/-
The argument of the theta functions for a form with simple poles.
-/
import Canon.Lemmas.FurtherNotions.ThetaModular

/-!
# The argument of the theta functions for a form with simple poles

The non-perturbative kernel with the points `o` and `p` compares the partition functions of `v du`
and `v du + ħ dS`.  The form `dS` has no integrals over the cycles `A`, and over the cycles `B` its
integrals are `2 π i c`, where `c` is the integral of the holomorphic forms from `o` to `p`.  So the
argument of the theta functions moves by `c`, up to periods.  It would not if the cycles `A` and `B`
were interchanged.

## Main results

* `ComplementaryLemmas.ThetaShift.exists_thetaArgument_add`: the argument moves by `c`.
* `ComplementaryLemmas.ThetaShift.not_exists_thetaArgument_swap`: it does not for the interchanged cycles.
-/

noncomputable section

open Complex Matrix TopologicalRecursion FurtherNotions.ThetaCell
open scoped Real

namespace ComplementaryLemmas.ThetaShift

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- If the integrals over the cycles `B` grow by `2 π i ħ c`, the argument of the theta functions
moves by `c`, up to periods. -/
theorem exists_thetaArgument_add (hτ : IsUnit (τ.map im).det) (a b c : Fin g → ℂ) {ħ : ℂ}
    (hħ : ħ ≠ 0) : ∃ m n : Fin g → ℤ, thetaArgument τ a (b + (2 * π * I * ħ) • c) ħ =
      thetaArgument τ a b ħ + c + cell τ (fun i => m i) fun i => n i := by
  obtain ⟨m, n, h⟩ := exists_thetaArgument_eq hτ a b ħ
  obtain ⟨m', n', h'⟩ := exists_thetaArgument_eq hτ a (b + (2 * π * I * ħ) • c) ħ
  have hc : (2 * π * I * ħ)⁻¹ • (b + (2 * π * I * ħ) • c - τ *ᵥ a) =
      (2 * π * I * ħ)⁻¹ • (b - τ *ᵥ a) + c := by
    have h0 : 2 * π * I * ħ ≠ 0 := mul_ne_zero two_pi_I_ne_zero hħ
    rw [add_sub_right_comm, smul_add, inv_smul_smul₀ h0]
  refine ⟨fun i => m' i - m i, fun i => n' i - n i, ?_⟩
  rw [h, h', hc, add_right_comm _ (cell τ _ _) c, add_assoc _ (cell τ _ _), cell_add]
  congr 2 <;> funext i <;> simp

/-- With the cycles `A` and `B` interchanged the argument does not move by `c`. -/
theorem not_exists_thetaArgument_swap : ¬ ∀ a b c : Fin 1 → ℂ, ∃ m n : Fin 1 → ℤ,
    thetaArgument !![I] (b + (2 * π * I) • c) a 1 =
      thetaArgument !![I] b a 1 + c + cell !![I] (fun i => m i) fun i => n i := by
  intro h
  have hτ : IsUnit ((!![I] : Matrix (Fin 1) (Fin 1) ℂ).map im).det := by simp
  let c : Fin 1 → ℝ := fun _ => 2⁻¹
  obtain ⟨m, n, h⟩ := h 0 0 fun i => c i
  obtain ⟨m₁, n₁, h₁⟩ := exists_thetaArgument_eq hτ (0 + (2 * π * I) • fun i => (c i : ℂ)) 0 1
  obtain ⟨m₂, n₂, h₂⟩ := exists_thetaArgument_eq hτ 0 0 1
  have e₁ : (2 * π * I * 1)⁻¹ • (0 - !![I] *ᵥ (0 + (2 * π * I) • fun i => (c i : ℂ))) =
      cell !![I] 0 c := by
    rw [zero_add, mulVec_smul, mul_one, zero_sub, smul_neg, inv_smul_smul₀ two_pi_I_ne_zero]
    simp [cell]
  have e₂ : (fun i => (c i : ℂ)) = cell !![I] c 0 := by
    funext i
    simp [cell]
  rw [h₁, h₂, e₁, e₂, mulVec_zero, sub_zero, smul_zero, zero_add, cell_add, cell_add, cell_add] at h
  have h2 := congrFun (cell_injective hτ h).1 0
  have h3 : ((2 * (m₁ 0 - m₂ 0 - m 0) : ℤ) : ℝ) = (1 : ℤ) := by
    have : (m₁ 0 : ℝ) = m₂ 0 + 2⁻¹ + m 0 := by simpa [c] using h2
    push_cast
    rw [this]
    ring
  have h4 := Int.cast_injective h3
  omega

end ComplementaryLemmas.ThetaShift
