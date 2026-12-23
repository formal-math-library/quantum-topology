/-
The functions `x / (x ^ 2 + ε ^ 2)` of self-adjoint elements.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Regularised inverses of self-adjoint elements

For `ε > 0` the element `k = C / (C ^ 2 + ε ^ 2)` of a self-adjoint `C` writes `C` as `C k C` plus
the small element `ε ^ 2 k`, and depends on `C` in a Lipschitz way.

* `CStarAlgebra.exists_regularization`: such a family of elements.
-/

noncomputable section

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- **Regularised inverse.** To each self-adjoint `C` belongs a self-adjoint `k C` of norm at most
`ε⁻¹` in every closed star subalgebra containing `C`, with `C = C (k C) C + ε ^ 2 k C`, and
`C ↦ ε ^ 2 k C` is Lipschitz with constant `2`. -/
theorem exists_regularization {ε : ℝ} (hε : 0 < ε) :
    ∃ k : A → A, ∀ C, IsSelfAdjoint C →
      IsSelfAdjoint (k C) ∧ ‖k C‖ ≤ ε⁻¹ ∧ C = C * k C * C + ε ^ 2 • k C ∧
      (∀ D, IsSelfAdjoint D → ‖ε ^ 2 • k C - ε ^ 2 • k D‖ ≤ 2 * ‖C - D‖) ∧
      ∀ S : StarSubalgebra ℂ A, IsClosed (S : Set A) → C ∈ S → k C ∈ S := by
  set f : ℝ → ℝ := fun x => x / (x ^ 2 + ε ^ 2)
  set g : ℝ → ℝ := fun x => (x ^ 2 + ε ^ 2)⁻¹
  have hden : ∀ x : ℝ, 0 < x ^ 2 + ε ^ 2 := fun x => by positivity
  have hfc : Continuous f := continuous_id.div (by fun_prop) fun x => (hden x).ne'
  have hgc : Continuous g := (continuous_id.pow 2 |>.add continuous_const).inv₀
    fun x => (hden x).ne'
  have hf : ∀ C : A, ‖cfc f C‖ ≤ ε⁻¹ := fun C => norm_cfc_le (by positivity) fun x _ => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden x), div_le_iff₀ (hden x), inv_mul_eq_div,
      le_div_iff₀ hε]
    nlinarith [sq_nonneg (|x| - ε), sq_abs x, abs_nonneg x]
  have hg : ∀ C : A, ‖cfc g C‖ ≤ (ε ^ 2)⁻¹ := fun C => norm_cfc_le (by positivity) fun x _ => by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hden x).le)]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg x))
  have hCg : ∀ C : A, IsSelfAdjoint C → C * cfc g C = cfc f C ∧ cfc g C * C = cfc f C ∧
      cfc g C * (C * C + ε ^ 2 • 1) = 1 ∧ (C * C + ε ^ 2 • 1) * cfc g C = 1 := by
    intro C hC
    have hsq : Continuous fun x : ℝ => x ^ 2 + ε ^ 2 := by fun_prop
    have hid : cfc (fun x : ℝ => x) C = C := cfc_id' ℝ C
    have hden' : cfc (fun x : ℝ => x ^ 2 + ε ^ 2) C = C * C + ε ^ 2 • 1 := by
      rw [cfc_add_const (ε ^ 2) (fun x : ℝ => x ^ 2) C, cfc_pow (fun x : ℝ => x) 2 C, hid, sq C,
        Algebra.algebraMap_eq_smul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc C * cfc g C = cfc (fun x : ℝ => x) C * cfc g C := by rw [hid]
        _ = cfc (fun x : ℝ => x * g x) C :=
          (cfc_mul (fun x : ℝ => x) g C continuous_id.continuousOn hgc.continuousOn).symm
        _ = cfc f C := cfc_congr fun x _ => by simp [f, g, div_eq_mul_inv]
    · calc cfc g C * C = cfc g C * cfc (fun x : ℝ => x) C := by rw [hid]
        _ = cfc (fun x : ℝ => g x * x) C :=
          (cfc_mul g (fun x : ℝ => x) C hgc.continuousOn continuous_id.continuousOn).symm
        _ = cfc f C := cfc_congr fun x _ => by simp [f, g, div_eq_inv_mul]
    · rw [← hden', ← cfc_mul g (fun x : ℝ => x ^ 2 + ε ^ 2) C hgc.continuousOn hsq.continuousOn,
        ← cfc_one ℝ C]
      exact cfc_congr fun x _ => inv_mul_cancel₀ (hden x).ne'
    · rw [← hden', ← cfc_mul (fun x : ℝ => x ^ 2 + ε ^ 2) g C hsq.continuousOn hgc.continuousOn,
        ← cfc_one ℝ C]
      exact cfc_congr fun x _ => mul_inv_cancel₀ (hden x).ne'
  refine ⟨fun C => cfc f C, fun C hC => ⟨cfc_predicate f C, hf C, ?_, fun D hD => ?_,
    fun S hS hCS => cfc_mem (hs := hS) f hCS⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := hCg C hC
    calc C = C * (cfc g C * (C * C + ε ^ 2 • 1)) := by rw [h3, mul_one]
      _ = C * cfc f C * C + ε ^ 2 • cfc f C := by
        rw [mul_add, mul_smul_comm, mul_one, ← mul_assoc (cfc g C) C C, h2, mul_add,
          mul_smul_comm, h1, mul_assoc]
  · obtain ⟨h1, h2, h3, -⟩ := hCg C hC
    obtain ⟨h5, h6, -, h8⟩ := hCg D hD
    have key : cfc f C - cfc f D =
        cfc f C * (D - C) * cfc f D + ε ^ 2 • (cfc g C * (C - D) * cfc g D) := by
      calc cfc f C - cfc f D
          = cfc g C * (C * (D * D + ε ^ 2 • 1) - (C * C + ε ^ 2 • 1) * D) * cfc g D := by
            rw [mul_sub, sub_mul, ← mul_assoc (cfc g C) (C * C + ε ^ 2 • 1), h3, one_mul, h5,
              ← mul_assoc (cfc g C) C, h2, mul_assoc (cfc f C), h8, mul_one]
        _ = cfc g C * C * (D - C) * (D * cfc g D) +
              ε ^ 2 • (cfc g C * (C - D) * cfc g D) := by
            simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
              smul_sub, mul_one, one_mul, mul_assoc]
            abel
        _ = _ := by rw [h2, h5]
    rw [← smul_sub, key, norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
    have h1' : ‖cfc f C * (D - C) * cfc f D‖ ≤ ε⁻¹ * ‖C - D‖ * ε⁻¹ := by
      rw [norm_sub_rev C D]
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hf C) (norm_nonneg _))) (hf D) (norm_nonneg _) (by positivity))
    have h2' : ‖ε ^ 2 • (cfc g C * (C - D) * cfc g D)‖ ≤
        ε ^ 2 * ((ε ^ 2)⁻¹ * ‖C - D‖ * (ε ^ 2)⁻¹) := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hg C) (norm_nonneg _))) (hg D) (norm_nonneg _)
        (by positivity)))
        (sq_nonneg ε)
    calc ε ^ 2 * ‖cfc f C * (D - C) * cfc f D + ε ^ 2 • (cfc g C * (C - D) * cfc g D)‖
        ≤ ε ^ 2 * (ε⁻¹ * ‖C - D‖ * ε⁻¹ + ε ^ 2 * ((ε ^ 2)⁻¹ * ‖C - D‖ * (ε ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1' h2')) (sq_nonneg ε)
      _ = 2 * ‖C - D‖ := by field_simp; ring

end CStarAlgebra
