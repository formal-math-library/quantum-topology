/-
The trace form on `sl₂(ℂ)` under conjugation.
-/
import Canon.CharacterVariety.GoldmanBracket.Adjoint
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Data.Complex.Basic

/-!
# The trace form on `sl₂(ℂ)`

## Main results

* `ComparisonTheorems.GoldmanBracket.smul_traceForm_apply`: a multiple of the trace form is `c tr (X Y)`.
* `ComparisonTheorems.GoldmanBracket.nondegenerate_smul_traceForm`: it is nondegenerate for `c ≠ 0`.
* `ComparisonTheorems.GoldmanBracket.smul_traceForm_adjoint`: it is invariant under conjugation.
-/

open LieAlgebra.SpecialLinear Matrix

namespace ComparisonTheorems.GoldmanBracket

/-- The value of a multiple of the trace form. -/
theorem smul_traceForm_apply (c : ℂ) (X Y : sl (Fin 2) ℂ) :
    (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) X Y = c * (X.1 * Y.1).trace := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, LieModule.traceForm_apply_apply]
  have h : ∀ Z : sl (Fin 2) ℂ, LieModule.toEnd ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ) Z = toLin' Z.1 :=
    fun Z => rfl
  rw [h, h, ← toLin'_mul, trace_toLin'_eq]

/-- A non-zero multiple of the trace form is nondegenerate. -/
theorem nondegenerate_smul_traceForm {c : ℂ} (hc : c ≠ 0) :
    (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)).Nondegenerate := by
  have key : ∀ X : sl (Fin 2) ℂ, (∀ Y : sl (Fin 2) ℂ, c * (X.1 * Y.1).trace = 0) → X = 0 := by
    intro X hX
    have h1 : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → (X.1 * Y).trace = 0 := fun Y hY =>
      (mul_eq_zero.1 (hX ⟨Y, hY⟩)).resolve_left hc
    have h2 := h1 !![0, 1; 0, 0] (by simp [trace_fin_two])
    have h3 := h1 !![0, 0; 1, 0] (by simp [trace_fin_two])
    have h4 := h1 !![1, 0; 0, -1] (by simp [trace_fin_two])
    have h5 : X.1.trace = 0 := X.2
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, mul_one, mul_neg, add_zero,
      zero_add] at h2 h3 h4 h5
    have h6 : X.1 0 0 = 0 := by linear_combination (h4 + h5) / 2
    have h7 : X.1 1 1 = 0 := by linear_combination (h5 - h4) / 2
    ext i j
    fin_cases i <;> fin_cases j
    exacts [h6, h3, h2, h7]
  refine ⟨fun X hX => key X fun Y => ?_, fun Y hY => key Y fun X => ?_⟩
  · rw [← smul_traceForm_apply]
    exact hX Y
  · rw [trace_mul_comm, ← smul_traceForm_apply]
    exact hY X

/-- The trace form is invariant under conjugation. -/
theorem smul_traceForm_adjoint (c : ℂ) (A : SpecialLinearGroup (Fin 2) ℂ) (X Y : sl (Fin 2) ℂ) :
    (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) (adjoint A X) (adjoint A Y) =
      (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) X Y := by
  have h : A⁻¹.1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  rw [smul_traceForm_apply, smul_traceForm_apply]
  show c * (A.1 * X.1 * A⁻¹.1 * (A.1 * Y.1 * A⁻¹.1)).trace = _
  rw [show A.1 * X.1 * A⁻¹.1 * (A.1 * Y.1 * A⁻¹.1) = A.1 * (X.1 * Y.1 * A⁻¹.1) by
    simp only [mul_assoc]
    rw [← mul_assoc A⁻¹.1, h, one_mul], trace_mul_comm, mul_assoc, h, mul_one]

end ComparisonTheorems.GoldmanBracket
