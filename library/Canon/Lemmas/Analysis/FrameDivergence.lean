/-
The divergence of the vectors of a moving frame for the volume of the frame.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The divergence of a moving frame

For a moving frame `q 0, q 1, q 2` of `ℝ³` with brackets `[q j, q k] = ∑ m, c j k m • q m`, the
divergence of `q k` for the volume of the frame, of density `|det q|⁻¹`, is the trace
`∑ j, c j k j`.

## Main results

* `frameDet`: the determinant of a moving frame.
* `sum_fderiv_inv_abs_frameDet_mul`: the divergence formula.
-/

open scoped ContDiff

noncomputable section

/-- The determinant of three vector fields of `ℝ³`. -/
def frameDet (q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det (Matrix.of fun k i => q k y i)

variable {q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {z : EuclideanSpace ℝ (Fin 3)}

/-- The determinant of a moving frame, expanded. -/
theorem frameDet_eq (q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    frameDet q = fun y => q 0 y 0 * q 1 y 1 * q 2 y 2 - q 0 y 0 * q 1 y 2 * q 2 y 1 -
      q 0 y 1 * q 1 y 0 * q 2 y 2 + q 0 y 1 * q 1 y 2 * q 2 y 0 + q 0 y 2 * q 1 y 0 * q 2 y 1 -
      q 0 y 2 * q 1 y 1 * q 2 y 0 :=
  funext fun y => by simp [frameDet, Matrix.det_fin_three]

/-- The determinant of smooth vector fields is smooth. -/
theorem contDiffOn_frameDet {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hq : ∀ k, ContDiffOn ℝ ∞ (q k) U) : ContDiffOn ℝ ∞ (frameDet q) U := by
  have h : ∀ k i, ContDiffOn ℝ ∞ (fun y => q k y i) U := fun k i => (contDiffOn_piLp 2).1 (hq k) i
  rw [frameDet_eq]
  exact (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

/-- The derivative of the determinant of a moving frame: one row at a time. -/
theorem fderiv_frameDet (hq : ∀ k, DifferentiableAt ℝ (q k) z) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (frameDet q) z v = ∑ j, Matrix.det
      (Matrix.updateRow (Matrix.of fun k i => q k z i) j fun i => fderiv ℝ (q j) z v i) := by
  have h : ∀ k i, HasFDerivAt (fun y => q k y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (q k) z)) z := fun k i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z (hq k).hasFDerivAt
  have hd : HasFDerivAt (fun y => q 0 y 0 * q 1 y 1 * q 2 y 2 - q 0 y 0 * q 1 y 2 * q 2 y 1 -
      q 0 y 1 * q 1 y 0 * q 2 y 2 + q 0 y 1 * q 1 y 2 * q 2 y 0 + q 0 y 2 * q 1 y 0 * q 2 y 1 -
      q 0 y 2 * q 1 y 1 * q 2 y 0) _ z :=
    (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
      (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
        (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
  rw [frameDet_eq, hd.fderiv]
  simp [Fin.sum_univ_three, Matrix.det_fin_three]
  ring

/-- The rows of the derivatives along themselves give the trace times the determinant. -/
theorem sum_det_updateRow_apply (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∑ j, Matrix.det (Q.updateRow j fun i =>
        A (WithLp.toLp 2 (Q j) : EuclideanSpace ℝ (Fin 3)) i) =
      (∑ i, A (EuclideanSpace.basisFun (Fin 3) ℝ i) i) * Q.det := by
  have hv : ∀ j i, A (WithLp.toLp 2 (Q j) : EuclideanSpace ℝ (Fin 3)) i =
      ∑ m, Q j m * A (EuclideanSpace.basisFun (Fin 3) ℝ m) i := fun j i => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (WithLp.toLp 2 (Q j))]
    simp [Fin.sum_univ_three]
  simp only [hv]
  simp [Fin.sum_univ_three, Matrix.det_fin_three]
  ring

/-- Replacing a row by a combination of the rows multiplies the determinant by one coefficient. -/
theorem det_updateRow_sum_smul (Q : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) (j : Fin 3) :
    Matrix.det (Q.updateRow j fun i => ∑ m, a m * Q m i) = a j * Q.det := by
  fin_cases j <;> simp [Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

/-- **The divergence of a moving frame for its volume.** -/
theorem sum_fderiv_inv_abs_frameDet_mul (hq : ∀ k, DifferentiableAt ℝ (q k) z)
    (hdet : frameDet q z ≠ 0) {c : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hc : ∀ j k, fderiv ℝ (q k) z (q j z) - fderiv ℝ (q j) z (q k z) = ∑ m, c j k m • q m z)
    (k : Fin 3) :
    ∑ i, fderiv ℝ (fun y => |frameDet q y|⁻¹ * q k y i) z
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      |frameDet q z|⁻¹ * ∑ j, c j k j := by
  set D := frameDet q z with hD
  set Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i => q k z i with hQ
  have hdd : DifferentiableAt ℝ (frameDet q) z := by
    have h : ∀ k i, DifferentiableAt ℝ (fun y => q k y i) z := fun k i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z (hq k)
    rw [frameDet_eq]
    fun_prop
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fderiv ℝ (frameDet q) z with hL
  have hρ : HasFDerivAt (fun y => |frameDet q y|⁻¹) (-(|D|⁻¹ / D) • L) z := by
    have habs : HasFDerivAt (fun y => |frameDet q y|) ((|D| / D) • L) z := by
      refine (hdd.hasFDerivAt.abs hdet).congr_fderiv ?_
      rcases lt_or_gt_of_ne hdet with h | h
      · rw [← hD, sign_neg h, abs_of_neg h, neg_div, div_self hdet]
        simp [hL]
      · rw [← hD, sign_pos h, abs_of_pos h, div_self hdet]
        simp [hL]
    refine ((hasDerivAt_inv (abs_ne_zero.2 hdet)).comp_hasFDerivAt z habs).congr_fderiv ?_
    rw [smul_smul]
    congr 1
    have : |D| ≠ 0 := abs_ne_zero.2 hdet
    field_simp
  have hqi : ∀ i, HasFDerivAt (fun y => q k y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (q k) z)) z := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z (hq k).hasFDerivAt
  have hterm : ∀ i, fderiv ℝ (fun y => |frameDet q y|⁻¹ * q k y i) z
      (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      |D|⁻¹ * fderiv ℝ (q k) z (EuclideanSpace.basisFun (Fin 3) ℝ i) i -
        |D|⁻¹ / D * (q k z i * L (EuclideanSpace.basisFun (Fin 3) ℝ i)) := fun i => by
    rw [(hρ.fun_mul (hqi i)).fderiv]
    simp [hD]
    ring
  have hLq : ∑ i, q k z i * L (EuclideanSpace.basisFun (Fin 3) ℝ i) = L (q k z) := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (q k z)]
    simp
  have hL' : L (q k z) = (∑ i, fderiv ℝ (q k) z (EuclideanSpace.basisFun (Fin 3) ℝ i) i) * D -
      (∑ j, c j k j) * D := by
    rw [hL, fderiv_frameDet hq, ← hQ]
    have hsplit : ∀ j, Matrix.det (Q.updateRow j fun i => fderiv ℝ (q j) z (q k z) i) =
        Matrix.det (Q.updateRow j fun i =>
          fderiv ℝ (q k) z (WithLp.toLp 2 (Q j) : EuclideanSpace ℝ (Fin 3)) i) - c j k j * D := by
      intro j
      have hsum : (fun i => fderiv ℝ (q k) z (q j z) i) = (fun i => fderiv ℝ (q j) z (q k z) i) +
          fun i => ∑ m, c j k m * Q m i := by
        funext i
        have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u i) (hc j k)
        simp [Fin.sum_univ_three] at h
        simp [hQ, Fin.sum_univ_three]
        linarith
      change _ = Matrix.det (Q.updateRow j fun i => fderiv ℝ (q k) z (q j z) i) - _
      rw [hsum, Matrix.det_updateRow_add, det_updateRow_sum_smul]
      exact (eq_sub_iff_add_eq.2 rfl)
    simp only [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sum_det_updateRow_apply]
    rfl
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hLq, hL']
  field_simp
  ring
