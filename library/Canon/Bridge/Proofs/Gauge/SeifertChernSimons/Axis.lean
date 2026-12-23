import Canon.Other.Proofs.Lemmas.Manifold.PureGauge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The diagonal axis of `su(2)`

## Main definitions and results

* `Gauge.suAxis`: the matrix `diag (i, -i)`; `Gauge.diagonalRotation`: the circle of its exponentials.
* `Gauge.hasFDerivAt_axisRotation_comp`, `Gauge.conjTranspose_mul_self_axisRotation`.
-/

noncomputable section

open Matrix

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Gauge

/-- The diagonal axis of `su(2)`. -/
def suAxis : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The exponential of `s` times the axis. -/
def diagonalRotation (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos s : ℂ) + Real.sin s * Complex.I, 0; 0, (Real.cos s : ℂ) - Real.sin s * Complex.I]

theorem diagonalRotation_zero : diagonalRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalRotation]

theorem diagonalRotation_add (a b : ℝ) : diagonalRotation (a + b) = diagonalRotation a * diagonalRotation b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalRotation, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Real.cos_add,
      Real.sin_add] <;>
    ring

theorem diagonalRotation_int_mul_pi (k : ℤ) : diagonalRotation (k * Real.pi) = ((-1 : ℝ) ^ k) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalRotation, Real.sin_int_mul_pi, Real.cos_int_mul_pi]

theorem conjTranspose_mul_self_axisRotation (s : ℝ) : (diagonalRotation s)ᴴ * diagonalRotation s = 1 := by
  have h := Real.sin_sq_add_cos_sq s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalRotation, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
    (try constructor) <;> linarith

theorem suAxis_mul_axisRotation (s : ℝ) : suAxis * diagonalRotation s = diagonalRotation s * suAxis := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalRotation, suAxis, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem conjTranspose_axisRotation_conj_suAxis (s : ℝ) :
    (diagonalRotation s)ᴴ * suAxis * diagonalRotation s = suAxis := by
  rw [mul_assoc, suAxis_mul_axisRotation, ← mul_assoc, conjTranspose_mul_self_axisRotation,
    one_mul]

theorem trace_suAxis_mul_self : Matrix.trace (suAxis * suAxis) = -2 := by
  norm_num [suAxis, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem conjTranspose_suAxis : suAxisᴴ = -suAxis := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suAxis]

theorem trace_suAxis : Matrix.trace suAxis = 0 := by
  simp [suAxis, Matrix.trace, Fin.sum_univ_two]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of the exponential along a function. -/
theorem hasFDerivAt_axisRotation_comp {φ : V → ℝ} {φ' : V →L[ℝ] ℝ} {y : V}
    (h : HasFDerivAt φ φ' y) (i j : Fin 2) :
    HasFDerivAt (fun z => diagonalRotation (φ z) i j)
      (φ'.smulRight ((diagonalRotation (φ y) * suAxis) i j)) y := by
  have hC := Complex.ofRealCLM.hasFDerivAt.comp y h.cos
  have hS := (Complex.ofRealCLM.hasFDerivAt.comp y h.sin).mul_const Complex.I
  fin_cases i <;> fin_cases j
  · refine (hC.add hS).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [diagonalRotation, suAxis, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    constructor <;> ring
  · exact (hasFDerivAt_const (0 : ℂ) y).congr_fderiv (ContinuousLinearMap.ext fun w => by
      simp [diagonalRotation, suAxis, Matrix.mul_apply, Fin.sum_univ_two])
  · exact (hasFDerivAt_const (0 : ℂ) y).congr_fderiv (ContinuousLinearMap.ext fun w => by
      simp [diagonalRotation, suAxis, Matrix.mul_apply, Fin.sum_univ_two])
  · refine (hC.sub hS).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [diagonalRotation, suAxis, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    constructor <;> ring

/-- The derivative of the exponential along a function, as a matrix. -/
theorem matrixDeriv_axisRotation_comp {φ : V → ℝ} {φ' : V →L[ℝ] ℝ} {y : V}
    (h : HasFDerivAt φ φ' y) (v : V) :
    Canon.matrixDeriv (fun z => diagonalRotation (φ z)) y v =
      φ' v • (diagonalRotation (φ y) * suAxis) := by
  ext i j
  simp [Canon.matrixDeriv, (hasFDerivAt_axisRotation_comp h i j).fderiv]

end Gauge

end
