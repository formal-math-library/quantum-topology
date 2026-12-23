/-
The direction of a vector of the complex plane of dimension two, as a point of the three-sphere.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The direction of a vector of `ℂ²`

A vector `w ≠ 0` of `ℂ²` has the real coordinates `(re w₀, im w₀, re w₁, im w₁)`; divided by the
length of `w` they are a point of the unit sphere of `ℝ⁴`, which depends smoothly on `w`.

## Main definitions

* `ComparisonTheorems.FramingNumber.realCoordinates`: the real coordinates, a linear equivalence.
* `ComparisonTheorems.FramingNumber.sphereDirection`: the direction of a vector.

## Main results

* `ComparisonTheorems.FramingNumber.sum_sq_sphereDirection`: it lies on the unit sphere.
* `ComparisonTheorems.FramingNumber.contDiffOn_sphereDirection`: it is smooth off the origin.
-/

open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The real coordinates `(re w₀, im w₀, re w₁, im w₁)` of a vector of `ℂ²`. -/
def realCoordinates : (Fin 2 → ℂ) ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => ![(w 0).re, (w 0).im, (w 1).re, (w 1).im]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun r w => by ext i; fin_cases i <;> simp
      invFun := fun y => ![⟨y 0, y 1⟩, ⟨y 2, y 3⟩]
      left_inv := fun w => by ext i; fin_cases i <;> rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl }

/-- The real coordinates, written out. -/
theorem realCoordinates_apply (w : Fin 2 → ℂ) :
    realCoordinates w = ![(w 0).re, (w 0).im, (w 1).re, (w 1).im] :=
  rfl

/-- The squares of the real coordinates add up to the squares of the absolute values. -/
theorem sum_sq_realCoordinates (w : Fin 2 → ℂ) :
    ∑ i, realCoordinates w i ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  rw [realCoordinates_apply, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  ring

/-- The squares of the absolute values of the entries of a vector other than zero have a positive
sum. -/
theorem sum_sq_norm_pos {w : Fin 2 → ℂ} (hw : w ≠ 0) : 0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  by_contra h
  have h0 := sq_nonneg ‖w 0‖
  have h1 := sq_nonneg ‖w 1‖
  have e : ‖w 0‖ ^ 2 = 0 ∧ ‖w 1‖ ^ 2 = 0 := ⟨by linarith, by linarith⟩
  simp only [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at e
  exact hw (funext (Fin.forall_fin_two.2 e))

/-- The direction of a vector of `ℂ²`: its real coordinates divided by its length.  At zero it is
zero. -/
def sphereDirection (w : Fin 2 → ℂ) : Fin 4 → ℝ :=
  (√(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2))⁻¹ • realCoordinates w

/-- The direction of a vector other than zero lies on the unit sphere. -/
theorem sum_sq_sphereDirection {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∑ i, sphereDirection w i ^ 2 = 1 := by
  have h := sum_sq_norm_pos hw
  simp only [sphereDirection, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [sum_sq_realCoordinates, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- The direction is smooth off the origin. -/
theorem contDiffOn_sphereDirection : ContDiffOn ℝ ∞ sphereDirection {0}ᶜ := by
  intro w hw
  have h : ContDiffAt ℝ ∞ (fun w : Fin 2 → ℂ => ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) w := by
    simp only [← sum_sq_realCoordinates]
    exact (ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ ℝ i).comp realCoordinates.contDiff).pow 2).contDiffAt
  exact (((h.sqrt (sum_sq_norm_pos hw).ne').inv
    (Real.sqrt_pos.2 (sum_sq_norm_pos hw)).ne').smul
      realCoordinates.contDiff.contDiffAt).contDiffWithinAt

end ComparisonTheorems.FramingNumber
