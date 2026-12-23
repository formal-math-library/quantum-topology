import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Rotations as two by two arrays

The rows of the rotation by an angle form a basis of the plane that depends smoothly on the angle.
A smooth angle that grows from zero to a number of whole turns turns such a basis all the way
round.

## Main definitions

* `CobordismLow.rotation2`: the rotation by an angle, as a two by two array.
* `CobordismLow.turns`: an angle growing from zero to a number of whole turns.
-/

open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The rotation of a pair of vectors by an angle, as a two by two array. -/
def rotation2 (t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![Real.cos t, Real.sin t], ![-Real.sin t, Real.cos t]]

/-- The rows of a rotation are linearly independent. -/
theorem linearIndependent_rotation2 (t : ℝ) : LinearIndependent ℝ (rotation2 t) := by
  refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  have := Real.sin_sq_add_cos_sq t
  constructor
  · linear_combination Real.cos t * h0 + Real.sin t * h1 - a * this
  · linear_combination -Real.sin t * h0 + Real.cos t * h1 - b * this

/-- A rotation depends smoothly on the angle. -/
theorem contDiff_rotation2 : ContDiff ℝ ∞ rotation2 := by
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [Real.contDiff_cos, Real.contDiff_sin, Real.contDiff_sin.neg, Real.contDiff_cos]

/-- The angle that grows from zero to `n` whole turns between the parameters `0` and `1`. -/
def turns (n : ℤ) (s : ℝ) : ℝ :=
  n * (2 * Real.pi) * Real.smoothTransition s

/-- The angle of `n` growing turns is smooth. -/
theorem contDiff_turns (n : ℤ) : ContDiff ℝ ∞ (turns n) :=
  contDiff_const.mul Real.smoothTransition.contDiff

/-- Up to the parameter zero there is no turning yet. -/
theorem turns_of_le_zero {n : ℤ} {s : ℝ} (h : s ≤ 0) : turns n s = 0 := by
  simp [turns, Real.smoothTransition.zero_of_nonpos h]

/-- From the parameter one on all turns are made. -/
theorem turns_of_one_le {n : ℤ} {s : ℝ} (h : 1 ≤ s) : turns n s = n * (2 * Real.pi) := by
  simp [turns, Real.smoothTransition.one_of_one_le h]

end CobordismLow
