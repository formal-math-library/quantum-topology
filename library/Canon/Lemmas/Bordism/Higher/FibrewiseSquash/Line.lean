import Canon.Bordism.Higher.Stable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Squashing the coordinates of a vector into an interval

For a real `t` the map `u ↦ u / √(1 + (t u)²)` is the identity at `t = 0` and, at every other
`t`, an embedding of the line onto the interval of the `u` with `|t u| < 1`.  Applied to each
coordinate it moves the vectors of `ℝ^r` and of `ℝ^∞` compatibly with extension by zero, never
away from the origin, and at `t = 1` into the cube of radius one.

## Main definitions

* `HigherBord.squashLine`, `HigherBord.unsquashLine`: the map and its inverse.
* `HigherBord.squashWeight`: its derivative.
* `HigherBord.squashVec`, `HigherBord.squashWeightVec`: the coordinatewise versions.
-/

open scoped ContDiff

namespace HigherBord

/-- The squashing of the line with parameter `t`. -/
noncomputable def squashLine (t u : ℝ) : ℝ :=
  u / √(1 + (t * u) ^ 2)

/-- The derivative of the squashing of the line. -/
noncomputable def squashWeight (t u : ℝ) : ℝ :=
  ((√(1 + (t * u) ^ 2)) ^ 3)⁻¹

/-- The inverse of the squashing of the line, on the numbers `w` with `(t w)² < 1`. -/
noncomputable def unsquashLine (t w : ℝ) : ℝ :=
  w / √(1 - (t * w) ^ 2)

/-- The squashing of every coordinate of a vector. -/
noncomputable def squashVec {ι : Type*} (t : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i => squashLine t (v i)

/-- The derivative of the squashing at `v`, applied to a vector `w`. -/
noncomputable def squashWeightVec {ι : Type*} (t : ℝ) (v w : ι → ℝ) : ι → ℝ :=
  fun i => squashWeight t (v i) * w i

/-- The number under the square root is positive. -/
theorem one_add_sq_pos (t u : ℝ) : 0 < 1 + (t * u) ^ 2 := by positivity

/-- Squashing fixes the origin. -/
@[simp]
theorem squashLine_zero_right (t : ℝ) : squashLine t 0 = 0 := by simp [squashLine]

/-- Squashing with parameter zero is the identity. -/
@[simp]
theorem squashLine_zero_left (u : ℝ) : squashLine 0 u = u := by simp [squashLine]

/-- The derivative with parameter zero is one. -/
@[simp]
theorem squashWeight_zero_left (u : ℝ) : squashWeight 0 u = 1 := by simp [squashWeight]

/-- The derivative of the squashing is positive. -/
theorem squashWeight_pos (t u : ℝ) : 0 < squashWeight t u :=
  inv_pos.2 (pow_pos (Real.sqrt_pos.2 (one_add_sq_pos t u)) 3)

/-- Squashing moves no number away from the origin. -/
theorem abs_squashLine_le (t u : ℝ) : |squashLine t u| ≤ |u| := by
  rw [squashLine, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (abs_nonneg u) (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _)))

/-- The squashed numbers lie where the inverse is defined. -/
theorem sq_mul_squashLine_lt_one (t u : ℝ) : (t * squashLine t u) ^ 2 < 1 := by
  rw [squashLine, mul_div_assoc', div_pow, Real.sq_sqrt (one_add_sq_pos t u).le,
    div_lt_one (one_add_sq_pos t u)]
  linarith

/-- With parameter one the squashed numbers have absolute value less than one. -/
theorem abs_squashLine_one_lt (u : ℝ) : |squashLine 1 u| < 1 := by
  have h := sq_mul_squashLine_lt_one 1 u
  rw [one_mul] at h
  exact sq_lt_one_iff_abs_lt_one _ |>.1 h

/-- The inverse undoes the squashing. -/
theorem unsquashLine_squashLine (t u : ℝ) : unsquashLine t (squashLine t u) = u := by
  have ha := one_add_sq_pos t u
  have hs : √(1 + (t * u) ^ 2) ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  rw [unsquashLine]
  have h1 : 1 - (t * squashLine t u) ^ 2 = (1 + (t * u) ^ 2)⁻¹ := by
    rw [squashLine, mul_div_assoc', div_pow, Real.sq_sqrt ha.le]
    field_simp
    ring
  rw [h1, Real.sqrt_inv, div_inv_eq_mul, squashLine, div_mul_cancel₀ u hs]

/-- Squashing is injective. -/
theorem squashLine_injective (t : ℝ) : Function.Injective (squashLine t) :=
  Function.LeftInverse.injective (unsquashLine_squashLine t)

/-- The squashing is smooth in the parameter and the number together. -/
theorem contDiff_squashLine : ContDiff ℝ ∞ fun p : ℝ × ℝ => squashLine p.1 p.2 :=
  contDiff_snd.div ((contDiff_const.add ((contDiff_fst.mul contDiff_snd).pow 2)).sqrt
    fun p => (one_add_sq_pos p.1 p.2).ne') fun p => (Real.sqrt_pos.2 (one_add_sq_pos p.1 p.2)).ne'

/-- The derivative of the squashing depends continuously on parameter and number. -/
theorem continuous_squashWeight : Continuous fun p : ℝ × ℝ => squashWeight p.1 p.2 :=
  ((Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_fst.mul continuous_snd).pow 2))).pow
    3).inv₀ fun p => pow_ne_zero 3 (Real.sqrt_pos.2 (one_add_sq_pos p.1 p.2)).ne'

/-- The inverse of the squashing is smooth where it is defined. -/
theorem contDiffAt_unsquashLine {p : ℝ × ℝ} (h : (p.1 * p.2) ^ 2 < 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => unsquashLine q.1 q.2) p :=
  contDiffAt_snd.div ((contDiffAt_const.sub ((contDiffAt_fst.mul contDiffAt_snd).pow 2)).sqrt
    (sub_pos.2 h).ne') (Real.sqrt_pos.2 (sub_pos.2 h)).ne'

/-- The derivative of the squashing in the number. -/
theorem hasDerivAt_squashLine (t u : ℝ) : HasDerivAt (squashLine t) (squashWeight t u) u := by
  have ha := one_add_sq_pos t u
  have hs : √(1 + (t * u) ^ 2) ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have h1 : HasDerivAt (fun x => 1 + (t * x) ^ 2) (2 * (t * u) * t) u := by
    simpa using (((hasDerivAt_id u).const_mul t).pow 2).const_add 1
  refine ((hasDerivAt_id u).div (h1.sqrt ha.ne') hs).congr_deriv ?_
  rw [squashWeight]
  have hr : √(1 + (t * u) ^ 2) ^ 2 = 1 + (t * u) ^ 2 := Real.sq_sqrt ha.le
  simp only [id]
  rw [mul_pow] at hr
  field_simp
  linear_combination hr

section Vec

variable {ι : Type*}

/-- Squashing with parameter zero is the identity. -/
@[simp]
theorem squashVec_zero_left (v : ι → ℝ) : squashVec 0 v = v :=
  funext fun i => squashLine_zero_left (v i)

/-- The derivative with parameter zero is the identity. -/
@[simp]
theorem squashWeightVec_zero_left (v w : ι → ℝ) : squashWeightVec 0 v w = w :=
  funext fun i => by simp [squashWeightVec]

/-- Squashing of vectors is injective. -/
theorem squashVec_injective (t : ℝ) : Function.Injective (squashVec (ι := ι) t) :=
  fun _ _ h => funext fun i => squashLine_injective t (congrFun h i)

/-- The derivative at each vector is injective. -/
theorem squashWeightVec_injective (t : ℝ) (v : ι → ℝ) :
    Function.Injective (squashWeightVec t v) :=
  fun _ _ h => funext fun i => mul_left_cancel₀ (squashWeight_pos t (v i)).ne' (congrFun h i)

end Vec

/-- Squashing does not increase the norm. -/
theorem norm_squashVec_le {r : ℕ} (t : ℝ) (v : Fin r → ℝ) : ‖squashVec t v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i =>
    (abs_squashLine_le t (v i)).trans (norm_le_pi_norm v i)

/-- With parameter one the squashed vectors have norm at most one. -/
theorem norm_squashVec_one_le {r : ℕ} (v : Fin r → ℝ) : ‖squashVec 1 v‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (abs_squashLine_one_lt (v i)).le

/-- Squashing commutes with extension by zero. -/
theorem squashVec_extendZero {r : ℕ} (t : ℝ) (v : Fin r → ℝ) :
    squashVec t (extendZero r v) = extendZero r (squashVec t v) := by
  funext i
  simp only [squashVec, extendZero]
  split <;> simp

/-- The derivatives commute with extension by zero. -/
theorem squashWeightVec_extendZero {r : ℕ} (t : ℝ) (v w : Fin r → ℝ) :
    squashWeightVec t (extendZero r v) (extendZero r w) =
      extendZero r (squashWeightVec t v w) := by
  funext i
  simp only [squashWeightVec, extendZero]
  split <;> simp

end HigherBord
