/-
The gauge of the unit ball of an inner product space seen from a point of the ball.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The gauge of the unit ball seen from an interior point

Let `a` be a point of the open unit ball of a real inner product space.  Every ray from `a`
leaves the ball through exactly one point of the unit sphere, and `BallGauge.ballGauge a w` is
the ratio in which `a + w` divides the segment from `a` to that point: it is the Minkowski gauge
of the ball translated by `-a`, given here by the explicit formula
`(⟪a, w⟫ + √(⟪a, w⟫ ^ 2 + (1 - ‖a‖ ^ 2) * ‖w‖ ^ 2)) / (1 - ‖a‖ ^ 2)`, which shows that it is
smooth away from `w = 0`.

## Main results

* `BallGauge.ballGauge_smul`: the gauge is positively homogeneous.
* `BallGauge.norm_add_inv_smul`: the point `a + (ballGauge a w)⁻¹ • w` lies on the unit sphere.
* `BallGauge.le_norm_add`, `BallGauge.norm_add_le`: the gauge of `w` controls the norm of `a + w`
  from below and from above.
* `BallGauge.continuous_ballGauge`, `BallGauge.contDiffAt_ballGauge`: the gauge is continuous,
  and smooth away from the origin.
-/

open Set Function
open scoped Topology ContDiff

noncomputable section

namespace BallGauge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The gauge of the unit ball seen from its point `a`: for `w ≠ 0` the positive number `s` such
that `a + s⁻¹ • w` lies on the unit sphere. -/
def ballGauge (a w : V) : ℝ :=
  (inner ℝ a w + √(inner ℝ a w ^ 2 + (1 - ‖a‖ ^ 2) * ‖w‖ ^ 2)) / (1 - ‖a‖ ^ 2)

variable {a : V}

/-- For `a` in the open unit ball the number `1 - ‖a‖ ^ 2` is positive. -/
theorem one_sub_sq_pos {V : Type*} [NormedAddCommGroup V] {a : V} (ha : ‖a‖ < 1) :
    0 < 1 - ‖a‖ ^ 2 := by
  have := norm_nonneg a
  nlinarith

/-- The quantity under the square root in the gauge is nonnegative. -/
theorem radicand_nonneg (ha : ‖a‖ < 1) (w : V) :
    0 ≤ inner ℝ a w ^ 2 + (1 - ‖a‖ ^ 2) * ‖w‖ ^ 2 := by
  have := one_sub_sq_pos ha
  positivity

/-- The quantity under the square root in the gauge is positive away from the origin. -/
theorem radicand_pos (ha : ‖a‖ < 1) {w : V} (hw : w ≠ 0) :
    0 < inner ℝ a w ^ 2 + (1 - ‖a‖ ^ 2) * ‖w‖ ^ 2 := by
  have h1 := one_sub_sq_pos ha
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  positivity

/-- The gauge of the zero vector is zero. -/
@[simp]
theorem ballGauge_zero (a : V) : ballGauge a 0 = 0 := by
  simp [ballGauge]

/-- The gauge is positively homogeneous. -/
theorem ballGauge_smul (a w : V) {t : ℝ} (ht : 0 ≤ t) :
    ballGauge a (t • w) = t * ballGauge a w := by
  have e : inner ℝ a (t • w) ^ 2 + (1 - ‖a‖ ^ 2) * ‖t • w‖ ^ 2 =
      t ^ 2 * (inner ℝ a w ^ 2 + (1 - ‖a‖ ^ 2) * ‖w‖ ^ 2) := by
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
  rw [ballGauge, e, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, inner_smul_right, ballGauge]
  ring

/-- The gauge of a nonzero vector is positive. -/
theorem ballGauge_pos (ha : ‖a‖ < 1) {w : V} (hw : w ≠ 0) : 0 < ballGauge a w := by
  have h1 := one_sub_sq_pos ha
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h3 : |inner ℝ a w| < √(inner ℝ a w ^ 2 + (1 - ‖a‖ ^ 2) * ‖w‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos h1 (pow_pos h2 2)])
  have h4 := neg_abs_le (inner ℝ a w)
  exact div_pos (by linarith) h1

/-- The gauge is nonnegative. -/
theorem ballGauge_nonneg (ha : ‖a‖ < 1) (w : V) : 0 ≤ ballGauge a w := by
  by_cases hw : w = 0
  · simp [hw]
  · exact (ballGauge_pos ha hw).le

/-- The quadratic equation of the gauge. -/
theorem ballGauge_quadratic (ha : ‖a‖ < 1) (w : V) :
    (1 - ‖a‖ ^ 2) * ballGauge a w ^ 2 - 2 * inner ℝ a w * ballGauge a w - ‖w‖ ^ 2 = 0 := by
  have h1 := one_sub_sq_pos ha
  have h2 := Real.sq_sqrt (radicand_nonneg ha w)
  rw [ballGauge]
  field_simp
  nlinarith

/-- The point at which the ray from `a` through `a + w` leaves the unit ball. -/
theorem norm_add_inv_smul (ha : ‖a‖ < 1) {w : V} (hw : w ≠ 0) :
    ‖a + (ballGauge a w)⁻¹ • w‖ = 1 := by
  have hs := ballGauge_pos ha hw
  have hq := ballGauge_quadratic ha w
  have h1 : ‖a + (ballGauge a w)⁻¹ • w‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hs]
    field_simp
    nlinarith
  have h2 := norm_nonneg (a + (ballGauge a w)⁻¹ • w)
  nlinarith

/-- The gauge is at most the norm divided by the distance of `a` to the unit sphere. -/
theorem ballGauge_mul_le_norm (ha : ‖a‖ < 1) (w : V) : (1 - ‖a‖) * ballGauge a w ≤ ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  have hs := ballGauge_pos ha hw
  have h1 := norm_add_inv_smul ha hw
  have h2 : ‖(ballGauge a w)⁻¹ • w‖ = ‖w‖ / ballGauge a w := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    ring
  have h3 : 1 - ‖a‖ ≤ ‖(ballGauge a w)⁻¹ • w‖ := by
    have := norm_add_le a ((ballGauge a w)⁻¹ • w)
    rw [h1] at this
    linarith
  rw [h2, le_div_iff₀ hs] at h3
  exact h3

/-- The norm is at most twice the gauge. -/
theorem norm_le_ballGauge_mul (ha : ‖a‖ < 1) (w : V) : ‖w‖ ≤ (1 + ‖a‖) * ballGauge a w := by
  by_cases hw : w = 0
  · simp [hw]
  have hs := ballGauge_pos ha hw
  have h1 := norm_add_inv_smul ha hw
  have h2 : ‖(ballGauge a w)⁻¹ • w‖ = ‖w‖ / ballGauge a w := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    ring
  have h3 : ‖(ballGauge a w)⁻¹ • w‖ ≤ 1 + ‖a‖ := by
    have := norm_add_le (a + (ballGauge a w)⁻¹ • w) (-a)
    rw [add_neg_cancel_comm, norm_neg, h1] at this
    exact this
  rw [h2, div_le_iff₀ hs] at h3
  exact h3

/-- The decomposition of `a + w` along the ray from `a`. -/
theorem add_eq_smul_add_smul (ha : ‖a‖ < 1) {w : V} (hw : w ≠ 0) :
    a + w = (1 - ballGauge a w) • a + ballGauge a w • (a + (ballGauge a w)⁻¹ • w) := by
  have hs := ballGauge_pos ha hw
  rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, sub_smul, one_smul]
  abel

/-- A lower bound for the norm of `a + w` from the gauge of `w`. -/
theorem le_norm_add (ha : ‖a‖ < 1) (w : V) :
    ballGauge a w - |1 - ballGauge a w| ≤ ‖a + w‖ := by
  by_cases hw : w = 0
  · simp only [hw, ballGauge_zero, sub_zero, abs_one, add_zero]
    linarith [norm_nonneg a]
  have hs := ballGauge_pos ha hw
  have h1 := norm_add_inv_smul ha hw
  have h2 := add_eq_smul_add_smul ha hw
  have h3 : ‖ballGauge a w • (a + (ballGauge a w)⁻¹ • w)‖ = ballGauge a w := by
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have h4 : ‖(1 - ballGauge a w) • a‖ ≤ |1 - ballGauge a w| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ha.le
  have h5 := norm_sub_norm_le (ballGauge a w • (a + (ballGauge a w)⁻¹ • w))
    (-((1 - ballGauge a w) • a))
  rw [sub_neg_eq_add, norm_neg, h3, add_comm, ← h2] at h5
  linarith

/-- An upper bound for the norm of `a + w` from the gauge of `w`, inside the ball. -/
theorem norm_add_le_of_le_one (ha : ‖a‖ < 1) {w : V} (h : ballGauge a w ≤ 1) :
    ‖a + w‖ ≤ 1 - (1 - ballGauge a w) * (1 - ‖a‖) := by
  by_cases hw : w = 0
  · simp [hw]
  have hs := ballGauge_pos ha hw
  have h1 := norm_add_inv_smul ha hw
  have h2 := add_eq_smul_add_smul ha hw
  have h3 : ‖ballGauge a w • (a + (ballGauge a w)⁻¹ • w)‖ = ballGauge a w := by
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have h4 : ‖(1 - ballGauge a w) • a‖ = (1 - ballGauge a w) * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h5 := norm_add_le ((1 - ballGauge a w) • a) (ballGauge a w • (a + (ballGauge a w)⁻¹ • w))
  rw [← h2, h3, h4] at h5
  linarith

/-- The gauge is continuous. -/
theorem continuous_ballGauge (a : V) : Continuous (ballGauge a) := by
  unfold ballGauge
  fun_prop

/-- The gauge is smooth away from the origin. -/
theorem contDiffAt_ballGauge (ha : ‖a‖ < 1) {w : V} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (ballGauge a) w := by
  have h1 : ContDiffAt ℝ ∞ (fun w : V => inner ℝ a w) w :=
    (contDiff_const.inner ℝ contDiff_id).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w : V => ‖w‖ ^ 2) w := (contDiff_norm_sq ℝ).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun w : V => inner ℝ a w ^ 2 + (1 - ‖a‖ ^ 2) * ‖w‖ ^ 2) w :=
    (h1.pow 2).add (contDiffAt_const.mul h2)
  exact (h1.add (h3.sqrt (radicand_pos ha hw).ne')).div_const _

end BallGauge
