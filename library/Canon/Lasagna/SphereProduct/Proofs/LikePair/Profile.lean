/-
The functions that describe a pair of like parallels with two crossings and its smoothings.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Exists
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Functions on the circle for a pair of parallels

Two like parallels are drawn with two cancelling crossings, at `b` and at `b - 2 d`, and are joined
near `b`.  The function `tilt b d` vanishes at these two places alone.  The function `bump s b` is
not negative, is zero except close to `b`, and exceeds one in a still smaller neighbourhood of `b`.
The thin disc between the parallels, cut open near `b`, has an edge with the angle `bend s b` and
the distance `reach s` from the middle.

## Main definitions

* `StatementNotions.LikePair.tilt`, `StatementNotions.LikePair.bump`: the two functions.
* `StatementNotions.LikePair.bend`, `StatementNotions.LikePair.reach`: the edge of the disc.

## Main results

* `StatementNotions.LikePair.tilt_eq_zero_iff`: the zeros of the first function.
* `StatementNotions.LikePair.hasDerivAt_bump`, `StatementNotions.LikePair.fall_pos`: the second falls.
* `StatementNotions.LikePair.exists_bump_eq_zero`: it is zero except close to `b`.
* `StatementNotions.LikePair.reach_sq`: the edge lies where the second function is at most one.
-/

open Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.LikePair

/-- A function on the circle with the two zeros `b` and `b - 2 d`. -/
def tilt (b d θ : ℝ) : ℝ := cos (θ - b + d) - cos d

/-- The square of the sine of half the distance from `b`, less `s ^ 2` times that of its cosine. -/
def gap (s b θ : ℝ) : ℝ := ((1 - s ^ 2) - (1 + s ^ 2) * cos (θ - b)) / 2

/-- A function of `u` that is positive for `u < 2 s` and zero for `u ≥ 2 s`. -/
def tail (s u : ℝ) : ℝ := exp (2 * s)⁻¹ * expNegInvGlue (2 * s - u)

/-- A positive function of `u ≥ - s ^ 2`, equal to `1 / u` for `u ≥ 2 s`. -/
def rate (s u : ℝ) : ℝ := (u + tail s u)⁻¹

/-- A function on the circle that is zero except close to `b`, where it exceeds one. -/
def bump (s b θ : ℝ) : ℝ := 1 - gap s b θ * rate s (gap s b θ)

/-! ### The first function -/

variable {s b d θ u : ℝ}

theorem contDiff_tilt (b d : ℝ) : ContDiff ℝ ∞ (tilt b d) := by unfold tilt; fun_prop

theorem periodic_tilt (b d : ℝ) : Function.Periodic (tilt b d) (2 * π) := fun θ => by
  unfold tilt
  rw [show θ + 2 * π - b + d = θ - b + d + 2 * π by ring, cos_add_two_pi]

theorem hasDerivAt_tilt (b d θ : ℝ) : HasDerivAt (tilt b d) (-sin (θ - b + d)) θ :=
  ((((hasDerivAt_id θ).sub_const b).add_const d).cos.sub_const (cos d)).congr_deriv (by simp)

theorem abs_tilt_le (b d θ : ℝ) : |tilt b d θ| ≤ 2 := by
  rw [tilt, abs_le]
  constructor <;> linarith [neg_one_le_cos (θ - b + d), cos_le_one (θ - b + d), neg_one_le_cos d,
    cos_le_one d]

/-- The zeros of the first function. -/
theorem tilt_eq_zero_iff : tilt b d θ = 0 ↔
    (∃ k : ℤ, θ = b + k * (2 * π)) ∨ ∃ k : ℤ, θ = b - 2 * d + k * (2 * π) := by
  rw [tilt, sub_eq_zero, eq_comm, cos_eq_cos_iff]
  constructor
  · rintro ⟨k, h | h⟩
    · exact Or.inl ⟨k, by linarith⟩
    · exact Or.inr ⟨k, by linarith⟩
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    · exact ⟨k, Or.inl (by linarith)⟩
    · exact ⟨k, Or.inr (by linarith)⟩

/-! ### The second function -/

theorem contDiff_gap (s b : ℝ) : ContDiff ℝ ∞ (gap s b) := by unfold gap; fun_prop

theorem periodic_gap (s b : ℝ) : Function.Periodic (gap s b) (2 * π) := fun θ => by
  unfold gap
  rw [show θ + 2 * π - b = θ - b + 2 * π by ring, cos_add_two_pi]

theorem neg_sq_le_gap (s b θ : ℝ) : -s ^ 2 ≤ gap s b θ := by
  unfold gap
  nlinarith [cos_le_one (θ - b), sq_nonneg s]

theorem gap_self (s b : ℝ) : gap s b b = -s ^ 2 := by
  rw [gap, sub_self, cos_zero]
  ring

theorem contDiff_tail (s : ℝ) : ContDiff ℝ ∞ (tail s) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem tail_nonneg (s u : ℝ) : 0 ≤ tail s u :=
  mul_nonneg (exp_pos _).le (expNegInvGlue.nonneg _)

theorem tail_eq_zero_iff : tail s u = 0 ↔ 2 * s ≤ u := by
  rw [tail, mul_eq_zero, or_iff_right (exp_pos _).ne', expNegInvGlue.zero_iff_nonpos, sub_nonpos]

theorem one_le_tail (hs : 0 < s) (hu : u ≤ 0) : 1 ≤ tail s u := by
  rw [tail, expNegInvGlue, if_neg (by linarith), ← exp_add, one_le_exp_iff]
  have : (2 * s - u)⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  linarith

theorem hasDerivAt_tail (s u : ℝ) :
    HasDerivAt (tail s) (-((2 * s - u)⁻¹ ^ 2 * tail s u)) u := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (2 * s - u)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  refine ((h.comp u ((hasDerivAt_id u).const_sub (2 * s))).const_mul
    (exp (2 * s)⁻¹)).congr_deriv ?_
  rw [tail]
  ring

theorem denom_pos (hs : 0 < s) (hs1 : s < 1) (hu : -s ^ 2 ≤ u) : 0 < u + tail s u := by
  rcases le_or_gt u 0 with h | h
  · nlinarith [one_le_tail hs h]
  · linarith [tail_nonneg s u]

theorem rate_pos (hs : 0 < s) (hs1 : s < 1) (hu : -s ^ 2 ≤ u) : 0 < rate s u :=
  inv_pos.2 (denom_pos hs hs1 hu)

theorem contDiffAt_rate (hs : 0 < s) (hs1 : s < 1) (hu : -s ^ 2 ≤ u) :
    ContDiffAt ℝ ∞ (rate s) u :=
  (contDiffAt_id.add (contDiff_tail s).contDiffAt).inv (denom_pos hs hs1 hu).ne'

theorem contDiff_bump (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ ∞ (bump s b) :=
  contDiff_const.sub ((contDiff_gap s b).mul (contDiff_iff_contDiffAt.2 fun θ =>
    (contDiffAt_rate hs hs1 (neg_sq_le_gap s b θ)).comp θ (contDiff_gap s b).contDiffAt))

theorem periodic_bump (s b : ℝ) : Function.Periodic (bump s b) (2 * π) := fun θ => by
  simp only [bump, periodic_gap s b θ]

theorem one_sub_bump (s b θ : ℝ) : 1 - bump s b θ = gap s b θ * rate s (gap s b θ) := by
  rw [bump, sub_sub_cancel]

/-- The second function as a quotient. -/
theorem bump_eq (hs : 0 < s) (hs1 : s < 1) (b θ : ℝ) :
    bump s b θ = tail s (gap s b θ) * rate s (gap s b θ) := by
  have h := mul_inv_cancel₀ (denom_pos hs hs1 (neg_sq_le_gap s b θ)).ne'
  rw [bump, ← h, rate]
  ring

theorem bump_nonneg (hs : 0 < s) (hs1 : s < 1) (b θ : ℝ) : 0 ≤ bump s b θ := by
  rw [bump_eq hs hs1]
  exact mul_nonneg (tail_nonneg _ _) (rate_pos hs hs1 (neg_sq_le_gap s b θ)).le

theorem bump_eq_zero_iff (hs : 0 < s) (hs1 : s < 1) : bump s b θ = 0 ↔ 2 * s ≤ gap s b θ := by
  rw [bump_eq hs hs1, mul_eq_zero, or_iff_left (rate_pos hs hs1 (neg_sq_le_gap s b θ)).ne',
    tail_eq_zero_iff]

theorem one_lt_bump_iff (hs : 0 < s) (hs1 : s < 1) : 1 < bump s b θ ↔ gap s b θ < 0 := by
  rw [← sub_neg, one_sub_bump, mul_neg_iff]
  have := rate_pos hs hs1 (neg_sq_le_gap s b θ)
  constructor
  · rintro (h | h)
    exacts [absurd h.2 this.not_gt, h.1]
  · exact fun h => Or.inr ⟨h, this⟩

theorem bump_le (hs : 0 < s) (hs1 : s < 1) (b θ : ℝ) : bump s b θ ≤ (1 - s ^ 2)⁻¹ := by
  have h0 := neg_sq_le_gap s b θ
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have h2 : 1 ≤ (1 - s ^ 2)⁻¹ := (one_le_inv₀ h1).2 (by nlinarith)
  rcases le_or_gt 0 (gap s b θ) with h | h
  · have := mul_nonneg h (rate_pos hs hs1 h0).le
    rw [bump]
    linarith
  · have h3 := one_le_tail hs h.le
    have h4 : rate s (gap s b θ) ≤ (1 - s ^ 2)⁻¹ := inv_anti₀ h1 (by linarith)
    have h5 : 0 < (1 - s ^ 2)⁻¹ := inv_pos.2 h1
    have h6 : (1 - s ^ 2)⁻¹ = 1 + s ^ 2 * (1 - s ^ 2)⁻¹ := by field_simp; ring
    rw [bump, h6]
    nlinarith [rate_pos hs hs1 h0]

/-- The speed with which the second function falls, beside the factor `sin (θ - b)`. -/
def fall (s u : ℝ) : ℝ := (1 + s ^ 2) / 2 * ((tail s u - u * deriv (tail s) u) * rate s u ^ 2)

theorem hasDerivAt_gap (s b θ : ℝ) : HasDerivAt (gap s b) ((1 + s ^ 2) / 2 * sin (θ - b)) θ :=
  (((((hasDerivAt_id θ).sub_const b).cos.const_mul (1 + s ^ 2)).const_sub
    (1 - s ^ 2)).div_const 2).congr_deriv (by simp; ring)

theorem hasDerivAt_bump (hs : 0 < s) (hs1 : s < 1) (b θ : ℝ) :
    HasDerivAt (bump s b) (-fall s (gap s b θ) * sin (θ - b)) θ := by
  have h0 := (denom_pos hs hs1 (neg_sq_le_gap s b θ)).ne'
  have h1 := (hasDerivAt_tail s (gap s b θ)).differentiableAt.hasDerivAt
  have h2 := (hasDerivAt_id (gap s b θ)).mul (((hasDerivAt_id _).add h1).inv h0)
  refine ((h2.comp θ (hasDerivAt_gap s b θ)).const_sub 1).congr_deriv ?_
  simp only [fall, rate, id, Pi.add_apply, Pi.inv_apply]
  field_simp
  ring

theorem hasDerivAt_bump_of_eq_zero (hs : 0 < s) (hs1 : s < 1) (h : bump s b θ = 0) :
    HasDerivAt (bump s b) 0 θ := by
  have h0 := tail_eq_zero_iff.2 ((bump_eq_zero_iff hs hs1).1 h)
  refine (hasDerivAt_bump hs hs1 b θ).congr_deriv ?_
  simp [fall, (hasDerivAt_tail s _).deriv, h0]

/-- It falls where it is not zero. -/
theorem fall_pos (hs : 0 < s) (hs1 : s < 1) (hu : -s ^ 2 ≤ u) (hu' : u < 2 * s) :
    0 < fall s u := by
  have h0 : 0 < tail s u := lt_of_le_of_ne (tail_nonneg s u) fun h =>
    hu'.not_ge (tail_eq_zero_iff.1 h.symm)
  have h1 : 0 < 1 + u * (2 * s - u)⁻¹ ^ 2 := by
    rcases le_or_gt 0 u with h | h
    · positivity
    · have h2 : (2 * s - u)⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have h3 : 0 < (2 * s - u)⁻¹ := inv_pos.2 (by linarith)
      have h4 : (2 * s - u)⁻¹ ^ 2 ≤ (2 * s)⁻¹ ^ 2 := by gcongr
      have h5 : s ^ 2 * (2 * s)⁻¹ ^ 2 = 1 / 4 := by field_simp; norm_num
      nlinarith [sq_nonneg (2 * s)⁻¹]
  have h2 := rate_pos hs hs1 hu
  rw [fall, (hasDerivAt_tail s u).deriv, show tail s u - u * -((2 * s - u)⁻¹ ^ 2 * tail s u) =
    tail s u * (1 + u * (2 * s - u)⁻¹ ^ 2) by ring]
  positivity

theorem contDiff_fall (hs : 0 < s) (hs1 : s < 1) (b : ℝ) :
    ContDiff ℝ ∞ fun θ => fall s (gap s b θ) := by
  have h0 : ContDiff ℝ ∞ fun θ => rate s (gap s b θ) := contDiff_iff_contDiffAt.2 fun θ =>
    (contDiffAt_rate hs hs1 (neg_sq_le_gap s b θ)).comp θ (contDiff_gap s b).contDiffAt
  have h1 : ContDiff ℝ ∞ (deriv (tail s)) := (contDiff_infty_iff_deriv.1 (contDiff_tail s)).2
  exact contDiff_const.mul ((((contDiff_tail s).comp (contDiff_gap s b)).sub
    ((contDiff_gap s b).mul (h1.comp (contDiff_gap s b)))).mul (h0.pow 2))

/-- The second function has a non-degenerate maximum. -/
theorem hasDerivAt_deriv_bump (hs : 0 < s) (hs1 : s < 1) (b : ℝ) :
    HasDerivAt (deriv (bump s b)) (-fall s (-s ^ 2)) b := by
  have h := ((contDiff_fall hs hs1 b).neg.differentiable (by simp) b).hasDerivAt.mul
    ((hasDerivAt_id b).sub_const b).sin
  rw [show deriv (bump s b) = _ from funext fun θ => (hasDerivAt_bump hs hs1 b θ).deriv]
  refine h.congr_deriv ?_
  simp [gap_self]

/-- It is zero except close to `b`. -/
theorem exists_bump_eq_zero {κ : ℝ} (hκ : 0 < κ) : ∃ s₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
    ∀ s ∈ Set.Ioo 0 s₀, ∀ b θ, (∀ k : ℤ, κ ≤ |θ - b - k * (2 * π)|) → bump s b θ = 0 := by
  have h0 : cos (min κ π) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_right _ _) (lt_min hκ pi_pos)
  have h1 := neg_one_le_cos (min κ π)
  refine ⟨(1 - cos (min κ π)) / 6, ⟨by linarith, by linarith⟩, fun s hs b θ h => ?_⟩
  have h2 := Lasagna.CableBraid.cos_le_cos_of_forall_le (lt_min hκ pi_pos).le
    fun k => (min_le_left _ _).trans (h k)
  have h3 : s < 1 / 3 := by linarith [hs.2]
  rw [bump_eq_zero_iff hs.1 (by linarith), gap]
  nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + s ^ 2)]

/-! ### The edge of the thin disc -/

variable {φ : ℝ}

/-- The angle at a point of the edge of the thin disc. -/
def bend (s b φ : ℝ) : ℝ := b + 2 * arccos (cos φ / √(1 + s ^ 2))

/-- The distance from the middle at a point of the edge of the thin disc. -/
def reach (s φ : ℝ) : ℝ := sin φ * √(rate s (sin φ ^ 2))

theorem sq_sqrt_one_add (s : ℝ) : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := sq_sqrt (by positivity)

theorem abs_cos_div_lt_one (hs : 0 < s) (φ : ℝ) : |cos φ / √(1 + s ^ 2)| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, div_pow, sq_sqrt_one_add, div_lt_one (by positivity)]
  nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (sin φ)]

theorem contDiff_bend (hs : 0 < s) (b : ℝ) : ContDiff ℝ ∞ (bend s b) := by
  refine contDiff_const.add (contDiff_const.mul (contDiff_iff_contDiffAt.2 fun φ => ?_))
  have h := abs_lt.1 (abs_cos_div_lt_one hs φ)
  exact ContDiffAt.comp (g := arccos) φ (contDiffAt_arccos h.1.ne' h.2.ne)
    (contDiff_cos.contDiffAt.div_const _)

theorem periodic_bend (s b : ℝ) : Function.Periodic (bend s b) (2 * π) := fun φ => by
  rw [bend, cos_add_two_pi, bend]

theorem bend_mem (hs : 0 < s) (b φ : ℝ) : bend s b φ ∈ Set.Ioo b (b + 2 * π) := by
  have h := abs_lt.1 (abs_cos_div_lt_one hs φ)
  constructor
  · have := arccos_pos.2 h.2
    rw [bend]
    linarith
  · have := arccos_lt_pi.2 h.1
    rw [bend]
    linarith

/-- Two points of the edge are at one angle if and only if they are opposite. -/
theorem bend_eq_iff (hs : 0 < s) {ψ : ℝ} : bend s b φ = bend s b ψ ↔ cos φ = cos ψ := by
  have h0 : √(1 + s ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have h := fun φ => abs_lt.1 (abs_cos_div_lt_one hs φ)
  rw [bend, bend, add_right_inj, mul_right_inj' two_ne_zero, arccos_injOn.eq_iff
    ⟨(h φ).1.le, (h φ).2.le⟩ ⟨(h ψ).1.le, (h ψ).2.le⟩, div_left_inj' h0]

theorem hasDerivAt_bend (hs : 0 < s) (b φ : ℝ) :
    HasDerivAt (bend s b) (2 * (sin φ / √(s ^ 2 + sin φ ^ 2))) φ := by
  have h := abs_lt.1 (abs_cos_div_lt_one hs φ)
  have h0 : 0 < √(1 + s ^ 2) := sqrt_pos.2 (by positivity)
  have h1 : √(1 - (cos φ / √(1 + s ^ 2)) ^ 2) = √(s ^ 2 + sin φ ^ 2) / √(1 + s ^ 2) := by
    rw [← sqrt_div (by positivity), div_pow, sq_sqrt_one_add]
    congr 1
    field_simp
    linarith [sin_sq_add_cos_sq φ]
  refine ((((hasDerivAt_arccos h.1.ne' h.2.ne).comp φ
    ((hasDerivAt_cos φ).div_const _)).const_mul 2).const_add b).congr_deriv ?_
  have h2 : 0 < √(s ^ 2 + sin φ ^ 2) := sqrt_pos.2 (by positivity)
  rw [h1]
  field_simp

theorem gap_bend (hs : 0 < s) (b φ : ℝ) : gap s b (bend s b φ) = sin φ ^ 2 := by
  have h := abs_lt.1 (abs_cos_div_lt_one hs φ)
  rw [gap, bend, add_sub_cancel_left, cos_two_mul, cos_arccos h.1.le h.2.le, div_pow,
    sq_sqrt_one_add]
  field_simp
  linarith [sin_sq_add_cos_sq φ]

theorem rate_sin_pos (hs : 0 < s) (hs1 : s < 1) (φ : ℝ) : 0 < rate s (sin φ ^ 2) :=
  rate_pos hs hs1 (by nlinarith [sq_nonneg s, sq_nonneg (sin φ)])

theorem contDiff_sqrt_rate (hs : 0 < s) (hs1 : s < 1) :
    ContDiff ℝ ∞ fun φ => √(rate s (sin φ ^ 2)) := by
  refine contDiff_iff_contDiffAt.2 fun φ => ?_
  have h : ContDiffAt ℝ ∞ (fun φ => rate s (sin φ ^ 2)) φ :=
    ContDiffAt.comp (g := rate s) φ (contDiffAt_rate hs hs1
      (by nlinarith [sq_nonneg s, sq_nonneg (sin φ)])) (contDiff_sin.pow 2).contDiffAt
  exact h.sqrt (rate_sin_pos hs hs1 φ).ne'

theorem contDiff_reach (hs : 0 < s) (hs1 : s < 1) : ContDiff ℝ ∞ (reach s) :=
  contDiff_sin.mul (contDiff_sqrt_rate hs hs1)

theorem periodic_reach (s : ℝ) : Function.Periodic (reach s) (2 * π) := fun φ => by
  rw [reach, sin_add_two_pi, reach]

theorem reach_neg (s φ : ℝ) : reach s (-φ) = -reach s φ := by
  rw [reach, sin_neg, neg_sq, neg_mul, reach]

theorem reach_sq (hs : 0 < s) (hs1 : s < 1) (b φ : ℝ) :
    reach s φ ^ 2 = 1 - bump s b (bend s b φ) := by
  rw [one_sub_bump, gap_bend hs, reach, mul_pow, sq_sqrt (rate_sin_pos hs hs1 φ).le]

theorem reach_eq_zero_iff (hs : 0 < s) (hs1 : s < 1) : reach s φ = 0 ↔ sin φ = 0 := by
  rw [reach, mul_eq_zero, or_iff_left (sqrt_pos.2 (rate_sin_pos hs hs1 φ)).ne']

/-- The distance from the middle changes its sign at a positive speed. -/
theorem deriv_reach_ne_zero (hs : 0 < s) (hs1 : s < 1) (h : sin φ = 0) : deriv (reach s) φ ≠ 0 := by
  have h1 := ((hasDerivAt_sin φ).mul
    ((contDiff_sqrt_rate hs hs1).differentiable (by simp) φ).hasDerivAt).deriv
  have h2 : cos φ ≠ 0 := fun h2 => by
    have := sin_sq_add_cos_sq φ
    rw [h, h2] at this
    norm_num at this
  rw [show reach s = sin * fun φ => √(rate s (sin φ ^ 2)) from rfl, h1,
    mul_eq_zero_of_left h, add_zero]
  exact mul_ne_zero h2 (sqrt_pos.2 (rate_sin_pos hs hs1 φ)).ne'

/-- Away from `b` the distance from the middle is constant. -/
theorem deriv_reach_eq_zero (hs : 0 < s) (hs1 : s < 1) (h : bump s b (bend s b φ) = 0) :
    reach s φ ^ 2 = 1 ∧ deriv (reach s) φ = 0 := by
  have h0 := reach_sq hs hs1 b φ
  rw [h, sub_zero] at h0
  have h1 := (((contDiff_reach hs hs1).differentiable (by simp) φ).hasDerivAt.pow 2).unique
    ((((hasDerivAt_bump_of_eq_zero hs hs1 h).comp φ (hasDerivAt_bend hs b φ)).const_sub
      1).congr_of_eventuallyEq (.of_forall (reach_sq hs hs1 b)))
  refine ⟨h0, ?_⟩
  have h2 : reach s φ ≠ 0 := fun h2 => by norm_num [h2] at h0
  simpa [h2] using h1

end StatementNotions.LikePair

end
