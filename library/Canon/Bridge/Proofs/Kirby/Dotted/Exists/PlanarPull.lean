/-
The pull of one hole on the radial field of the plane.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A hole on the positive real axis

The field `u ↦ u - pull ε u` of the plane is radial off a small box about `[1/2, 7/8]`.  It runs
into the circle of radius `ε` about `1/2`, and at `3/4` it is exactly `u ↦ (re u - 3/4, -im u)`.

## Main definitions

* `Kirby.PlanarHole.weight`, `Kirby.PlanarHole.pull`, `Kirby.PlanarHole.cone`.

## Main results

* `Kirby.PlanarHole.inner_circle_neg`: the field runs into the circle.
* `Kirby.PlanarHole.lyapunov_pos`: off the axis `re u - 2 log (|im u| / re u)` grows along it.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Kirby.PlanarHole

variable {ε : ℝ} {u : ℂ}

/-- One on `[1/2 - 5ε²/2, 13/16]`, zero outside `(1/2 - 3ε², 7/8)`. -/
def profile (ε x : ℝ) : ℝ :=
  smoothTransition (2 * (x - (1 / 2 - 3 * ε ^ 2)) / ε ^ 2) *
    smoothTransition (16 * (7 / 8 - x))

/-- The weight of the pull: the profile on the axis, cut off from the height `ε` to `2ε`. -/
def weight (ε : ℝ) (u : ℂ) : ℝ :=
  profile ε u.re * smoothTransition ((4 * ε ^ 2 - u.im ^ 2) / (3 * ε ^ 2))

/-- The correction of the radial field of the plane. -/
def pull (ε : ℝ) (u : ℂ) : ℂ := weight ε u • (⟨3 / 4, 2 * u.im⟩ : ℂ)

/-- A cone about the positive axis containing the box of the weight. -/
def cone (ε : ℝ) : Set ℂ := {u | 0 < u.re ∧ |u.im| < 16 * ε / 3 * u.re}

/-- The weight is nonnegative. -/
theorem weight_nonneg (ε : ℝ) (u : ℂ) : 0 ≤ weight ε u :=
  mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (smoothTransition.nonneg _)

/-- The weight is at most one. -/
theorem weight_le_one (ε : ℝ) (u : ℂ) : weight ε u ≤ 1 :=
  mul_le_one₀ (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)) (smoothTransition.nonneg _) (smoothTransition.le_one _)

/-- The weight lives in a box. -/
theorem mem_box_of_weight_ne_zero (hε : 0 < ε) (h : weight ε u ≠ 0) :
    1 / 2 - 3 * ε ^ 2 < u.re ∧ u.re < 7 / 8 ∧ |u.im| < 2 * ε := by
  simp only [weight, profile, mul_ne_zero_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [Ne, smoothTransition.zero_iff_nonpos, not_le] at h1 h2 h3
  have he : 0 < ε ^ 2 := pow_pos hε 2
  rw [div_pos_iff_of_pos_right he] at h1
  rw [div_pos_iff_of_pos_right (by linarith)] at h3
  exact ⟨by linarith, by linarith, abs_lt_of_sq_lt_sq (by linarith) (by linarith)⟩

/-- The weight is one on a smaller box. -/
theorem weight_eq_one (hε : 0 < ε) (h1 : 1 / 2 - 5 / 2 * ε ^ 2 ≤ u.re) (h2 : u.re ≤ 13 / 16)
    (h3 : |u.im| ≤ ε) : weight ε u = 1 := by
  have he : 0 < ε ^ 2 := pow_pos hε 2
  have hy : u.im ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  rw [weight, profile, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le,
    smoothTransition.one_of_one_le, mul_one, mul_one]
  all_goals try rw [le_div_iff₀ (by positivity)]
  all_goals linarith

/-- The weight vanishes at and left of the box. -/
theorem weight_eq_zero (hε : 0 < ε) (h : u.re ≤ 1 / 2 - 3 * ε ^ 2) : weight ε u = 0 :=
  by_contra fun hne => (mem_box_of_weight_ne_zero hε hne).1.not_ge h

/-- Where the weight vanishes so does the pull. -/
theorem pull_eq_zero (h : weight ε u = 0) : pull ε u = 0 := by simp [pull, h]

/-- The real part of the pull. -/
theorem pull_re (ε : ℝ) (u : ℂ) : (pull ε u).re = weight ε u * (3 / 4) := by simp [pull]

/-- The imaginary part of the pull. -/
theorem pull_im (ε : ℝ) (u : ℂ) : (pull ε u).im = weight ε u * (2 * u.im) := by simp [pull]

/-- The weight is smooth. -/
theorem contDiff_weight (ε : ℝ) : ContDiff ℝ ∞ (weight ε) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold weight profile
  exact ((smoothTransition.contDiff.comp
    ((contDiff_const.mul (hre.sub contDiff_const)).div_const _)).mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub hre)))).mul (smoothTransition.contDiff.comp
    ((contDiff_const.sub (him.pow 2)).div_const _))

/-- The pull is smooth. -/
theorem contDiff_pull (ε : ℝ) : ContDiff ℝ ∞ (pull ε) := by
  have h : (fun u : ℂ => (⟨3 / 4, 2 * u.im⟩ : ℂ)) =
      fun u : ℂ => ((3 / 4 : ℝ) : ℂ) + ((2 * u.im : ℝ) : ℂ) * Complex.I := by
    funext u; exact Complex.mk_eq_add_mul_I _ _
  refine (contDiff_weight ε).smul ?_
  rw [h]
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul Complex.imCLM.contDiff)).mul contDiff_const)

/-- The box lies in the cone. -/
theorem mem_cone_of_weight_ne_zero (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (h : weight ε u ≠ 0) :
    u ∈ cone ε := by
  obtain ⟨h1, -, h3⟩ := mem_box_of_weight_ne_zero hε h
  have h4 : 3 / 8 < u.re := by nlinarith
  exact ⟨by linarith, h3.trans_le (by nlinarith)⟩

/-- The field leaves the unit circle, also after adding an orthogonal coordinate. -/
theorem weight_mul_lt_one (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (u : ℂ) :
    weight ε u * (3 / 4 * u.re + 2 * u.im ^ 2) < 1 := by
  by_cases h : weight ε u = 0
  · simp [h]
  obtain ⟨h1, h2, h3⟩ := mem_box_of_weight_ne_zero hε h
  have hy : u.im ^ 2 ≤ 1 / 100 := by
    have := sq_le_sq' (abs_lt.1 h3).1.le (abs_lt.1 h3).2.le
    nlinarith
  calc weight ε u * (3 / 4 * u.re + 2 * u.im ^ 2) ≤ 1 * (3 / 4 * u.re + 2 * u.im ^ 2) :=
        mul_le_mul_of_nonneg_right (weight_le_one ε u) (by nlinarith)
    _ < 1 := by linarith

/-- The field runs into the circle of radius `ε` about `1/2`. -/
theorem inner_circle_neg (hε : 0 < ε) (hε' : ε ≤ 1 / 20)
    (hu : (u.re - 1 / 2) ^ 2 + u.im ^ 2 = ε ^ 2) :
    (u.re - 1 / 2) * (u.re - weight ε u * (3 / 4)) +
      u.im * (u.im - weight ε u * (2 * u.im)) < 0 := by
  have he : 0 < ε ^ 2 := pow_pos hε 2
  have hx := abs_le.1 (abs_le_of_sq_le_sq (show (u.re - 1 / 2) ^ 2 ≤ ε ^ 2 by nlinarith) hε.le)
  have hy : |u.im| ≤ ε := abs_le_of_sq_le_sq (by nlinarith) hε.le
  set d := u.re - 1 / 2 with hd
  have hr : u.re = d + 1 / 2 := by rw [hd]; ring
  have h0 : d ≤ -(5 / 2) * ε ^ 2 → d * u.re + u.im ^ 2 < 0 := fun h => by rw [hr]; nlinarith
  have h1 : -3 * ε ^ 2 ≤ d → d * (u.re - 3 / 4) - u.im ^ 2 < 0 := fun h => by
    rw [hr]
    have hsq : d ^ 2 ≤ ε ^ 2 := by nlinarith
    rcases le_total d 0 with hd0 | hd0
    · have : d ^ 2 ≤ (3 * ε ^ 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_right
        (show ε ^ 2 ≤ 1 / 400 by nlinarith) he.le
      nlinarith
    · nlinarith
  rcases le_total d (-3 * ε ^ 2) with h | h
  · rw [weight_eq_zero hε (by rw [hr]; linarith)]
    have := h0 (by linarith)
    linarith
  rcases le_total d (-(5 / 2) * ε ^ 2) with h' | h'
  · have := h0 h'
    have := h1 h
    rcases (weight_nonneg ε u).eq_or_lt with hw | hw
    · rw [← hw]; linarith
    · nlinarith [weight_le_one ε u]
  · rw [weight_eq_one hε (by rw [hr]; linarith) (by rw [hr]; linarith [hx.2]) hy]
    have := h1 h
    linarith

/-- Off the axis, within the box, `re u - 2 log (|im u| / re u)` grows at least as fast as
`re u` along the field. -/
theorem lyapunov_pos (hε : 0 < ε) (hε' : ε ≤ 1 / 20) (hu : u.im ≠ 0) (hx : 0 < u.re) :
    u.re ≤ (u.re - weight ε u * (3 / 4)) -
      2 * ((u.im - weight ε u * (2 * u.im)) / u.im -
        (u.re - weight ε u * (3 / 4)) / u.re) := by
  have hkey : (u.re - weight ε u * (3 / 4)) -
      2 * ((u.im - weight ε u * (2 * u.im)) / u.im -
        (u.re - weight ε u * (3 / 4)) / u.re) =
      u.re + weight ε u * (4 - 3 / 4 - 3 / (2 * u.re)) := by
    field_simp
    ring
  rw [hkey]
  by_cases h : weight ε u = 0
  · simp [h]
  obtain ⟨h1, -, -⟩ := mem_box_of_weight_ne_zero hε h
  have : 3 / (2 * u.re) ≤ 4 - 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith [weight_nonneg ε u]

end Kirby.PlanarHole

end
