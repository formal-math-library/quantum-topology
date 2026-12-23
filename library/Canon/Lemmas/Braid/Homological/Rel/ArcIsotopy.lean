import Canon.Braid.Homological.HalfTwist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An isotopy of arcs below a puncture

Let `m` be a real number, `d > 0` and `0 < η ≤ d / 16`.  The half twist
`DiscTwist.rotate m d π` maps the segment `[m - 3 d / 2 + η, m - d / 2 - η]` of the real axis to
an arc that spirals through the lower half plane, below the points `m - d / 2` and `m + d / 2`,
and ends near `m + d / 2`.  This file constructs an isotopy `Braid.arcIsotopy m d η` from that
arc (time `1`) to the graph, over the segment `[m - 3 d / 2 + η, m + d / 2 - η]`, of a tent of
height `η` below the point `m - d / 2` (time `0`).  All the arcs are parametrised by the first
segment, are fixed up to the parameter `m - d`, avoid the points `m + (2 j + 1) d / 2` of the
real axis and end within `2 √(d η)` of `m + d / 2`.

For `1 / 2 ≤ t ≤ 1` the point with the parameter `x` stays on the lower half of the circle of
radius `m - x` about `m`, and its real part moves linearly; for `0 ≤ t ≤ 1 / 2` it moves
vertically.

## Main definitions

* `Braid.arcDip c η`: the tent `s ↦ -max 0 (η - |s - c|)`.
* `Braid.arcStretch m d η`: the piecewise affine increasing map that is the identity up to
  `m - d` and maps `m - d / 2 - η` to `m + d / 2 - η`.
* `Braid.arcIsotopy m d η t x`: the point with the parameter `x` of the arc at the time `t`.

## Main statements

* `Braid.continuous_arcIsotopy`: the isotopy is continuous in `(t, x)`.
* `Braid.arcIsotopy_one`, `Braid.arcIsotopy_zero`: its two ends.
* `Braid.arcIsotopy_of_le`: it is the identity up to the parameter `m - d`.
* `Braid.injOn_arcIsotopy`: every arc is injective.
* `Braid.arcIsotopy_ne_ofReal`, `Braid.arcIsotopy_notMem_punctures`: the arcs avoid the points
  `m + (2 j + 1) d / 2`, so the standard punctures when `m` is a midpoint of two of them.
* `Braid.norm_arcIsotopy_sub_le`, `Braid.norm_arcIsotopy_le_one`: the arcs stay within
  `3 d / 2` of `m`, so in the closed unit disc.
* `Braid.norm_arcIsotopy_right_sub_le`: the right ends stay within `2 √(d η)` of `m + d / 2`.
* `Braid.norm_arcIsotopy_sub_arcIsotopy_le`: the modulus of continuity `20 √(d |x - x'|)`,
  uniform in the time.
-/

open Real

namespace Braid

/-! ### The tent -/

/-- The tent of height `η` below the point `c`: the function `s ↦ -max 0 (η - |s - c|)`. -/
noncomputable def arcDip (c η s : ℝ) : ℝ :=
  -max 0 (η - |s - c|)

/-- The tent is nowhere positive. -/
theorem arcDip_nonpos (c η s : ℝ) : arcDip c η s ≤ 0 :=
  neg_nonpos.2 (le_max_left _ _)

/-- For `η ≥ 0` the tent of height `η` is bounded below by `-η`. -/
theorem neg_le_arcDip {η : ℝ} (hη : 0 ≤ η) (c s : ℝ) : -η ≤ arcDip c η s := by
  have h := abs_nonneg (s - c)
  rw [arcDip, neg_le_neg_iff]
  exact max_le hη (by linarith)

/-- The tent vanishes at distance at least `η` from its centre. -/
theorem arcDip_of_le {c η s : ℝ} (h : η ≤ |s - c|) : arcDip c η s = 0 := by
  rw [arcDip, max_eq_left (by linarith), neg_zero]

/-- The tent is negative at distance less than `η` from its centre. -/
theorem arcDip_lt_zero {c η s : ℝ} (h : |s - c| < η) : arcDip c η s < 0 := by
  rw [arcDip, neg_lt_zero]
  exact lt_max_of_lt_right (by linarith)

/-- For `η ≥ 0` the tent of height `η` takes the value `-η` at its centre. -/
theorem arcDip_self (c : ℝ) {η : ℝ} (hη : 0 ≤ η) : arcDip c η c = -η := by
  simp [arcDip, hη]

/-- The tent is Lipschitz with constant `1`. -/
theorem abs_arcDip_sub_le (c η s s' : ℝ) : |arcDip c η s - arcDip c η s'| ≤ |s - s'| := by
  have h1 : |max 0 (η - |s - c|) - max 0 (η - |s' - c|)| ≤ |(η - |s - c|) - (η - |s' - c|)| := by
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |(η - |s - c|) - (η - |s' - c|)| = |(|s' - c| - |s - c|)| := by
    congr 1
    ring
  have h3 : |(|s' - c| - |s - c|)| ≤ |s' - c - (s - c)| := abs_abs_sub_abs_le_abs_sub _ _
  have h4 : |s' - c - (s - c)| = |s - s'| := by
    rw [← abs_neg]
    congr 1
    ring
  have h5 : arcDip c η s - arcDip c η s' =
      -(max 0 (η - |s - c|) - max 0 (η - |s' - c|)) := by
    simp only [arcDip]
    ring
  rw [h5, abs_neg]
  linarith

/-- The tent is continuous. -/
theorem continuous_arcDip (c η : ℝ) : Continuous (arcDip c η) := by
  unfold arcDip
  fun_prop

/-! ### The reparametrisation -/

/-- The piecewise affine map that is the identity up to `m - d` and has the slope
`(3 d / 2 - η) / (d / 2 - η)` from there on. -/
noncomputable def arcStretch (m d η x : ℝ) : ℝ :=
  x + 2 * d / (d - 2 * η) * max 0 (x - (m - d))

/-- The map `arcStretch m d η` is the identity up to `m - d`. -/
theorem arcStretch_of_le {m d η x : ℝ} (h : x ≤ m - d) : arcStretch m d η x = x := by
  rw [arcStretch, max_eq_left (by linarith), mul_zero, add_zero]

/-- From `m - d` on, the map `arcStretch m d η` sends `x` to `x + 2 * d / (d - 2 * η) * (x - (m -
d))`. -/
theorem arcStretch_of_ge {m d η x : ℝ} (h : m - d ≤ x) :
    arcStretch m d η x = x + 2 * d / (d - 2 * η) * (x - (m - d)) := by
  rw [arcStretch, max_eq_right (by linarith)]

/-- For `2 * η < d` the map `arcStretch m d η` sends `m - d / 2 - η` to `m + d / 2 - η`. -/
theorem arcStretch_right {m d η : ℝ} (hη : 2 * η < d) :
    arcStretch m d η (m - d / 2 - η) = m + d / 2 - η := by
  have h : d - 2 * η ≠ 0 := by linarith
  rw [arcStretch_of_ge (by linarith)]
  field_simp
  ring

/-- The map `arcStretch m d η` is continuous. -/
theorem continuous_arcStretch (m d η : ℝ) : Continuous (arcStretch m d η) := by
  unfold arcStretch
  fun_prop

/-- For `0 ≤ d` and `2 * η < d` the map `arcStretch m d η` is Lipschitz with constant `1 + 2 * d /
(d - 2 * η)`. -/
theorem abs_arcStretch_sub_le {m d η : ℝ} (hd : 0 ≤ d) (hη : 2 * η < d) (x x' : ℝ) :
    |arcStretch m d η x - arcStretch m d η x'| ≤ (1 + 2 * d / (d - 2 * η)) * |x - x'| := by
  have hk : 0 ≤ 2 * d / (d - 2 * η) := div_nonneg (by linarith) (by linarith)
  have h1 : |max 0 (x - (m - d)) - max 0 (x' - (m - d))| ≤ |x - x'| := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1
    ring
  have h2 : arcStretch m d η x - arcStretch m d η x' =
      (x - x') + 2 * d / (d - 2 * η) * (max 0 (x - (m - d)) - max 0 (x' - (m - d))) := by
    simp only [arcStretch]
    ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hk, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hk)

/-- For `0 ≤ d` and `2 * η < d` the map `arcStretch m d η` is strictly increasing. -/
theorem strictMono_arcStretch {m d η : ℝ} (hd : 0 ≤ d) (hη : 2 * η < d) :
    StrictMono (arcStretch m d η) := by
  have hk : 0 ≤ 2 * d / (d - 2 * η) := div_nonneg (by linarith) (by linarith)
  intro x y hxy
  have h1 : max 0 (x - (m - d)) ≤ max 0 (y - (m - d)) := max_le_max le_rfl (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  simp only [arcStretch]
  linarith

/-! ### The twisted arc -/

/-- The profile of the disc twist is non-negative. -/
private theorem profile_nonneg (ρ r : ℝ) : 0 ≤ DiscTwist.profile ρ r :=
  le_max_left _ _

/-- The profile of the disc twist is at most `1`. -/
private theorem profile_le_one (ρ r : ℝ) : DiscTwist.profile ρ r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The profile of the disc twist of radius `ρ > 0` is Lipschitz with constant `2 / ρ`. -/
private theorem abs_profile_sub_le {ρ : ℝ} (hρ : 0 < ρ) (r r' : ℝ) :
    |DiscTwist.profile ρ r - DiscTwist.profile ρ r'| ≤ 2 / ρ * |r - r'| := by
  have h1 : |DiscTwist.profile ρ r - DiscTwist.profile ρ r'| ≤
      |min 1 (2 * (ρ - r) / ρ) - min 1 (2 * (ρ - r') / ρ)| := by
    simp only [DiscTwist.profile]
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min 1 (2 * (ρ - r) / ρ) - min 1 (2 * (ρ - r') / ρ)| ≤
      |2 * (ρ - r) / ρ - 2 * (ρ - r') / ρ| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) le_rfl
  have h3 : 2 * (ρ - r) / ρ - 2 * (ρ - r') / ρ = 2 / ρ * (r' - r) := by
    field_simp
    ring
  have h4 : |2 / ρ * (r' - r)| = 2 / ρ * |r - r'| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ρ), abs_sub_comm]
  rw [h3, h4] at h2
  exact h1.trans h2

/-- The twist about a real centre on the real axis, in coordinates. -/
theorem rotate_ofReal (m d a x : ℝ) :
    DiscTwist.rotate (m : ℂ) d a (x : ℂ) =
      ((m + (x - m) * cos (a * DiscTwist.profile d |x - m|) : ℝ) : ℂ) +
        ((x - m) * sin (a * DiscTwist.profile d |x - m|) : ℝ) * Complex.I := by
  rw [DiscTwist.rotate, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  generalize a * DiscTwist.profile d |x - m| = θ
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re, Complex.cos_ofReal_re]
  · simp [Complex.exp_ofReal_mul_I_im, Complex.sin_ofReal_re]

/-- The real part, relative to the centre `m`, of the image of the real point `x` under the half
twist of radius `d` about `m`. -/
noncomputable def arcSpiral (m d x : ℝ) : ℝ :=
  (x - m) * cos (π * DiscTwist.profile d |x - m|)

/-- The absolute value of `arcSpiral m d x` is at most the distance of `x` from the centre `m`. -/
theorem abs_arcSpiral_le (m d x : ℝ) : |arcSpiral m d x| ≤ |x - m| := by
  rw [arcSpiral, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

/-- For `d > 0` and `x ≤ m - d` the twisted point has the real part of `x`: `arcSpiral m d x = x -
m`. -/
theorem arcSpiral_of_le {m d x : ℝ} (hd : 0 < d) (h : x ≤ m - d) : arcSpiral m d x = x - m := by
  have h1 : d ≤ |x - m| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [arcSpiral, DiscTwist.profile_of_le hd h1, mul_zero, cos_zero, mul_one]

/-- For `d > 0` and `m - d < x < m - d / 2` the absolute value of `arcSpiral m d x` is less than `m
- x`. -/
theorem abs_arcSpiral_lt {m d x : ℝ} (hd : 0 < d) (h1 : m - d < x) (h2 : x < m - d / 2) :
    |arcSpiral m d x| < m - x := by
  have hx : |x - m| = m - x := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hp : DiscTwist.profile d |x - m| = 2 * (d - (m - x)) / d := by
    rw [hx]
    exact DiscTwist.profile_of_le_of_le hd (by linarith) (by linarith)
  have hp0 : 0 < DiscTwist.profile d |x - m| := by
    rw [hp]
    exact div_pos (by linarith) hd
  have hp1 : DiscTwist.profile d |x - m| < 1 := by
    rw [hp, div_lt_one hd]
    linarith
  have hθ0 : 0 < π * DiscTwist.profile d |x - m| := mul_pos pi_pos hp0
  have hθ1 : π * DiscTwist.profile d |x - m| < π := by
    have := mul_lt_mul_of_pos_left hp1 pi_pos
    linarith
  have hc1 : cos (π * DiscTwist.profile d |x - m|) < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ1.le hθ0
    rwa [cos_zero] at this
  have hc2 : -1 < cos (π * DiscTwist.profile d |x - m|) := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθ1
    rwa [cos_pi] at this
  have h3 : |cos (π * DiscTwist.profile d |x - m|)| < 1 := abs_lt.2 ⟨hc2, hc1⟩
  have h4 : 0 < |x - m| := by
    rw [hx]
    linarith
  rw [arcSpiral, abs_mul]
  calc |x - m| * |cos (π * DiscTwist.profile d |x - m|)| < |x - m| * 1 :=
        mul_lt_mul_of_pos_left h3 h4
    _ = m - x := by rw [mul_one, hx]

/-- For `d > 0` the function `arcSpiral m d` satisfies the Lipschitz bound with constant `1 + 3 * π`
between an arbitrary point and a point within `3 * d / 2` of the centre `m`. -/
theorem abs_arcSpiral_sub_le {m d x x' : ℝ} (hd : 0 < d) (hx' : |x' - m| ≤ 3 * d / 2) :
    |arcSpiral m d x - arcSpiral m d x'| ≤ (1 + 3 * π) * |x - x'| := by
  set θ := π * DiscTwist.profile d |x - m| with hθ
  set θ' := π * DiscTwist.profile d |x' - m| with hθ'
  have h1 : arcSpiral m d x - arcSpiral m d x' =
      (x - x') * cos θ + (x' - m) * (cos θ - cos θ') := by
    simp only [arcSpiral]
    ring
  have h2 : |cos θ - cos θ'| ≤ 2 * π / d * |x - x'| := by
    refine (abs_cos_sub_cos_le θ θ').trans ?_
    have h3 : θ - θ' = π * (DiscTwist.profile d |x - m| - DiscTwist.profile d |x' - m|) := by
      rw [hθ, hθ']
      ring
    rw [h3, abs_mul, abs_of_pos pi_pos]
    have h4 := abs_profile_sub_le hd |x - m| |x' - m|
    have h5 : |(|x - m| - |x' - m|)| ≤ |x - x'| := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
      congr 1
      ring
    have h6 : 2 / d * |(|x - m| - |x' - m|)| ≤ 2 / d * |x - x'| :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    calc π * |(DiscTwist.profile d |x - m| - DiscTwist.profile d |x' - m|)|
        ≤ π * (2 / d * |x - x'|) := mul_le_mul_of_nonneg_left (h4.trans h6) pi_pos.le
      _ = 2 * π / d * |x - x'| := by ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h7 : |x - x'| * |cos θ| ≤ |x - x'| :=
    mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have h8 : |x' - m| * |cos θ - cos θ'| ≤ 3 * d / 2 * (2 * π / d * |x - x'|) :=
    mul_le_mul hx' h2 (abs_nonneg _) (by positivity)
  have h9 : 3 * d / 2 * (2 * π / d * |x - x'|) = 3 * π * |x - x'| := by
    field_simp
  linarith

/-! ### The isotopy -/

/-- The real part of the isotopy, relative to the centre `m`: for `t ≤ 1 / 2` it is that of the
reparametrised graph, and for `1 / 2 ≤ t` it moves linearly to that of the twisted arc. -/
noncomputable def arcIsotopyRe (m d η t x : ℝ) : ℝ :=
  (arcStretch m d η x - m) +
    max 0 (2 * t - 1) * (arcSpiral m d x - (arcStretch m d η x - m))

/-- The imaginary part of the isotopy: for `1 / 2 ≤ t` the point lies on the lower half of the
circle of radius `m - x` about `m`, and for `t ≤ 1 / 2` it moves vertically to the graph of the
tent below `m - d / 2`. -/
noncomputable def arcIsotopyIm (m d η t x : ℝ) : ℝ :=
  -((1 - max 0 (1 - 2 * t)) * √((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2)) +
    max 0 (1 - 2 * t) * arcDip (m - d / 2) η (arcStretch m d η x)

/-- The isotopy of arcs: `arcIsotopy m d η t x` is the point at the time `t` of the arc with the
parameter `x`. -/
noncomputable def arcIsotopy (m d η t x : ℝ) : ℂ :=
  ((m + arcIsotopyRe m d η t x : ℝ) : ℂ) + (arcIsotopyIm m d η t x : ℝ) * Complex.I

/-- The real part of the point `arcIsotopy m d η t x` is `m + arcIsotopyRe m d η t x`. -/
@[simp]
theorem arcIsotopy_re (m d η t x : ℝ) :
    (arcIsotopy m d η t x).re = m + arcIsotopyRe m d η t x := by
  simp [arcIsotopy]

/-- The imaginary part of the point `arcIsotopy m d η t x` is `arcIsotopyIm m d η t x`. -/
@[simp]
theorem arcIsotopy_im (m d η t x : ℝ) : (arcIsotopy m d η t x).im = arcIsotopyIm m d η t x := by
  simp [arcIsotopy]

/-- The isotopy is continuous in the time and the parameter together. -/
theorem continuous_arcIsotopy (m d η : ℝ) :
    Continuous fun p : ℝ × ℝ => arcIsotopy m d η p.1 p.2 := by
  have h1 : Continuous (arcSpiral m d) := by
    unfold arcSpiral DiscTwist.profile
    fun_prop
  have h2 := continuous_arcStretch m d η
  have h3 := continuous_arcDip (m - d / 2) η
  have h4 : Continuous fun p : ℝ × ℝ => arcIsotopyRe m d η p.1 p.2 := by
    unfold arcIsotopyRe
    fun_prop
  have h5 : Continuous fun p : ℝ × ℝ => arcIsotopyIm m d η p.1 p.2 := by
    unfold arcIsotopyIm
    fun_prop
  unfold arcIsotopy
  fun_prop

/-- At the time `0` the arc is the graph of the tent, reparametrised. -/
theorem arcIsotopy_zero (m d η x : ℝ) :
    arcIsotopy m d η 0 x =
      (arcStretch m d η x : ℂ) + (arcDip (m - d / 2) η (arcStretch m d η x) : ℝ) * Complex.I := by
  apply Complex.ext <;> simp [arcIsotopyRe, arcIsotopyIm]

/-- At the time `1` the arc is the image of the real axis under the half twist. -/
theorem arcIsotopy_one (m d η : ℝ) {x : ℝ} (hx : x ≤ m) :
    arcIsotopy m d η 1 x = DiscTwist.rotate (m : ℂ) d π (x : ℂ) := by
  have hs : max (0 : ℝ) (2 * 1 - 1) = 1 := by norm_num
  have hτ : max (0 : ℝ) (1 - 2 * 1) = 0 := by norm_num
  have hre : arcIsotopyRe m d η 1 x = arcSpiral m d x := by
    rw [arcIsotopyRe, hs]
    ring
  have hsin : 0 ≤ sin (π * DiscTwist.profile d |x - m|) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (profile_nonneg _ _))
      (mul_le_of_le_one_right pi_pos.le (profile_le_one _ _))
  have him : arcIsotopyIm m d η 1 x = (x - m) * sin (π * DiscTwist.profile d |x - m|) := by
    rw [arcIsotopyIm, hτ, hre, arcSpiral]
    have h1 : (m - x) ^ 2 - ((x - m) * cos (π * DiscTwist.profile d |x - m|)) ^ 2 =
        ((m - x) * sin (π * DiscTwist.profile d |x - m|)) ^ 2 := by
      have := sin_sq_add_cos_sq (π * DiscTwist.profile d |x - m|)
      linear_combination (-(m - x) ^ 2) * this
    rw [h1, sqrt_sq (mul_nonneg (by linarith) hsin)]
    ring
  rw [rotate_ofReal, arcIsotopy, hre, him, arcSpiral]

/-- The arc is fixed up to the parameter `m - d`, where the half twist is the identity. -/
theorem arcIsotopy_of_le {m d η : ℝ} (hd : 0 < d) (hη : 2 * η ≤ d) (t : ℝ) {x : ℝ}
    (hx : x ≤ m - d) : arcIsotopy m d η t x = x := by
  have hre : arcIsotopyRe m d η t x = x - m := by
    rw [arcIsotopyRe, arcStretch_of_le hx, arcSpiral_of_le hd hx, sub_self, mul_zero, add_zero]
  have hdip : arcDip (m - d / 2) η (arcStretch m d η x) = 0 := by
    apply arcDip_of_le
    rw [arcStretch_of_le hx, abs_of_nonpos (by linarith)]
    linarith
  have him : arcIsotopyIm m d η t x = 0 := by
    rw [arcIsotopyIm, hre, hdip]
    have : (m - x) ^ 2 - (x - m) ^ 2 = 0 := by ring
    rw [this, sqrt_zero]
    ring
  apply Complex.ext
  · rw [arcIsotopy_re, hre]
    simp
  · rw [arcIsotopy_im, him]
    simp

/-! ### The radial bound -/

/-- For `0 ≤ η`, `2 * η < d` and `x ≤ m - d / 2 - η` the point `arcStretch m d η x` is at distance
at most `m - x` from `m`. -/
theorem abs_arcStretch_sub_le_sub {m d η x : ℝ} (hη : 0 ≤ η) (hd : 2 * η < d)
    (hx : x ≤ m - d / 2 - η) : |arcStretch m d η x - m| ≤ m - x := by
  rcases le_total x (m - d) with h | h
  · rw [arcStretch_of_le h, abs_of_nonpos (by linarith)]
    linarith
  · have hk : 0 < d - 2 * η := by linarith
    have h1 : 0 ≤ 2 * d / (d - 2 * η) * (x - (m - d)) :=
      mul_nonneg (div_nonneg (by linarith) hk.le) (by linarith)
    have h2 : 2 * d / (d - 2 * η) * (x - (m - d)) ≤ 2 * (m - x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk]
      nlinarith [mul_nonneg (by linarith : 0 ≤ m - d / 2 - η - x) (by linarith : 0 ≤ d - η),
        mul_nonneg hk.le hη]
    rw [arcStretch_of_ge h, abs_le]
    constructor <;> linarith

/-- For `0 < η` and `m - d < x ≤ m - d / 2 - η` the point `arcStretch m d η x` is at distance less
than `m - x` from `m`. -/
theorem abs_arcStretch_sub_lt_sub {m d η x : ℝ} (hη : 0 < η) (hx0 : m - d < x)
    (hx : x ≤ m - d / 2 - η) : |arcStretch m d η x - m| < m - x := by
  have hk : 0 < d - 2 * η := by linarith
  have h1 : 0 < 2 * d / (d - 2 * η) * (x - (m - d)) :=
    mul_pos (div_pos (by linarith) hk) (by linarith)
  have h2 : 2 * d / (d - 2 * η) * (x - (m - d)) < 2 * (m - x) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hk]
    nlinarith [mul_nonneg (by linarith : 0 ≤ m - d / 2 - η - x) (by linarith : 0 ≤ d - η),
      mul_pos hk hη]
  rw [arcStretch_of_ge hx0.le, abs_lt]
  constructor <;> linarith

/-- The real part of the isotopy is the combination of `arcStretch m d η x - m` and `arcSpiral m d
x` with the weights `1 - s` and `s`, where `s = max 0 (2 * t - 1)`. -/
private theorem arcIsotopyRe_eq (m d η t x : ℝ) :
    arcIsotopyRe m d η t x = (1 - max 0 (2 * t - 1)) * (arcStretch m d η x - m) +
      max 0 (2 * t - 1) * arcSpiral m d x := by
  rw [arcIsotopyRe]
  ring

/-- The absolute value of a convex combination of two real numbers is at most the larger of their
absolute values. -/
private theorem abs_convex_le {s A B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(1 - s) * A + s * B| ≤ max |A| |B| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sub_nonneg.2 hs1)]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left |A| |B|) (sub_nonneg.2 hs1)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right |A| |B|) hs0
  linarith

/-- The real part of the arc, relative to `m`, is at most `m - x` in absolute value. -/
theorem abs_arcIsotopyRe_le {m d η t x : ℝ} (hη : 0 ≤ η) (hd : 2 * η < d) (ht1 : t ≤ 1)
    (hx : x ≤ m - d / 2 - η) : |arcIsotopyRe m d η t x| ≤ m - x := by
  have hs0 : (0 : ℝ) ≤ max 0 (2 * t - 1) := le_max_left _ _
  have hs1 : max 0 (2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith)
  rw [arcIsotopyRe_eq]
  refine (abs_convex_le hs0 hs1).trans (max_le (abs_arcStretch_sub_le_sub hη hd hx) ?_)
  refine (abs_arcSpiral_le m d x).trans_eq ?_
  rw [abs_of_nonpos (by linarith)]
  ring

/-- Strictly so between the parameters `m - d` and `m - d / 2 - η`. -/
theorem abs_arcIsotopyRe_lt {m d η t x : ℝ} (hη : 0 < η) (ht1 : t ≤ 1) (hx0 : m - d < x)
    (hx : x ≤ m - d / 2 - η) : |arcIsotopyRe m d η t x| < m - x := by
  have hs0 : (0 : ℝ) ≤ max 0 (2 * t - 1) := le_max_left _ _
  have hs1 : max 0 (2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith)
  rw [arcIsotopyRe_eq]
  exact (abs_convex_le hs0 hs1).trans_lt (max_lt (abs_arcStretch_sub_lt_sub hη hx0 hx)
    (abs_arcSpiral_lt (by linarith) hx0 (by linarith)))

/-- If `|a| ≤ r` then `r ^ 2 - a ^ 2` is non-negative. -/
private theorem sq_sub_sq_nonneg {r a : ℝ} (h : |a| ≤ r) : 0 ≤ r ^ 2 - a ^ 2 :=
  sub_nonneg.2 (sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2)

/-- For `1 / 2 ≤ t` the point of the arc with the parameter `x` is at distance `m - x` from the
centre `m`; for `t ≤ 1 / 2` its real part is the reparametrisation of `x`. So every arc is
injective. -/
theorem injOn_arcIsotopy {m d η t : ℝ} (hη : 0 ≤ η) (hd : 2 * η < d) (ht1 : t ≤ 1) :
    Set.InjOn (arcIsotopy m d η t) (Set.Iic (m - d / 2 - η)) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy
  have hre := congrArg Complex.re hxy
  have him := congrArg Complex.im hxy
  rw [arcIsotopy_re, arcIsotopy_re] at hre
  rw [arcIsotopy_im, arcIsotopy_im] at him
  rcases le_total t (1 / 2) with h | h
  · have hs : max 0 (2 * t - 1) = 0 := max_eq_left (by linarith)
    simp only [arcIsotopyRe, hs, zero_mul, add_zero] at hre
    exact (strictMono_arcStretch (by linarith) hd).injective (by linarith)
  · have hτ : max 0 (1 - 2 * t) = 0 := max_eq_left (by linarith)
    have hAx := sq_sub_sq_nonneg (abs_arcIsotopyRe_le hη hd ht1 hx)
    have hAy := sq_sub_sq_nonneg (abs_arcIsotopyRe_le hη hd ht1 hy)
    simp only [arcIsotopyIm, hτ, sub_zero, one_mul, zero_mul, add_zero, neg_inj] at him
    have h1 := (sqrt_inj hAx hAy).1 him
    have h2 : arcIsotopyRe m d η t x = arcIsotopyRe m d η t y := by linarith
    rw [h2] at h1
    have h3 : (m - x) ^ 2 = (m - y) ^ 2 := by linarith
    have h4 : m - x = m - y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h5 | h5
      · exact h5
      · linarith
    linarith

/-- For `c ≥ 0`, a complex number whose real and imaginary parts have squares with sum at most `c ^
2` has norm at most `c`. -/
private theorem norm_le_of_sq_le {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : z.re ^ 2 + z.im ^ 2 ≤ c ^ 2) :
    ‖z‖ ≤ c := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  exact abs_le_of_sq_le_sq' (by rw [h1]; exact h) hc |>.2

/-- The arcs stay within `3 d / 2` of the centre `m`. -/
theorem norm_arcIsotopy_sub_le {m d η t x : ℝ} (hη : 0 ≤ η) (hd : 2 * η < d) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hx0 : m - 3 * d / 2 + η ≤ x) (hx1 : x ≤ m - d / 2 - η) :
    ‖arcIsotopy m d η t x - (m : ℂ)‖ ≤ 3 * d / 2 := by
  have hτ0 : (0 : ℝ) ≤ max 0 (1 - 2 * t) := le_max_left _ _
  have hτ1 : max 0 (1 - 2 * t) ≤ 1 := max_le zero_le_one (by linarith)
  have ha := abs_arcIsotopyRe_le hη hd ht1 hx1
  have hA := sq_sub_sq_nonneg ha
  have hS := sq_sqrt hA
  have hS0 := sqrt_nonneg ((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2)
  have hD0 := arcDip_nonpos (m - d / 2) η (arcStretch m d η x)
  have hD1 := neg_le_arcDip hη (m - d / 2) (arcStretch m d η x)
  refine norm_le_of_sq_le (by linarith) ?_
  simp only [Complex.sub_re, Complex.sub_im, arcIsotopy_re, arcIsotopy_im, Complex.ofReal_re,
    Complex.ofReal_im, arcIsotopyIm]
  generalize max 0 (1 - 2 * t) = τ at hτ0 hτ1
  generalize arcDip (m - d / 2) η (arcStretch m d η x) = D at hD0 hD1
  generalize √((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) = S at hS hS0
  have h1 : (-((1 - τ) * S) + τ * D) ^ 2 ≤ (1 - τ) * S ^ 2 + τ * D ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hτ1) hτ0) (sq_nonneg (S + D))]
  have h2 : D ^ 2 ≤ η ^ 2 := sq_le_sq' hD1 (by linarith)
  have h3 : (1 - τ) * S ^ 2 + τ * D ^ 2 ≤ S ^ 2 + η ^ 2 := by
    nlinarith [sq_nonneg S, sq_nonneg D]
  nlinarith

/-! ### The arcs avoid the punctures -/

/-- The arcs never meet a point `m + (2 j + 1) d / 2` of the real axis, `j` an integer. -/
theorem arcIsotopy_ne_ofReal {m d η t x : ℝ} (hη : 0 < η) (hd : 2 * η < d) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hx0 : m - 3 * d / 2 + η ≤ x) (hx1 : x ≤ m - d / 2 - η) (j : ℤ) :
    arcIsotopy m d η t x ≠ ((m + (2 * j + 1) * d / 2 : ℝ) : ℂ) := by
  have hd0 : 0 < d := by linarith
  intro h
  rcases le_or_gt x (m - d) with hxl | hxr
  · rw [arcIsotopy_of_le hd0 hd.le t hxl] at h
    have h1 : x = m + (2 * j + 1) * d / 2 := Complex.ofReal_injective h
    have h2 : (-2 : ℝ) < j := by
      by_contra hc
      have : (2 * (j : ℝ) + 1) * d ≤ -3 * d :=
        mul_le_mul_of_nonneg_right (by linarith [not_lt.1 hc]) hd0.le
      linarith
    have h3 : (j : ℝ) < -1 := by
      by_contra hc
      have : -1 * d ≤ (2 * (j : ℝ) + 1) * d :=
        mul_le_mul_of_nonneg_right (by linarith [not_lt.1 hc]) hd0.le
      linarith
    have h2' : (-2 : ℤ) < j := by exact_mod_cast h2
    have h3' : j < (-1 : ℤ) := by exact_mod_cast h3
    omega
  · have ha := abs_arcIsotopyRe_lt hη ht1 hxr hx1
    have hA : 0 < (m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2 := by
      have := sq_lt_sq' (by linarith [(abs_lt.1 ha).1]) (abs_lt.1 ha).2
      linarith
    have hS := sqrt_pos.2 hA
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [arcIsotopy_re, Complex.ofReal_re] at hre
    rw [arcIsotopy_im, Complex.ofReal_im] at him
    rcases le_total t (1 / 2) with ht | ht
    · have hs : max 0 (2 * t - 1) = 0 := max_eq_left (by linarith)
      have hτ : max 0 (1 - 2 * t) = 1 - 2 * t := max_eq_right (by linarith)
      have hD := arcDip_nonpos (m - d / 2) η (arcStretch m d η x)
      rw [arcIsotopyIm, hτ] at him
      have h1 : (1 - (1 - 2 * t)) * √((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) = 0 := by
        have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (1 - 2 * t)) hS.le
        have h6 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - 2 * t) hD
        linarith
      have h2 : t = 0 := by
        rcases mul_eq_zero.1 h1 with h7 | h7
        · linarith
        · exact absurd h7 hS.ne'
      rw [h2] at him
      have h3 : arcDip (m - d / 2) η (arcStretch m d η x) = 0 := by linarith
      have h4 : η ≤ |arcStretch m d η x - (m - d / 2)| := by
        by_contra hc
        exact (arcDip_lt_zero (not_le.1 hc)).ne h3
      have hξ : arcStretch m d η x - m = (2 * j + 1) * d / 2 := by
        rw [arcIsotopyRe, hs] at hre
        linarith
      have hξ0 := (abs_lt.1 (abs_arcStretch_sub_lt_sub hη hxr hx1)).1
      have hξ1 : arcStretch m d η x ≤ m + d / 2 - η := by
        rw [← arcStretch_right hd]
        exact (strictMono_arcStretch hd0.le hd).monotone hx1
      have h5 : (-2 : ℝ) < j := by
        by_contra hc
        have : (2 * (j : ℝ) + 1) * d ≤ -3 * d :=
          mul_le_mul_of_nonneg_right (by linarith [not_lt.1 hc]) hd0.le
        linarith
      have h6 : (j : ℝ) < 0 := by
        by_contra hc
        have : 1 * d ≤ (2 * (j : ℝ) + 1) * d :=
          mul_le_mul_of_nonneg_right (by linarith [not_lt.1 hc]) hd0.le
        linarith
      have h5' : (-2 : ℤ) < j := by exact_mod_cast h5
      have h6' : j < (0 : ℤ) := by exact_mod_cast h6
      have h7 : j = -1 := by omega
      rw [h7] at hξ
      have h8 : arcStretch m d η x - (m - d / 2) = 0 := by
        push_cast at hξ
        linarith
      rw [h8, abs_zero] at h4
      linarith
    · have hτ : max 0 (1 - 2 * t) = 0 := max_eq_left (by linarith)
      rw [arcIsotopyIm, hτ] at him
      linarith

/-- The arcs stay in the closed unit disc when the disc of radius `3 d / 2` about `m` does. -/
theorem norm_arcIsotopy_le_one {m d η t x : ℝ} (hη : 0 ≤ η) (hd : 2 * η < d)
    (hm : ‖(m : ℂ)‖ + 3 * d / 2 ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : m - 3 * d / 2 + η ≤ x) (hx1 : x ≤ m - d / 2 - η) : ‖arcIsotopy m d η t x‖ ≤ 1 := by
  have h1 := norm_arcIsotopy_sub_le hη hd ht0 ht1 hx0 hx1
  have h2 : ‖arcIsotopy m d η t x‖ ≤ ‖arcIsotopy m d η t x - (m : ℂ)‖ + ‖(m : ℂ)‖ := by
    simpa using norm_add_le (arcIsotopy m d η t x - (m : ℂ)) (m : ℂ)
  linarith

/-! ### The right end and the modulus of continuity -/

/-- The square of `π` is less than `10`. -/
private theorem pi_sq_lt_ten : π ^ 2 < 10 := by
  have h1 := pi_lt_d2
  have h2 := pi_pos
  nlinarith

/-- The right end of every arc is within `2 √(d η)` of the point `m + d / 2`. -/
theorem norm_arcIsotopy_right_sub_le {m d η t : ℝ} (hη : 0 < η) (hd : 16 * η ≤ d) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ‖arcIsotopy m d η t (m - d / 2 - η) - ((m + d / 2 : ℝ) : ℂ)‖ ≤ 2 * √(d * η) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 2 * η < d := by linarith
  set x := m - d / 2 - η with hx
  have hs0 : (0 : ℝ) ≤ max 0 (2 * t - 1) := le_max_left _ _
  have hs1 : max 0 (2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith)
  have hτ0 : (0 : ℝ) ≤ max 0 (1 - 2 * t) := le_max_left _ _
  have hτ1 : max 0 (1 - 2 * t) ≤ 1 := max_le zero_le_one (by linarith)
  -- the two real parts that are interpolated
  have hξ : arcStretch m d η x - m = d / 2 - η := by
    rw [hx, arcStretch_right hd2]
    ring
  have habs : |x - m| = d / 2 + η := by
    rw [abs_of_nonpos (by rw [hx]; linarith), hx]
    ring
  have hp : DiscTwist.profile d |x - m| = 1 - 2 * η / d := by
    rw [habs, DiscTwist.profile_of_le_of_le hd0 (by linarith) (by linarith)]
    field_simp
    ring
  have hw : arcSpiral m d x = (d / 2 + η) * cos (2 * π * η / d) := by
    have h1 : π * (1 - 2 * η / d) = π - 2 * π * η / d := by ring
    have h2 : x - m = -(d / 2 + η) := by
      rw [hx]
      ring
    rw [arcSpiral, hp, h1, cos_pi_sub, h2]
    ring
  have hw1 : arcSpiral m d x ≤ d / 2 + η := by
    rw [hw]
    exact mul_le_of_le_one_right (by linarith) (cos_le_one _)
  have hw0 : d / 2 - η ≤ arcSpiral m d x := by
    have h1 := one_sub_sq_div_two_le_cos (x := 2 * π * η / d)
    have h2 : (2 * π * η / d) ^ 2 / 2 = 2 * π ^ 2 * (η / d) ^ 2 := by
      field_simp
    have h3 : η / d ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hd0 (by norm_num)]
      linarith
    have h4 : 0 ≤ η / d := by positivity
    have h5 : (d / 2 + η) * (2 * π ^ 2 * (η / d) ^ 2) ≤ 2 * η := by
      have h6 : (d / 2 + η) * (η / d) = η / 2 + η * (η / d) := by
        field_simp
      have h7 : 2 * π ^ 2 * (η / d) ≤ 2 * 10 * (1 / 16) := by
        have := pi_sq_lt_ten
        nlinarith [sq_nonneg π]
      have h8 : η * (η / d) ≤ η * (1 / 16) := mul_le_mul_of_nonneg_left h3 hη.le
      calc (d / 2 + η) * (2 * π ^ 2 * (η / d) ^ 2)
          = ((d / 2 + η) * (η / d)) * (2 * π ^ 2 * (η / d)) := by ring
        _ ≤ (η / 2 + η * (1 / 16)) * (2 * 10 * (1 / 16)) := by
            rw [h6]
            exact mul_le_mul (by linarith) h7 (by positivity) (by positivity)
        _ ≤ 2 * η := by linarith
    rw [hw]
    have h9 : (d / 2 + η) * (1 - (2 * π * η / d) ^ 2 / 2) ≤
        (d / 2 + η) * cos (2 * π * η / d) := mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [h2] at h9
    linarith
  -- the real part at the right end
  have ha0 : d / 2 - η ≤ arcIsotopyRe m d η t x := by
    rw [arcIsotopyRe_eq, hξ]
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hw0)]
  have ha1 : arcIsotopyRe m d η t x ≤ d / 2 + η := by
    rw [arcIsotopyRe_eq, hξ]
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hw1), mul_nonneg (sub_nonneg.2 hs1) hη.le]
  -- the imaginary part at the right end
  have hA : (m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2 ≤ (3 / 2 * √(d * η)) ^ 2 := by
    have h1 : m - x = d / 2 + η := by
      rw [hx]
      ring
    rw [mul_pow, sq_sqrt (by positivity), h1]
    nlinarith
  have hS : √((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) ≤ 3 / 2 * √(d * η) :=
    sqrt_le_iff.2 ⟨by positivity, hA⟩
  have hS0 := sqrt_nonneg ((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2)
  have hD : arcDip (m - d / 2) η (arcStretch m d η x) = 0 := by
    apply arcDip_of_le
    have h1 : arcStretch m d η x - (m - d / 2) = d - η := by linarith
    rw [h1, abs_of_nonneg (by linarith)]
    linarith
  have hb : |arcIsotopyIm m d η t x| ≤ 3 / 2 * √(d * η) := by
    rw [arcIsotopyIm, hD, mul_zero, add_zero, abs_neg, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hτ1), abs_of_nonneg hS0]
    have h1 : (1 - max 0 (1 - 2 * t)) * √((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) ≤
        1 * √((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    linarith
  have hη' : 4 * η ≤ √(d * η) := by
    rw [le_sqrt (by linarith) (by positivity)]
    nlinarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : |(arcIsotopy m d η t x - ((m + d / 2 : ℝ) : ℂ)).re| ≤ η := by
    rw [Complex.sub_re, arcIsotopy_re, Complex.ofReal_re, abs_le]
    constructor <;> linarith
  have him : |(arcIsotopy m d η t x - ((m + d / 2 : ℝ) : ℂ)).im| ≤ 3 / 2 * √(d * η) := by
    rw [Complex.sub_im, arcIsotopy_im, Complex.ofReal_im, sub_zero]
    exact hb
  linarith

/-- The square roots of two non-negative numbers `A` and `B` differ by at most the square root of
`|A - B|`. -/
private theorem abs_sqrt_sub_sqrt_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |√A - √B| ≤ √|A - B| := by
  wlog h : B ≤ A generalizing A B
  · rw [abs_sub_comm, abs_sub_comm A B]
    exact this hB hA (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.2 h),
    sub_le_iff_le_add, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := sq_sqrt (sub_nonneg.2 h)
  have h2 := sq_sqrt hB
  nlinarith [mul_nonneg (sqrt_nonneg (A - B)) (sqrt_nonneg B)]

/-- The arcs have a common modulus of continuity: two points of one arc with the parameters `x`
and `x'` are at distance at most `20 √(d |x - x'|)`. -/
theorem norm_arcIsotopy_sub_arcIsotopy_le {m d η t x x' : ℝ} (hη : 0 < η) (hd : 16 * η ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : m - 3 * d / 2 + η ≤ x) (hx1 : x ≤ m - d / 2 - η)
    (hx0' : m - 3 * d / 2 + η ≤ x') (hx1' : x' ≤ m - d / 2 - η) :
    ‖arcIsotopy m d η t x - arcIsotopy m d η t x'‖ ≤ 20 * √(d * |x - x'|) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 2 * η < d := by linarith
  have hΔ0 : 0 ≤ |x - x'| := abs_nonneg _
  have hΔd : |x - x'| ≤ d := by
    rw [abs_le]
    constructor <;> linarith
  have hs0 : (0 : ℝ) ≤ max 0 (2 * t - 1) := le_max_left _ _
  have hs1 : max 0 (2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith)
  have hτ0 : (0 : ℝ) ≤ max 0 (1 - 2 * t) := le_max_left _ _
  have hτ1 : max 0 (1 - 2 * t) ≤ 1 := max_le zero_le_one (by linarith)
  have hκ : 2 * d / (d - 2 * η) ≤ 16 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hπ : π < 63 / 20 := by
    have := pi_lt_d2
    norm_num at this ⊢
    exact this
  -- the real parts
  have hξ : |arcStretch m d η x - arcStretch m d η x'| ≤ 23 / 7 * |x - x'| :=
    (abs_arcStretch_sub_le hd0.le hd2 x x').trans
      (mul_le_mul_of_nonneg_right (by linarith) hΔ0)
  have hw : |arcSpiral m d x - arcSpiral m d x'| ≤ 209 / 20 * |x - x'| :=
    (abs_arcSpiral_sub_le hd0 (by rw [abs_le]; constructor <;> linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hΔ0)
  have ha : |arcIsotopyRe m d η t x - arcIsotopyRe m d η t x'| ≤ 209 / 20 * |x - x'| := by
    have h1 : arcIsotopyRe m d η t x - arcIsotopyRe m d η t x' =
        (1 - max 0 (2 * t - 1)) * (arcStretch m d η x - arcStretch m d η x') +
          max 0 (2 * t - 1) * (arcSpiral m d x - arcSpiral m d x') := by
      rw [arcIsotopyRe_eq, arcIsotopyRe_eq]
      ring
    rw [h1]
    exact (abs_convex_le hs0 hs1).trans (max_le (by linarith) hw)
  -- the radicands
  have hax := abs_arcIsotopyRe_le hη.le hd2 ht1 hx1
  have hax' := abs_arcIsotopyRe_le hη.le hd2 ht1 hx1'
  have hA := sq_sub_sq_nonneg hax
  have hA' := sq_sub_sq_nonneg hax'
  have hAA : |(m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2 -
      ((m - x') ^ 2 - arcIsotopyRe m d η t x' ^ 2)| ≤ 36 * (d * |x - x'|) := by
    have h1 : (m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2 -
        ((m - x') ^ 2 - arcIsotopyRe m d η t x' ^ 2) =
        (x' - x) * ((m - x) + (m - x')) -
          (arcIsotopyRe m d η t x - arcIsotopyRe m d η t x') *
            (arcIsotopyRe m d η t x + arcIsotopyRe m d η t x') := by
      ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm x' x]
    have h3 : |(m - x) + (m - x')| ≤ 3 * d := by
      rw [abs_le]
      constructor <;> linarith
    have h4 : |arcIsotopyRe m d η t x + arcIsotopyRe m d η t x'| ≤ 3 * d :=
      (abs_add_le _ _).trans (by linarith)
    have h5 : |x - x'| * |(m - x) + (m - x')| ≤ |x - x'| * (3 * d) :=
      mul_le_mul_of_nonneg_left h3 hΔ0
    have h6 : |arcIsotopyRe m d η t x - arcIsotopyRe m d η t x'| *
        |arcIsotopyRe m d η t x + arcIsotopyRe m d η t x'| ≤ 209 / 20 * |x - x'| * (3 * d) :=
      mul_le_mul ha h4 (abs_nonneg _) (by positivity)
    have h7 : 0 ≤ d * |x - x'| := by positivity
    nlinarith
  have hS : |√((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) -
      √((m - x') ^ 2 - arcIsotopyRe m d η t x' ^ 2)| ≤ 6 * √(d * |x - x'|) := by
    refine (abs_sqrt_sub_sqrt_le hA hA').trans (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith
  -- the imaginary parts
  have hD : |arcDip (m - d / 2) η (arcStretch m d η x) -
      arcDip (m - d / 2) η (arcStretch m d η x')| ≤ 23 / 7 * |x - x'| :=
    (abs_arcDip_sub_le _ _ _ _).trans hξ
  have hb : |arcIsotopyIm m d η t x - arcIsotopyIm m d η t x'| ≤
      6 * √(d * |x - x'|) + 23 / 7 * |x - x'| := by
    have h1 : arcIsotopyIm m d η t x - arcIsotopyIm m d η t x' =
        -((1 - max 0 (1 - 2 * t)) * (√((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) -
          √((m - x') ^ 2 - arcIsotopyRe m d η t x' ^ 2))) +
        max 0 (1 - 2 * t) * (arcDip (m - d / 2) η (arcStretch m d η x) -
          arcDip (m - d / 2) η (arcStretch m d η x')) := by
      simp only [arcIsotopyIm]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_nonneg (sub_nonneg.2 hτ1)]
    have h2 : (1 - max 0 (1 - 2 * t)) * |√((m - x) ^ 2 - arcIsotopyRe m d η t x ^ 2) -
        √((m - x') ^ 2 - arcIsotopyRe m d η t x' ^ 2)| ≤ 1 * (6 * √(d * |x - x'|)) :=
      mul_le_mul (by linarith) hS (abs_nonneg _) zero_le_one
    have h3 : max 0 (1 - 2 * t) * |arcDip (m - d / 2) η (arcStretch m d η x) -
        arcDip (m - d / 2) η (arcStretch m d η x')| ≤ 1 * (23 / 7 * |x - x'|) :=
      mul_le_mul hτ1 hD (abs_nonneg _) zero_le_one
    linarith
  have hΔ' : |x - x'| ≤ √(d * |x - x'|) := by
    rw [le_sqrt hΔ0 (by positivity)]
    nlinarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre : |(arcIsotopy m d η t x - arcIsotopy m d η t x').re| ≤ 209 / 20 * |x - x'| := by
    have h1 : m + arcIsotopyRe m d η t x - (m + arcIsotopyRe m d η t x') =
        arcIsotopyRe m d η t x - arcIsotopyRe m d η t x' := by ring
    rw [Complex.sub_re, arcIsotopy_re, arcIsotopy_re, h1]
    exact ha
  have him : |(arcIsotopy m d η t x - arcIsotopy m d η t x').im| ≤
      6 * √(d * |x - x'|) + 23 / 7 * |x - x'| := by
    rw [Complex.sub_im, arcIsotopy_im, arcIsotopy_im]
    exact hb
  linarith

/-! ### The standard punctures -/

/-- For the standard punctures, with the centre at the midpoint of the punctures `a + 1` and
`a + 2` and with `d` the distance of neighbouring punctures, the arcs never meet a puncture. -/
theorem arcIsotopy_notMem_punctures {n : ℕ} (a : ℕ) {η t x : ℝ} (hη : 0 < η)
    (hd : 2 * η < 2 / ((n : ℝ) + 1)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : standardMid n (a + 1) - 3 * (2 / ((n : ℝ) + 1)) / 2 + η ≤ x)
    (hx1 : x ≤ standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 - η) :
    arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t x ∉
      punctures (standardPunctures n) := by
  intro h
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 h
  refine arcIsotopy_ne_ofReal hη hd ht0 ht1 hx0 hx1 ((j : ℤ) - a - 2) ?_
  rw [← hj]
  congr 1
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [standardCoord, standardMid]
  push_cast
  field_simp
  ring

/-- In the same setting the arcs stay in the closed unit disc. -/
theorem norm_arcIsotopy_standard_le_one {n a : ℕ} (ha : a + 1 < n - 1) {η t x : ℝ} (hη : 0 ≤ η)
    (hd : 2 * η < 2 / ((n : ℝ) + 1)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : standardMid n (a + 1) - 3 * (2 / ((n : ℝ) + 1)) / 2 + η ≤ x)
    (hx1 : x ≤ standardMid n (a + 1) - 2 / ((n : ℝ) + 1) / 2 - η) :
    ‖arcIsotopy (standardMid n (a + 1)) (2 / ((n : ℝ) + 1)) η t x‖ ≤ 1 := by
  refine norm_arcIsotopy_le_one hη hd ?_ ht0 ht1 hx0 hx1
  refine norm_standardMid_add_le ha (le_of_eq ?_)
  ring

end Braid
