import Canon.Lemmas.ComplementaryLemmas.FigureEight.Saddle
import Mathlib.Analysis.Convex.Deriv

/-!
# The size of the terms of Habiro's sum for the figure-eight knot

For small `u` with `Re u > 0` the rate of the terms of Habiro's sum for the figure-eight knot at
`q = exp ((u + 2πi) / N)` has its largest real part over the segment `[3/4, 7/8]` at the critical
point, up to an error of second order in `Re u`; away from the critical point it is smaller by a
constant.

## Main definitions

* `ComplementaryLemmas.FigureEight.saddle`: the critical point.

## Main results

* `ComplementaryLemmas.FigureEight.exists_rate_le`: the rate over the segment.
* `ComplementaryLemmas.FigureEight.exists_rate_le_sub`: the rate away from the critical point.
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real

namespace ComplementaryLemmas.FigureEight

/-- The critical point of the rate of the terms. -/
def saddle (u : ℂ) : ℂ := saddleAngle u / angle u

variable {u : ℂ}

theorem angle_mul_saddle (hu : 0 < u.re) : angle u * saddle u = saddleAngle u :=
  mul_div_cancel₀ _ (angle_ne_zero hu)

theorem re_angle_mul (u : ℂ) (x y : ℝ) :
    (angle u * (x + y * I)).re = u.re * x - (angle u).im * y := by
  simp [mul_re, angle_re]

theorem continuousAt_saddle : ContinuousAt saddle 0 := by
  refine analyticAt_saddleAngle.continuousAt.div (by unfold angle; fun_prop) ?_
  simp [angle, Real.pi_ne_zero]

theorem saddle_zero : saddle 0 = (5 / 6 : ℝ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [saddle, saddleAngle_zero, angle]
  push_cast
  field_simp
  ring

/-- **The saddle lies a little above `5/6`.** -/
theorem exists_saddle_mem : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → 0 < u.re →
    (6 ≤ (angle u).im ∧ (angle u).im ≤ 7) ∧ |(saddle u).re - 5 / 6| ≤ 1 / 100 ∧
    (u.re / 2 ≤ (angle u).im * (saddle u).im ∧ (angle u).im * (saddle u).im ≤ u.re) ∧
    rateSlope u (saddle u) = 0 := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_abs_re_saddleAngle_le
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_critical.and
    ((continuous_re.continuousAt.comp continuousAt_saddle).eventually (Ioo_mem_nhds
      (a := 5 / 6 - 1 / 100) (b := 5 / 6 + 1 / 100) (by simp [saddle_zero])
      (by simp [saddle_zero]))))
  refine ⟨min ε₁ (min ε₂ (1 / 100)), by positivity, fun u hu hu0 => ?_⟩
  simp only [lt_min_iff] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨⟨-, -, hcrit⟩, hx1, hx2⟩ := h2 u (mem_ball_zero_iff.2 hu2)
  have hx1' : 5 / 6 - 1 / 100 < (saddle u).re := hx1
  have hx2' : (saddle u).re < 5 / 6 + 1 / 100 := hx2
  have him := abs_le.1 ((abs_im_le_norm u).trans hu3.le)
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hre' : u.re * (saddle u).re - (angle u).im * (saddle u).im = (saddleAngle u).re := by
    rw [← angle_mul_saddle hu0, mul_re, angle_re]
  have hφ := abs_le.1 (h1 u hu1)
  rw [abs_of_pos hu0] at hφ
  have i1 := mul_lt_mul_of_pos_left hx1' hu0
  have i2 := mul_lt_mul_of_pos_left hx2' hu0
  refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [angle_im]
    constructor <;> linarith
  · rw [rateSlope, angle_mul_saddle hu0]
    exact hcrit

/-- A function with second derivative at most `-k` near its critical point. -/
theorem le_sub_mul_sq {φ φ' φ'' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) {a x k : ℝ}
    (ha : a ∈ interior D) (hx : x ∈ D) (h1 : ∀ t ∈ D, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ D, HasDerivAt φ' (φ'' t) t) (h0 : φ' a = 0) (hk : ∀ t ∈ D, φ'' t ≤ -k) :
    φ x ≤ φ a - k / 2 * (x - a) ^ 2 := by
  have d1 : ∀ t ∈ D, HasDerivAt (fun t => -φ t - k / 2 * (t - a) ^ 2) (-φ' t - k * (t - a)) t :=
    fun t ht => ((h1 t ht).neg.sub ((((hasDerivAt_id t).sub_const a).pow 2).const_mul
      (k / 2))).congr_deriv (by simp; ring)
  have d2 : ∀ t ∈ D, HasDerivAt (fun t => -φ' t - k * (t - a)) (-φ'' t - k) t := fun t ht =>
    ((h2 t ht).neg.sub (((hasDerivAt_id t).sub_const a).const_mul k)).congr_deriv (by simp)
  have hc := convexOn_of_hasDerivWithinAt2_nonneg hD
    (fun t ht => (d1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d1 t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (d2 t (interior_subset ht)).hasDerivWithinAt)
    fun t ht => by linarith [hk t (interior_subset ht)]
  have h := hc.isMinOn_of_rightDeriv_eq_zero ha (by
    rw [((d1 a (interior_subset ha)).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi a), h0]
    ring) hx
  have h' : -φ a - k / 2 * (a - a) ^ 2 ≤ -φ x - k / 2 * (x - a) ^ 2 := h
  rw [sub_self] at h'
  linarith

/-- Points over the segment `[3/4, 7/8]` that lie in the strip. -/
theorem mem_strip {x y : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) (7 / 8)) (hu : 0 < u.re)
    (h1 : -(u.re / 8) < (angle u).im * y) (h2 : (angle u).im * y ≤ u.re) :
    (x + y * I : ℂ) ∈ strip u := by
  have h3 := mul_le_mul_of_nonneg_left hx.1 hu.le
  have h4 := mul_le_mul_of_nonneg_left hx.2 hu.le
  constructor
  · rw [sub_re, re_angle_mul]
    linarith
  · rw [add_re, re_angle_mul]
    linarith

/-- The rate along the horizontal line through the saddle. -/
theorem re_termRate_le_of_line {v : ℝ} (hu : 0 < u.re) (hv : (saddle u).im = v)
    (hx₀ : (saddle u).re ∈ Ioo (3 / 4 : ℝ) (7 / 8)) (h0 : rateSlope u (saddle u) = 0)
    (hreg : ∀ x ∈ Icc (3 / 4 : ℝ) (7 / 8), (x + v * I : ℂ) ∈ strip u ∧
      1 - exp (-(u - angle u * (x + v * I))) ∈ slitPlane ∧
      1 - exp (-(u + angle u * (x + v * I))) ∈ slitPlane ∧ (rateCurvature u (x + v * I)).re ≤ -3)
    {x : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) (7 / 8)) :
    (termRate u (x + v * I)).re ≤ (termRate u (saddle u)).re - 3 / 2 * (x - (saddle u).re) ^ 2 := by
  have hz : ((saddle u).re + v * I : ℂ) = saddle u := hv ▸ re_add_im _
  have hl : ∀ t : ℂ, HasDerivAt (fun t : ℂ => t + v * I) 1 t := fun t =>
    (hasDerivAt_id t).add_const _
  have h := le_sub_mul_sq (convex_Icc (3 / 4 : ℝ) (7 / 8)) (interior_Icc (a := (3 / 4 : ℝ)) ▸ hx₀)
    hx (φ := fun t : ℝ => (termRate u (t + v * I)).re)
    (φ' := fun t : ℝ => (rateSlope u (t + v * I)).re)
    (φ'' := fun t : ℝ => (rateCurvature u (t + v * I)).re)
    (fun t ht => by
      simpa using ((hasDerivAt_termRate hu (hreg t ht).1).comp (t : ℂ) (hl t)).real_of_complex)
    (fun t ht => by
      simpa using ((hasDerivAt_rateSlope (hreg t ht).2.1 (hreg t ht).2.2.1).comp (t : ℂ)
        (hl t)).real_of_complex)
    (by simp [hz, h0]) fun t ht => (hreg t ht).2.2.2
  simpa only [hz] using h

/-- The rate along vertical lines. -/
theorem re_termRate_le_add {x y v : ℝ} (hu : 0 < u.re) (hu' : u.re ≤ 1) (hyv : y ≤ v)
    (hreg : ∀ t ∈ Icc y v, (x + t * I : ℂ) ∈ strip u ∧ |(angle u * (x + t * I)).re| ≤ u.re ∧
      rateSlope u (x + t * I) = log (factor u (x + t * I)) ∧ 1 / 4 ≤ (factor u (x + t * I)).re) :
    (termRate u (x + y * I)).re ≤ (termRate u (x + v * I)).re + 64 * u.re * (v - y) := by
  have hl : ∀ t : ℂ, HasDerivAt (fun t : ℂ => (x : ℂ) + t * I) I t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const I).const_add (x : ℂ)
  have hd : ∀ t ∈ Icc y v, HasDerivAt (fun t : ℂ => termRate u (x + t * I))
      (rateSlope u (x + t * I) * I) (t : ℂ) := fun t ht =>
    HasDerivAt.comp (h₂ := termRate u) (t : ℂ) (hasDerivAt_termRate hu (hreg t ht).1) (hl t)
  have h := (convex_Icc y v).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 64 * u.re)
    (f := fun t : ℝ => (termRate u (x + t * I)).re)
    (f' := fun t : ℝ => (rateSlope u (x + t * I) * I).re)
    (fun t ht => (hd t ht).real_of_complex.hasDerivWithinAt)
    (fun t ht => by
      obtain ⟨-, h1, h2, h3⟩ := hreg t ht
      have h4 := abs_im_factor_le (u := u) (by rwa [abs_of_pos hu]) (h1.trans hu')
      rw [abs_of_pos hu] at h4
      rw [mul_I_re, norm_neg, Real.norm_eq_abs, h2]
      linarith [abs_im_log_le h3])
    (right_mem_Icc.2 hyv) (left_mem_Icc.2 hyv)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm y, abs_of_nonneg (sub_nonneg.2 hyv)] at h
  linarith [(le_abs_self _).trans h]

/-- **The rate of the terms near the saddle.** -/
theorem exists_rate_le : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → 0 < u.re →
    (∀ x ∈ Icc (3 / 4 : ℝ) (7 / 8), (termRate u (x + (saddle u).im * I)).re ≤
      (termRate u (saddle u)).re - 3 / 2 * (x - (saddle u).re) ^ 2) ∧
    ∀ x ∈ Icc (3 / 4 : ℝ) (7 / 8), ∀ y ≤ (saddle u).im, -(u.re / 8) < (angle u).im * y →
      (termRate u (x + y * I)).re ≤
        (termRate u (saddle u)).re - 3 / 2 * (x - (saddle u).re) ^ 2 + 32 * u.re ^ 2 := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_region
  obtain ⟨ε₂, hε₂, h2⟩ := exists_saddle_mem
  refine ⟨min (min ε₁ ε₂) 1, by positivity, fun u hu hu0 => ?_⟩
  simp only [lt_min_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  obtain ⟨⟨hθ1, hθ2⟩, hx₀, ⟨hv1, hv2⟩, h0⟩ := h2 u hu2 hu0
  have hr := (le_abs_self _).trans (abs_re_le_norm u)
  have hx₀' := abs_le.1 hx₀
  -- the region
  have hreg : ∀ x ∈ Icc (3 / 4 : ℝ) (7 / 8), ∀ y : ℝ, -(u.re / 8) < (angle u).im * y →
      (angle u).im * y ≤ u.re → _ := fun x hx y hy1 hy2 => h1 u (x + y * I) hu1 ⟨x, hx, by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith⟩
  have hline : ∀ x ∈ Icc (3 / 4 : ℝ) (7 / 8), _ := fun x hx =>
    re_termRate_le_of_line hu0 rfl ⟨by linarith, by linarith⟩ h0 (fun t ht => by
      obtain ⟨g1, g2, -, -, g3⟩ := hreg t ht _ (by linarith) hv2
      exact ⟨mem_strip ht hu0 (by linarith) hv2, g1, g2, g3⟩) hx
  refine ⟨hline, fun x hx y hy hy1 => ?_⟩
  have h3 : ∀ t ∈ Icc y (saddle u).im,
      -(u.re / 8) < (angle u).im * t ∧ (angle u).im * t ≤ u.re := fun t ht =>
    ⟨hy1.trans_le (mul_le_mul_of_nonneg_left ht.1 (by linarith)),
      (mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans hv2⟩
  have h4 := re_termRate_le_add hu0 (by linarith) hy fun t ht => by
    obtain ⟨-, -, g1, g2, -⟩ := hreg x hx t (h3 t ht).1 (h3 t ht).2
    refine ⟨mem_strip hx hu0 (h3 t ht).1 (h3 t ht).2, ?_, g1, g2⟩
    have i1 := mul_le_mul_of_nonneg_left hx.1 hu0.le
    have i2 := mul_le_mul_of_nonneg_left hx.2 hu0.le
    rw [re_angle_mul, abs_le]
    constructor <;> linarith [(h3 t ht).1, (h3 t ht).2]
  have h5 : (saddle u).im - y ≤ u.re / 2 := by
    have := mul_le_mul_of_nonneg_right hθ1 (sub_nonneg.2 hy)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 64 * u.re by linarith)
  linarith [hline x hx]

/-- The Lobachevsky function has its strict maximum on `[0, π/2]` at `π/6`. -/
theorem lobachevsky_lt_of_ne {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) (hx : x ≠ π / 6) :
    Hyperbolic.lobachevsky x < Hyperbolic.lobachevsky (π / 6) := by
  have hπ := Real.pi_pos
  have hd : ∀ t ∈ Ioo (0 : ℝ) (π / 2),
      deriv Hyperbolic.lobachevsky t = -Real.log (2 * Real.sin t) :=
    fun t ht => (Hyperbolic.hasDerivAt_lobachevsky_log (Real.sin_pos_of_pos_of_lt_pi ht.1
      (by linarith [ht.2])).ne').deriv
  rcases hx.lt_or_gt with h | h
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 6))
      Hyperbolic.lobachevsky_continuous.continuousOn (fun t ht => ?_) ⟨h0, h.le⟩
      ⟨by positivity, le_rfl⟩ h
    rw [interior_Icc] at ht
    have h2 := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    have h3 : Real.sin t < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1]) (by linarith) ht.2
    rw [hd t ⟨ht.1, by linarith [ht.2]⟩]
    linarith [Real.log_neg (show 0 < 2 * Real.sin t by linarith) (by linarith)]
  · refine strictAntiOn_of_deriv_neg (convex_Icc (π / 6) (π / 2))
      Hyperbolic.lobachevsky_continuous.continuousOn (fun t ht => ?_)
      ⟨le_rfl, by linarith⟩ ⟨h.le, h1⟩ h
    rw [interior_Icc] at ht
    have h3 : 1 / 2 < Real.sin t := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) ht.2.le ht.1
    rw [hd t ⟨by linarith [ht.1], ht.2⟩]
    linarith [Real.log_pos (show 1 < 2 * Real.sin t by linarith)]

theorem neg_lobachevsky_lt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≠ 5 / 6) :
    -Hyperbolic.lobachevsky (π * x) < Hyperbolic.lobachevsky (π / 6) := by
  have hπ := Real.pi_pos
  have h2 : 0 < Hyperbolic.lobachevsky (π / 6) := by
    have h3 := lobachevsky_lt_of_ne le_rfl (by positivity) (show (0 : ℝ) ≠ π / 6 by positivity)
    rwa [Hyperbolic.lobachevsky_zero] at h3
  rcases le_total x (1 / 2) with h | h
  · linarith [Hyperbolic.lobachevsky_nonneg (x := π * x) (by positivity) (by nlinarith)]
  · rw [← Hyperbolic.lobachevsky_pi_sub]
    refine lobachevsky_lt_of_ne (by nlinarith) (by nlinarith) fun h3 => hx ?_
    have h4 : π * (1 - x - 1 / 6) = 0 := by linarith
    linarith [(mul_eq_zero.1 h4).resolve_left hπ.ne']

/-- The rate of the terms at `u = 0`. -/
theorem termRate_zero (x : ℝ) :
    termRate 0 x = ((-(2 / π * Hyperbolic.lobachevsky (π * x)) : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := expDilog_sub (2 * π * x)
  rw [termRate, angle, zero_add, zero_add, zero_sub, zero_mul, zero_add,
    show 2 * (π : ℂ) * I * x = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring, h,
    show 2 * π * x / 2 = π * x by ring]
  push_cast
  field_simp
  ring

theorem continuousWithinAt_termRate {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousWithinAt (fun p : ℂ × ℝ => termRate p.1 p.2)
      {p : ℂ × ℝ | 0 ≤ p.1.re ∧ p.2 ∈ Icc (0 : ℝ) 1} (0, x) := by
  have h1 : ∀ p : ℂ × ℝ, p ∈ {p : ℂ × ℝ | 0 ≤ p.1.re ∧ p.2 ∈ Icc (0 : ℝ) 1} →
      0 ≤ (p.1 + angle p.1 * p.2).re ∧ 0 ≤ (p.1 - angle p.1 * p.2).re := fun p hp => by
    obtain ⟨hp1, hp2, hp3⟩ := hp
    rw [add_re, sub_re, re_mul_ofReal, angle_re]
    constructor <;> nlinarith
  have h0 : ((0 : ℂ), x) ∈ {p : ℂ × ℝ | 0 ≤ p.1.re ∧ p.2 ∈ Icc (0 : ℝ) 1} := ⟨by simp, hx⟩
  have c1 : Continuous fun p : ℂ × ℝ => p.1 + angle p.1 * p.2 := by
    unfold angle
    fun_prop
  have c2 : Continuous fun p : ℂ × ℝ => p.1 - angle p.1 * p.2 := by
    unfold angle
    fun_prop
  have c3 : Continuous fun p : ℂ × ℝ => angle p.1 := by
    unfold angle
    fun_prop
  have d1 := continuousOn_expDilog.comp c1.continuousOn fun p hp => (h1 p hp).1
  have d2 := continuousOn_expDilog.comp c2.continuousOn fun p hp => (h1 p hp).2
  refine ContinuousWithinAt.add (by fun_prop)
    (((d1 _ h0).sub (d2 _ h0)).div c3.continuousWithinAt ?_)
  simp [angle, Real.pi_ne_zero]

theorem termRate_saddle (hu : 0 < u.re) : termRate u (saddle u) = growth u / angle u := by
  have hθ := angle_ne_zero hu
  rw [termRate, growth, saddle, mul_div_cancel₀ _ hθ]
  field_simp

/-- **Away from the saddle the terms are exponentially smaller.** -/
theorem exists_rate_le_sub : ∃ ε > 0, ∃ δ > 0, ∀ u : ℂ, ‖u‖ < ε → 0 < u.re →
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∉ Ioo (4 / 5 : ℝ) (43 / 50) →
      (termRate u x).re ≤ (termRate u (saddle u)).re - δ := by
  have hπ := Real.pi_pos
  set ς := 2 / π * Hyperbolic.lobachevsky (π / 6) with hς
  set K := Icc (0 : ℝ) 1 \ Ioo (4 / 5 : ℝ) (43 / 50) with hK
  have hKc : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  obtain ⟨δ, hδ, hδK⟩ :
      ∃ δ > 0, ∀ x ∈ K, -(2 / π * Hyperbolic.lobachevsky (π * x)) < ς - 3 * δ := by
    obtain ⟨x₁, hx₁, hmax⟩ := hKc.exists_isMaxOn ⟨0, by
      simp [hK]
      norm_num⟩
      (f := fun x => -(2 / π * Hyperbolic.lobachevsky (π * x)))
      (by have := Hyperbolic.lobachevsky_continuous; fun_prop)
    have h1 : -(2 / π * Hyperbolic.lobachevsky (π * x₁)) < ς := by
      rw [hς, ← mul_neg]
      exact mul_lt_mul_of_pos_left (neg_lobachevsky_lt hx₁.1.1 hx₁.1.2 fun h => hx₁.2 (by
        rw [h]
        constructor <;> norm_num)) (by positivity)
    refine ⟨(ς - -(2 / π * Hyperbolic.lobachevsky (π * x₁))) / 4, by linarith, fun x hx => ?_⟩
    have h2 : -(2 / π * Hyperbolic.lobachevsky (π * x)) ≤
        -(2 / π * Hyperbolic.lobachevsky (π * x₁)) := hmax hx
    linarith
  have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ x ∈ K, 0 ≤ u.re → x ∈ Icc (0 : ℝ) 1 →
      (termRate u x).re < ς - 3 * δ := by
    refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 : Tendsto (fun p : ℂ × ℝ => (termRate p.1 p.2).re)
        (𝓝[{p : ℂ × ℝ | 0 ≤ p.1.re ∧ p.2 ∈ Icc (0 : ℝ) 1}] (0, x)) (𝓝 (termRate 0 x).re) :=
      (continuous_re.tendsto _).comp (continuousWithinAt_termRate hx.1).tendsto
    rw [termRate_zero, ofReal_re] at h2
    exact (eventually_nhdsWithin_iff.1 (h2.eventually_lt_const (hδK x hx))).mono
      fun p hp hp1 hp2 => hp ⟨hp1, hp2⟩
  obtain ⟨ε₀, hε₀, G, hG, hG0, hGu⟩ := exists_potential
  have h3 : ∀ᶠ u in 𝓝 (0 : ℂ), ς - δ < (G u / angle u).re := by
    have h4 : ContinuousAt (fun u => G u / angle u) 0 :=
      (hG 0 (by simpa using hε₀)).continuousAt.div (by unfold angle; fun_prop)
        (by simp [angle, Real.pi_ne_zero])
    refine ((continuous_re.tendsto _).comp h4.tendsto).eventually_const_lt ?_
    have h5 : G 0 / angle 0 = (ς : ℂ) := by
      have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [hG0, hς, Hyperbolic.lobachevsky_pi_div_six, angle]
      push_cast
      field_simp
      ring
    rw [h5, ofReal_re]
    linarith
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h3)
  refine ⟨min ε ε₀, lt_min hε hε₀, δ, hδ, fun u hu hu0 x hx0 hx1 hx => ?_⟩
  obtain ⟨hu1, hu2⟩ := lt_min_iff.1 hu
  obtain ⟨h7, h8⟩ := h6 u (mem_ball_zero_iff.2 hu1)
  rw [hGu u hu2 hu0, ← termRate_saddle hu0] at h8
  linarith [h7 x ⟨⟨hx0, hx1⟩, hx⟩ hu0.le ⟨hx0, hx1⟩]

end ComplementaryLemmas.FigureEight
