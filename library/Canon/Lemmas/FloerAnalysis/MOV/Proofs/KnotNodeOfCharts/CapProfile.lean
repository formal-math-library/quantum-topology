/-
Profiles from a horizontal and a vertical coordinate, and the capped profile of normal charts.
-/
import Canon.Lemmas.FloerAnalysis.MOV.NormalChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.ProfileTurn
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The capped profile as a parametrised profile

A horizontal and a vertical coordinate give a profile when the vertical one is blended near the
ends into the parameter.  So the profile of a normal chart, two verticals and a cap, is the image
of a profile.

## Main results

* `FloerAnalysis.MOV.exists_isArcProfile_blend`: the blend.
* `FloerAnalysis.MOV.exists_isArcProfile_image_eq`: the capped profile is the image of a profile.
-/

noncomputable section

open Set Function Filter Real Topology
open scoped ContDiff

namespace FloerAnalysis.MOV

/-- The blending function: zero for `|s| ≤ 5 / 4`, one for `3 / 2 ≤ |s|`. -/
def blend (s : ℝ) : ℝ :=
  smoothTransition ((s ^ 2 - 25 / 16) / (11 / 16))

/-- The slope of the blending function has the sign of the parameter. -/
theorem exists_hasDerivAt_blend (s : ℝ) :
    ∃ d, HasDerivAt blend d s ∧ (0 ≤ s → 0 ≤ d) ∧ (s ≤ 0 → d ≤ 0) ∧ (3 / 2 ≤ |s| → d = 0) := by
  set u := (s ^ 2 - 25 / 16) / (11 / 16)
  set e := deriv smoothTransition u
  have h1 : HasDerivAt smoothTransition e u :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have he : 0 ≤ e := smoothTransition.monotone.deriv_nonneg
  refine ⟨e * (2 * s / (11 / 16)), ?_, fun h => by positivity, fun h => ?_, fun h => ?_⟩
  · have h2 : HasDerivAt (fun s : ℝ => (s ^ 2 - 25 / 16) / (11 / 16)) (2 * s / (11 / 16)) s := by
      simpa using ((hasDerivAt_pow 2 s).sub_const (25 / 16)).div_const (11 / 16)
    exact h1.comp s h2
  · exact mul_nonpos_of_nonneg_of_nonpos he
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  · have hu : 1 ≤ u := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [sq_abs s, abs_nonneg s]
    have : e = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => by
      rw [smoothTransition.one_of_one_le hu]
      exact smoothTransition.le_one v)
    rw [this, zero_mul]

/-- The blending function is smooth. -/
theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

/-- The blending function is zero on the middle interval. -/
theorem blend_eq_zero {s : ℝ} (hs : |s| ≤ 5 / 4) : blend s = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs s, abs_nonneg s]) (by norm_num))

/-- The blending function is one near the ends. -/
theorem blend_eq_one {s : ℝ} (hs : 3 / 2 ≤ |s|) : blend s = 1 :=
  smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs s, abs_nonneg s])

/-- A horizontal coordinate running from `-1` to `1` and a height increasing outwards near the
ends make a profile once the height is blended into the parameter. -/
theorem exists_isArcProfile_blend {X T : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hT : ContDiff ℝ ∞ T)
    (hl : ∀ s ≤ -1, X s = -1) (hr : ∀ s, 1 ≤ s → X s = 1)
    (hpos : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv X s)
    (hup : ∀ s ∈ Icc (1 : ℝ) (3 / 2), 0 < deriv T s)
    (hdown : ∀ s ∈ Icc (-(3 / 2) : ℝ) (-1), deriv T s < 0)
    (hgap : ∀ s, 1 ≤ |s| → |s| ≤ 3 / 2 → T s ≤ |s| - 2) (hbelow : ∀ s, |s| ≤ 3 / 2 → T s < 0) :
    ∃ c, IsArcProfile c ∧ (∀ s, c s 0 = X s) ∧ ∀ s, |s| ≤ 5 / 4 → c s 2 = T s := by
  set Z : ℝ → ℝ := fun s => (1 - blend s) * T s + blend s * (|s| - 2)
  have hZ : ContDiff ℝ ∞ Z := by
    refine ((contDiff_const.sub contDiff_blend).mul hT).add (contDiff_iff_contDiffAt.2 fun s => ?_)
    rcases eq_or_ne s 0 with rfl | hs
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with v hv
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
      rw [blend_eq_zero (by linarith), zero_mul]
    · exact contDiff_blend.contDiffAt.mul ((contDiffAt_abs hs).sub contDiffAt_const)
  have hdT : ∀ s, HasDerivAt T (deriv T s) s := fun s =>
    (hT.differentiable (by simp) s).hasDerivAt
  have hderiv : ∀ s, s ≠ 0 → ∃ d, deriv Z s = (1 - blend s) * deriv T s + blend s * SignType.sign s
      + d * (|s| - 2 - T s) ∧ (0 ≤ s → 0 ≤ d) ∧ (s ≤ 0 → d ≤ 0) ∧ (3 / 2 ≤ |s| → d = 0) := by
    intro s hs
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_blend s
    refine ⟨d, ?_, h⟩
    refine HasDerivAt.deriv ((((hd.const_sub 1).mul (hdT s)).add
      (hd.mul ((hasDerivAt_abs hs).sub_const 2))).congr_deriv ?_)
    ring
  have hend : ∀ s, s ≠ 0 → 1 ≤ |s| → |s| ≤ 3 / 2 → 0 < SignType.sign s * deriv T s →
      0 < SignType.sign s * deriv Z s := by
    intro s hs h1 h2 hT'
    obtain ⟨d, e, hd1, hd2, -⟩ := hderiv s hs
    have hg := hgap s h1 h2
    have hb0 : 0 ≤ blend s := smoothTransition.nonneg _
    have hb1 : blend s ≤ 1 := smoothTransition.le_one _
    rw [e]
    rcases hs.lt_or_gt with h | h
    · simp only [sign_neg h, SignType.coe_neg, SignType.coe_one] at hT' ⊢
      rcases hb1.lt_or_eq with hb | hb
      · nlinarith [hd2 h.le]
      · rw [hb]; nlinarith [hd2 h.le]
    · simp only [sign_pos h, SignType.coe_one] at hT' ⊢
      rcases hb1.lt_or_eq with hb | hb
      · nlinarith [hd1 h.le]
      · rw [hb]; nlinarith [hd1 h.le]
  refine ⟨fun s => !₂[X s, 0, Z s], ⟨(contDiff_piLp 2).2 fun l => ?_, fun s => rfl,
    fun s hs => hl s hs, fun s hs => hr s hs, hpos, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_⟩, fun s => rfl, fun s hs => ?_⟩
  · fin_cases l
    exacts [hX, contDiff_const, hZ]
  · show deriv Z s < 0
    have hs0 : s < 0 := by linarith
    rcases le_or_gt (-(3 / 2)) s with h | h
    · have := hend s hs0.ne (by rw [abs_of_neg hs0]; linarith) (by rw [abs_of_neg hs0]; linarith)
        (by rw [sign_neg hs0, SignType.coe_neg, SignType.coe_one]; linarith [hdown s ⟨h, hs⟩])
      rw [sign_neg hs0, SignType.coe_neg, SignType.coe_one] at this
      linarith
    · obtain ⟨d, e, -, -, hd⟩ := hderiv s hs0.ne
      rw [e, blend_eq_one (by rw [abs_of_neg hs0]; linarith),
        hd (by rw [abs_of_neg hs0]; linarith), sign_neg hs0, SignType.coe_neg, SignType.coe_one]
      linarith
  · show 0 < deriv Z s
    have hs0 : 0 < s := by linarith
    rcases le_or_gt s (3 / 2) with h | h
    · have := hend s hs0.ne' (by rw [abs_of_pos hs0]; linarith) (by rw [abs_of_pos hs0]; linarith)
        (by rw [sign_pos hs0, SignType.coe_one, one_mul]; exact hup s ⟨hs, h⟩)
      rwa [sign_pos hs0, SignType.coe_one, one_mul] at this
    · obtain ⟨d, e, -, -, hd⟩ := hderiv s hs0.ne'
      rw [e, blend_eq_one (by rw [abs_of_pos hs0]; linarith),
        hd (by rw [abs_of_pos hs0]; linarith), sign_pos hs0, SignType.coe_one]
      linarith
  · show Z s = _
    simp [Z, blend_eq_one hs]
  · show Z s < 0
    have hb0 : 0 ≤ blend s := smoothTransition.nonneg _
    have hb1 : blend s ≤ 1 := smoothTransition.le_one _
    have hT0 := hbelow s hs
    rcases hb1.lt_or_eq with h | h
    · nlinarith
    · show (1 - blend s) * T s + blend s * (|s| - 2) < 0
      rw [h]
      linarith
  · show Z s = T s
    simp [Z, blend_eq_zero hs]

/-- The stretch of the cap is even. -/
theorem capStretch_neg (z : ℝ) : capStretch (-z) = capStretch z := by
  simp [capStretch]

/-- The horizontal coordinate of the right half of the cap, by the angle from its lowest
point. -/
def capAbscissa (θ : ℝ) : ℝ :=
  sin θ + smoothTransition (9 / 5 - 16 / 5 * cos θ ^ 2) * (1 - sin θ)

/-- On the right half the horizontal coordinate is the stretched sine. -/
theorem capAbscissa_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    capAbscissa θ = capStretch (cos θ) * sin θ := by
  unfold capAbscissa capStretch
  set β := smoothTransition (9 / 5 - 16 / 5 * cos θ ^ 2)
  by_cases hc : 9 / 16 ≤ cos θ ^ 2
  · have : β = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp [this]
  · have hs : 0 < sin θ := by
      rcases (sin_nonneg_of_nonneg_of_le_pi h0 h1).lt_or_eq with h | h
      · exact h
      · nlinarith [sin_sq_add_cos_sq θ]
    have hr : Real.sqrt (max (1 - cos θ ^ 2) (7 / 16)) = sin θ := by
      rw [max_eq_left (by linarith), ← sin_sq, Real.sqrt_sq hs.le]
    rw [hr]
    field_simp
    ring

/-- The capped profile of normal charts is the image of a profile. -/
theorem exists_isArcProfile_image_eq :
    ∃ c, IsArcProfile c ∧ c '' Icc (-2) 2 = arcProfile := by
  have hπ := Real.pi_pos
  set β : ℝ → ℝ := fun θ => smoothTransition (9 / 5 - 16 / 5 * cos θ ^ 2)
  have hβ : ContDiff ℝ ∞ β := smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.pow 2)))
  have hβ0 : ∀ θ, |θ| < π / 6 → β θ = 0 := fun θ hθ => by
    refine smoothTransition.zero_of_nonpos ?_
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) hθ.le
    rw [cos_abs, cos_pi_div_six] at h
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hβ1 : ∀ θ, π / 3 ≤ θ → θ ≤ 2 * π / 3 → β θ = 1 := fun θ h1 h2 => by
    refine smoothTransition.one_of_one_le ?_
    have a := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / 3 by linarith) (by linarith) h1
    have b := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ θ) (by linarith) h2
    rw [cos_pi_div_three] at a
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at b
    nlinarith
  -- the horizontal coordinate
  set R : ℝ → ℝ := fun s => if 1 ≤ s then 1 else capAbscissa (π / 3 * s)
  set X : ℝ → ℝ := fun s => if 0 ≤ s then R s else -R (-s)
  have hF : ContDiff ℝ ∞ fun s => capAbscissa (π / 3 * s) :=
    ((Real.contDiff_sin.add (hβ.mul (contDiff_const.sub Real.contDiff_sin))).comp
      (contDiff_const.mul contDiff_id) :)
  have hR1 : ∀ s, 1 ≤ s → s ≤ 2 → capAbscissa (π / 3 * s) = 1 := fun s h1 h2 => by
    have := hβ1 (π / 3 * s) (by nlinarith) (by nlinarith)
    simp only [β] at this
    simp [capAbscissa, this]
  have hR : ContDiff ℝ ∞ R := contDiff_iff_contDiffAt.2 fun s => by
    rcases lt_or_ge s (3 / 2) with h | h
    · refine hF.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show s < 2 by linarith)] with v (hv : v < 2)
      simp only [R]
      split_ifs with h1
      exacts [(hR1 v h1 hv.le).symm, rfl]
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with v (hv : 1 < v)
      simp [R, hv.le]
  have hmid : ∀ s, |s| < 1 / 2 → R s = sin (π / 3 * s) := fun s hs => by
    have := hβ0 (π / 3 * s) (by rw [abs_mul, abs_of_pos (by positivity : 0 < π / 3)]; nlinarith)
    simp only [β] at this
    simp [R, capAbscissa, this, show ¬ 1 ≤ s from fun h => by linarith [le_abs_self s]]
  have hX : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun s => by
    rcases lt_trichotomy s 0 with h | h | h
    · refine ((hR.comp contDiff_neg).neg.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with v (hv : v < 0)
      simp [X, hv.not_ge]
    · refine ((Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)).contDiffAt).congr_of_eventuallyEq
        (f := fun s => sin (π / 3 * s)) ?_
      filter_upwards [Metric.ball_mem_nhds s (half_pos one_pos)] with v hv
      rw [h, Metric.mem_ball, Real.dist_eq, sub_zero] at hv
      simp only [X]
      split_ifs
      · exact hmid v hv
      · rw [hmid (-v) (by rwa [abs_neg]), mul_neg, sin_neg, neg_neg]
    · refine hR.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with v (hv : 0 < v)
      simp [X, hv.le]
  have hXodd : ∀ s, X (-s) = -X s := fun s => by
    rcases lt_trichotomy s 0 with h | h | h
    · simp [X, h.le, h.not_ge]
    · subst h
      simp [X, hmid 0 (by norm_num)]
    · simp [X, h.le, h.not_ge]
  have hl : ∀ s ≤ -1, X s = -1 := fun s hs => by
    simp [X, R, show ¬ 0 ≤ s by linarith, show 1 ≤ -s by linarith]
  have hr : ∀ s, 1 ≤ s → X s = 1 := fun s hs => by
    simp [X, R, show 0 ≤ s by linarith, hs]
  -- the horizontal coordinate increases
  have hderivR : ∀ s ∈ Ico (0 : ℝ) 1, 0 < deriv R s := fun s hs => by
    have hev : R =ᶠ[𝓝 s] fun v => capAbscissa (π / 3 * v) := by
      filter_upwards [Iio_mem_nhds hs.2] with v (hv : v < 1)
      simp [R, hv.not_ge]
    rw [hev.deriv_eq]
    set θ := π / 3 * s
    have hθ0 : 0 ≤ θ := mul_nonneg (by linarith) hs.1
    have hθ1 : θ < π / 3 := mul_lt_of_lt_one_right (by linarith) hs.2
    have hcos : 1 / 2 < cos θ := by
      rw [← cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 (by linarith) hθ1
    set u := 9 / 5 - 16 / 5 * cos θ ^ 2
    have he : 0 ≤ deriv smoothTransition u := smoothTransition.monotone.deriv_nonneg
    have hb : smoothTransition u < 1 := smoothTransition.lt_one_of_lt_one
      (show 9 / 5 - 16 / 5 * cos θ ^ 2 < 1 by nlinarith)
    have hd : HasDerivAt (fun v => capAbscissa (π / 3 * v))
        (π / 3 * (cos θ * (1 - smoothTransition u) +
          deriv smoothTransition u * (32 / 5 * cos θ * sin θ) * (1 - sin θ))) s := by
      have hlin : HasDerivAt (fun v : ℝ => π / 3 * v) (π / 3) s := by
        simpa using (hasDerivAt_id s).const_mul (π / 3)
      have hu : HasDerivAt (fun θ => 9 / 5 - 16 / 5 * cos θ ^ 2)
          (32 / 5 * cos θ * sin θ) θ :=
        (((Real.hasDerivAt_cos θ).pow 2).const_mul (16 / 5 : ℝ) |>.const_sub (9 / 5)).congr_deriv
          (by push_cast; ring)
      have hst : HasDerivAt smoothTransition (deriv smoothTransition u) u :=
        ((smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
      refine (((Real.hasDerivAt_sin θ).add ((hst.comp θ hu).mul
        ((Real.hasDerivAt_sin θ).const_sub 1))).comp s hlin).congr_deriv ?_
      simp only [Function.comp_apply]
      ring
    rw [hd.deriv]
    have h1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
    have h2 : 0 ≤ 1 - sin θ := sub_nonneg.2 (sin_le_one θ)
    refine mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) ?_)
    positivity
  have hpos : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv X s := fun s hs => by
    have hXd : HasDerivAt X (deriv X s) s := (hX.differentiable (by simp) s).hasDerivAt
    rcases lt_trichotomy s 0 with h | h | h
    · have hev : X =ᶠ[𝓝 s] fun v => -R (-v) := by
        filter_upwards [Iio_mem_nhds h] with v (hv : v < 0)
        simp [X, hv.not_ge]
      rw [hev.deriv_eq, deriv.fun_neg, deriv_comp_neg, neg_neg]
      exact hderivR (-s) ⟨by linarith, by linarith [hs.1]⟩
    · have hev : X =ᶠ[𝓝 s] R := by
        filter_upwards [Metric.ball_mem_nhds s (half_pos one_pos)] with v hv
        rw [h, Metric.mem_ball, Real.dist_eq, sub_zero] at hv
        simp only [X]
        split_ifs
        · rfl
        · rw [hmid v hv, hmid (-v) (by rwa [abs_neg]), mul_neg, sin_neg, neg_neg]
      rw [hev.deriv_eq]
      exact hderivR s ⟨h.ge, hs.2⟩
    · have hev : X =ᶠ[𝓝 s] R := by
        filter_upwards [Ioi_mem_nhds h] with v (hv : 0 < v)
        simp [X, hv.le]
      rw [hev.deriv_eq]
      exact hderivR s ⟨h.le, hs.2⟩
  -- the height
  set T : ℝ → ℝ := fun s => -4 - cos (π / 3 * s)
  have hTd : ∀ s, deriv T s = π / 3 * sin (π / 3 * s) := fun s => by
    refine HasDerivAt.deriv ?_
    exact (((Real.hasDerivAt_cos _).comp s
      ((hasDerivAt_id s).const_mul (π / 3))).const_sub (-4)).congr_deriv (by simp; ring)
  have hTle : ∀ s, T s ≤ -3 := fun s => by
    linarith [Real.neg_one_le_cos (π / 3 * s), show T s = -4 - cos (π / 3 * s) from rfl]
  obtain ⟨c, hc, hcx, hcz⟩ := exists_isArcProfile_blend hX
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) : ContDiff ℝ ∞ T)
    hl hr hpos
    (fun s hs => by
      rw [hTd]
      exact mul_pos (by linarith) (sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1])
        (by nlinarith [hs.2])))
    (fun s hs => by
      rw [hTd]
      refine mul_neg_of_pos_of_neg (by linarith) (sin_neg_of_neg_of_neg_pi_lt
        (by nlinarith [hs.2]) (by nlinarith [hs.1])))
    (fun s h1 _ => by linarith [hTle s]) fun s _ => by linarith [hTle s]
  refine ⟨c, hc, ?_⟩
  have hZ1 : ∀ s, |s| = 1 → c s 2 = -(9 / 2) := fun s hs => by
    rw [hcz s (by linarith), ← cos_abs, abs_mul, hs, abs_of_pos (by positivity : 0 < π / 3),
      mul_one, cos_pi_div_three]
    norm_num
  have hzc : Continuous fun s => c s 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hc.contDiff.continuous
  -- cap equation of the parametrised points
  have hcap : ∀ s ∈ Icc (-1 : ℝ) 1, X s = capStretch (cos (π / 3 * s)) * sin (π / 3 * s) := by
    have hnn : ∀ s ∈ Icc (0 : ℝ) 1, X s = capStretch (cos (π / 3 * s)) * sin (π / 3 * s) := by
      intro s hs
      rw [← capAbscissa_eq (θ := π / 3 * s) (by nlinarith [hs.1]) (by nlinarith [hs.2])]
      simp only [X, R, if_pos hs.1]
      split_ifs with h
      · exact (hR1 s h (by linarith [hs.2])).symm
      · rfl
    intro s hs
    rcases le_or_gt 0 s with h | h
    · exact hnn s ⟨h, hs.2⟩
    · rw [← neg_neg s, hXodd, hnn (-s) ⟨by linarith, by linarith [hs.1]⟩]
      simp
  have hcapmem : ∀ s ∈ Icc (-1 : ℝ) 1, c s ∈ arcProfile := fun s hs => by
    have hz : c s 2 + 4 = -cos (π / 3 * s) := by
      rw [hcz s ((abs_le.2 hs).trans (by norm_num))]
      ring
    refine ⟨hc.planar s, .inr ⟨?_, ?_⟩⟩
    · have := Real.cos_nonneg_of_mem_Icc (x := π / 3 * s)
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      linarith
    · rw [hz, capStretch_neg, hcx, hcap s hs, mul_div_cancel_left₀ _ (capStretch_pos _).ne', neg_sq,
        sin_sq_add_cos_sq]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    by_cases h1 : |s| ≤ 1
    · exact hcapmem s (abs_le.1 h1)
    push Not at h1
    have hx : |c s 0| = 1 := by
      rcases lt_abs.1 h1 with h | h
      · rw [hc.right s h.le, abs_one]
      · rw [hc.left s (by linarith), abs_neg, abs_one]
    have hz0 : c s 2 ≤ 0 := by
      rcases le_or_gt |s| (3 / 2) with h | h
      · exact (hc.below s h).le
      · rw [hc.ends s h.le]
        linarith [abs_le.2 hs]
    have hz1 : -(9 / 2) ≤ c s 2 := by
      rcases lt_abs.1 h1 with h | h
      · rw [← hZ1 1 abs_one]
        exact hc.strictMonoOn_height.2.monotoneOn (mem_Ici.2 le_rfl) h.le h.le
      · rw [← hZ1 (-1) (by norm_num)]
        exact hc.strictMonoOn_height.1.antitoneOn (show s ≤ -1 by linarith) (mem_Iic.2 le_rfl)
          (by linarith)
    refine ⟨hc.planar s, ?_⟩
    rcases le_or_gt (-4) (c s 2) with h | h
    · exact .inl ⟨hx, h, hz0⟩
    · refine .inr ⟨h.le, ?_⟩
      have hsq : (c s 2 + 4) ^ 2 ≤ 1 / 4 := by nlinarith
      have hs1 : capStretch (c s 2 + 4) = 1 / Real.sqrt (1 - (c s 2 + 4) ^ 2) := by
        rw [capStretch, smoothTransition.one_of_one_le (by linarith),
          max_eq_left (by linarith), sub_self, add_zero]
      rw [hs1, div_div_eq_mul_div, div_one, mul_pow, Real.sq_sqrt (by linarith),
        show c s 0 ^ 2 = 1 by rw [← sq_abs, hx, one_pow]]
      ring
  · rintro q ⟨hy, hq⟩
    have hvert : |q 0| = 1 → -(9 / 2) ≤ q 2 → q 2 ≤ 0 → q ∈ c '' Icc (-2) 2 := by
      intro hx h1 h2
      rcases eq_or_eq_neg_of_abs_eq hx with hx | hx
      · obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hzc.continuousOn
          (show q 2 ∈ Icc (c 1 2) (c 2 2) by
            rw [hZ1 1 abs_one, hc.ends 2 (by norm_num)]; norm_num; exact ⟨by linarith, h2⟩)
        refine ⟨s, ⟨by linarith [hs.1], hs.2⟩, PiLp.ext fun l => ?_⟩
        fin_cases l
        exacts [(hc.right s hs.1).trans hx.symm, (hc.planar s).trans hy.symm, hsz]
      · obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1)
          hzc.continuousOn (show q 2 ∈ Icc (c (-1) 2) (c (-2) 2) by
            rw [hZ1 (-1) (by norm_num), hc.ends (-2) (by norm_num)]; norm_num
            exact ⟨by linarith, h2⟩)
        refine ⟨s, ⟨hs.1, by linarith [hs.2]⟩, PiLp.ext fun l => ?_⟩
        fin_cases l
        exacts [(hc.left s hs.2).trans hx.symm, (hc.planar s).trans hy.symm, hsz]
    rcases hq with ⟨hx, h1, h2⟩ | ⟨h1, h2⟩
    · exact hvert hx (by linarith) h2
    set u := q 2 + 4
    set w := q 0 / capStretch u
    have hu : u ≤ 0 := by simp only [u]; linarith
    have hu1 : -1 ≤ u := by nlinarith [sq_nonneg w]
    have hq0 : q 0 = capStretch u * w := (mul_div_cancel₀ _ (capStretch_pos u).ne').symm
    by_cases hhalf : -(1 / 2) ≤ u
    · refine hvert ?_ (by simp only [u] at hhalf; linarith) (by linarith)
      have hw : |w| = Real.sqrt (1 - u ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
      rw [hq0, abs_mul, abs_of_pos (capStretch_pos u), hw, capStretch,
        smoothTransition.one_of_one_le (by nlinarith), max_eq_left (by nlinarith), sub_self,
        add_zero, div_mul_cancel₀ _ (Real.sqrt_pos.2 (by nlinarith)).ne']
    push Not at hhalf
    set θ := arccos (-u)
    have hθ0 : 0 ≤ θ := arccos_nonneg _
    have hθ1 : θ ≤ π / 3 := by
      have : arccos (1 / 2 : ℝ) = π / 3 := by
        rw [← cos_pi_div_three, arccos_cos (by linarith) (by linarith)]
      rw [← this]
      exact arccos_le_arccos (by linarith)
    have hsin : sin θ = |w| := by
      rw [sin_arccos, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith [neg_sq u]
    obtain ⟨s, hs, hsθ, hsw⟩ : ∃ s ∈ Icc (-1 : ℝ) 1,
        cos (π / 3 * s) = -u ∧ sin (π / 3 * s) = w := by
      have hcos : cos θ = -u := cos_arccos (by linarith) (by linarith)
      have hb : 3 / π * θ ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hπ]; linarith
      have hb0 : 0 ≤ 3 / π * θ := by positivity
      have he : π / 3 * (3 / π * θ) = θ := by field_simp
      rcases abs_choice w with e | e
      · exact ⟨3 / π * θ, ⟨by linarith, hb⟩, by rw [he, hcos], by rw [he, hsin, e]⟩
      · exact ⟨-(3 / π * θ), ⟨by linarith, by linarith⟩, by rw [mul_neg, cos_neg, he, hcos],
          by rw [mul_neg, sin_neg, he, hsin, e, neg_neg]⟩
    refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, PiLp.ext fun l => ?_⟩
    fin_cases l
    · show c s 0 = q 0
      rw [hcx, hcap s hs, hsθ, hsw, capStretch_neg, hq0]
    · exact (hc.planar s).trans hy.symm
    · show c s 2 = q 2
      rw [hcz s ((abs_le.2 hs).trans (by norm_num))]
      simp only [hsθ, u]
      ring

end FloerAnalysis.MOV

end
