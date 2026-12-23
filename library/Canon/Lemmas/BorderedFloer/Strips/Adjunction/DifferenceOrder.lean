/-
The order of the difference of two holomorphic maps into a surface.
-/
import Canon.Lemmas.BorderedFloer.DomainCount
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.FloerAnalysis.IND.Sections
import Canon.Lemmas.RiemannSurface.Similarity.Coincidence
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves

/-!
# Coincidences are positive

Two maps of a planar domain to a surface that solve the equation of one path of structures along
one parameter and agree at a point either agree near it, or their difference in a chart has a
positive order there.  The order is at least two when both derivatives vanish, and it is one for
the composites of one map with two different rotations when the derivative does not vanish.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_hasOrder_difference`: positivity.
* `BorderedFloer.Strips.Adjunction.hasOrder_rotated`: immersed points.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter CauchyTransform FloerAnalysis.IND

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- A positively oriented structure puts the frame in the half-plane of the argument. -/
theorem eventually_re_conj_mul_frame {X : Type*} [TopologicalSpace X] {T : X → ℂ →L[ℝ] ℂ} {x : X}
    (hT : ContinuousAt T x) (hpos : ∀ a ≠ 0, 0 < (conj a * T x a).im) :
    ∀ᶠ y in 𝓝 x, ∀ a ≠ 0, 0 < (conj a * frame (T y) a).re := by
  have hc : Continuous fun S : ℂ →L[ℝ] ℂ => frame S := by
    unfold frame
    fun_prop
  filter_upwards [(hc.continuousAt.comp hT).eventually
    (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by norm_num))] with y hy a ha
  have hy' : ‖frame (T y) - frame (T x)‖ < 1 / 4 := by
    simpa [dist_eq_norm] using hy
  have h0 : ‖a‖ ^ 2 / 2 ≤ (conj a * frame (T x) a).re := by
    have h := hpos a ha
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    rw [frame_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    linarith
  have h1 : |(conj a * (frame (T y) - frame (T x)) a).re| ≤ 1 / 4 * ‖a‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, pow_two]
    calc ‖a‖ * ‖(frame (T y) - frame (T x)) a‖ ≤ ‖a‖ * (‖frame (T y) - frame (T x)‖ * ‖a‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖a‖ * (1 / 4 * ‖a‖) := by gcongr
      _ = 1 / 4 * (‖a‖ * ‖a‖) := by ring
  rw [sub_apply, mul_sub, Complex.sub_re] at h1
  nlinarith [(abs_le.1 h1).1, norm_pos_iff.2 ha]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
  {U U₁ U₂ : ℂ → S} {W : ℂ → ℂ} {s : Set ℂ} {z₀ : ℂ}

/-- A constant solves every equation. -/
theorem isSurfaceCurveOn_const (h : IsSurfaceCurveOn J U W s) (b : S) :
    IsSurfaceCurveOn J (fun _ => b) W s where
  path := h.path
  positive := h.positive
  isOpen := h.isOpen
  smooth := contMDiffOn_const
  holomorphic := h.holomorphic
  strip := h.strip
  equation z _ := by
    rw [mfderiv_const]
    exact (map_zero _).symm

/-- Where the derivative does not vanish it preserves the orientation. -/
theorem det_fderiv_pos (h : IsSurfaceCurveOn J U W s) (hz : z₀ ∈ s)
    (hne : fderiv ℝ (chartAt ℂ (U z₀) ∘ U) z₀ 1 ≠ 0) :
    0 < (fderiv ℝ (chartAt ℂ (U z₀) ∘ U) z₀).det := by
  have hc := isCurveAt_chart h hz
  have he := hc.equation.self_of_nhds
  have hp := hc.positive _ hne
  rw [← he] at hp
  rw [DomainCount.det_eq_im]
  exact hp

/-- Where the derivative along the real axis vanishes the whole derivative does. -/
theorem hasFDerivAt_chart_zero (h : IsSurfaceCurveOn J U W s) (hz : z₀ ∈ s)
    (h0 : fderiv ℝ (chartAt ℂ (U z₀) ∘ U) z₀ 1 = 0) :
    HasFDerivAt (chartAt ℂ (U z₀) ∘ U) (0 : ℂ →L[ℝ] ℂ) z₀ := by
  have hc := isCurveAt_chart h hz
  have he := hc.equation.self_of_nhds
  rw [h0, map_zero] at he
  refine (hc.smooth.differentiableAt (by norm_num)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun a => ?_)
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  rw [ha, map_add, map_smul, map_smul, h0, he]
  simp

variable [RiemannSurface S]

/-- **Positivity of coincidences.** -/
theorem exists_hasOrder_difference (h₁ : IsSurfaceCurveOn J U₁ W s)
    (h₂ : IsSurfaceCurveOn J U₂ W s) (hz : z₀ ∈ s) (h0 : U₁ z₀ = U₂ z₀)
    (hne : ¬ U₁ =ᶠ[𝓝 z₀] U₂) :
    ∃ m : ℕ, 0 < m ∧ (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, U₁ z₀ ∈ φ.source →
        HasOrder (fun z => φ (U₂ z) - φ (U₁ z)) z₀ m) ∧
      (fderiv ℝ (chartAt ℂ (U₁ z₀) ∘ U₁) z₀ 1 = 0 → fderiv ℝ (chartAt ℂ (U₂ z₀) ∘ U₂) z₀ 1 = 0 →
        2 ≤ m) := by
  set χ := chartAt ℂ (U₁ z₀) with hχ
  have hχm : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  set f := χ ∘ U₁
  set g := χ ∘ U₂
  have hf := isCurveAt_chart h₁ hz
  have hg := isCurveAt_chart h₂ hz
  rw [← h0] at hg
  have hc₁ : ∀ {z}, z ∈ s → ContinuousAt U₁ z := fun hz =>
    h₁.smooth.continuousOn.continuousAt (h₁.isOpen.mem_nhds hz)
  have hc₂ : ∀ {z}, z ∈ s → ContinuousAt U₂ z := fun hz =>
    h₂.smooth.continuousOn.continuousAt (h₂.isOpen.mem_nhds hz)
  have hsrcOf : ∀ φ : OpenPartialHomeomorph S ℂ, U₁ z₀ ∈ φ.source →
      ∀ᶠ z in 𝓝 z₀, z ∈ s ∧ U₁ z ∈ χ.source ∩ φ.source ∧ U₂ z ∈ χ.source ∩ φ.source :=
    fun φ hφ₀ => (eventually_mem_set.2 (h₁.isOpen.mem_nhds hz)).and <|
      ((hc₁ hz).eventually_mem ((χ.open_source.inter φ.open_source).mem_nhds
        ⟨mem_chart_source ℂ _, hφ₀⟩)).and <|
      (hc₂ hz).eventually_mem ((χ.open_source.inter φ.open_source).mem_nhds
        (h0 ▸ ⟨mem_chart_source ℂ _, hφ₀⟩))
  have hsrc := hsrcOf χ (mem_chart_source ℂ _)
  rcases eventually_eq_zero_or_exists_pow_difference hf hg (congrArg χ h0.symm) with
    hz' | ⟨m, q, hm, hq, hqc, hqm⟩
  · refine absurd ?_ hne
    filter_upwards [hz', hsrc] with z hz hzs
    exact (χ.injOn hzs.2.2.1 hzs.2.1.1 hz).symm
  set Jf : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    HeegaardFloer.PathCoefficients.coefficients J (U₁ z₀) ((W z).re, f z)
  have hre := eventually_re_conj_mul_frame (T := Jf) hf.contDiffAt_field.continuousAt hf.positive
  have hfc : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z => g z - f z) z := by
    filter_upwards [hsrc] with z ⟨hzs, hz1, hz2⟩
    exact ((χ.continuousAt hz2.1).comp (hc₂ hzs)).sub ((χ.continuousAt hz1.1).comp (hc₁ hzs))
  -- the order in the chart at the point
  have hord : HasOrder (fun z => g z - f z) z₀ m := by
    have h1 := (hasOrder_sub_pow z₀ m).mul (hasOrder_zero_of_ne hqc hq)
    rw [add_zero] at h1
    refine (h1.congr (F := fun z => frame (Jf z) (g z - f z))
      (hqm.filter_mono nhdsWithin_le_nhds)).of_re_div_pos (hfc.filter_mono nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hqm,
      eventually_nhdsWithin_of_eventually_nhds (hqc.self_of_nhds.eventually_ne hq),
      eventually_nhdsWithin_of_eventually_nhds hre, self_mem_nhdsWithin] with z hzm hzq hzr hzne
    have hF : frame (Jf z) (g z - f z) ≠ 0 := by
      rw [show frame (Jf z) (g z - f z) = (z - z₀) ^ m * q z from hzm]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hzne)) hzq
    have hG : g z - f z ≠ 0 := fun e => hF (by rw [e, map_zero])
    have := hzr _ hG
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hF)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at this
    linarith
  refine ⟨m, hm, ?_, fun e₁ e₂ => ?_⟩
  · intro φ hφ hφ₀
    have hsrc := hsrcOf φ hφ₀
    set σ : ℂ → ℂ := fun z => chartSlope χ φ (U₁ z) (U₂ z)
    have hσc : ∀ᶠ z in 𝓝 z₀, ContinuousAt σ z := by
      filter_upwards [hsrc] with z ⟨hzs, hz1, hz2⟩
      exact (((continuousOn_chartSlope hχm hφ).continuousAt
        (((χ.open_source.inter φ.open_source).prod (χ.open_source.inter φ.open_source)).mem_nhds
          ⟨hz1, hz2⟩)).comp (f := fun z => (U₁ z, U₂ z)) ((hc₁ hzs).prodMk (hc₂ hzs)) :)
    have hσ0 : σ z₀ ≠ 0 := by
      obtain ⟨-, hz1, hz2⟩ := hsrc.self_of_nhds
      exact chartSlope_ne_zero hχm hφ hz1.1 hz1.2 hz2.1 hz2.2
    have h1 := (hasOrder_zero_of_ne hσc hσ0).mul hord
    rw [zero_add] at h1
    refine h1.congr ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsrc] with z ⟨_, hz1, hz2⟩
    exact sub_eq_chartSlope_mul hz1.1 hz2.1
  · by_contra hlt
    obtain rfl : m = 1 := by omega
    have hd₁ : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) z₀ := hasFDerivAt_chart_zero h₁ hz e₁
    have hd₂ : HasFDerivAt g (0 : ℂ →L[ℝ] ℂ) z₀ := by
      have := hasFDerivAt_chart_zero h₂ hz e₂
      rwa [← h0] at this
    have hd := (hd₂.sub hd₁).isLittleO
    simp only [sub_self, zero_apply, sub_zero, Pi.sub_apply] at hd
    have hfg : g z₀ - f z₀ = 0 := sub_eq_zero.2 (congrArg χ h0.symm)
    rw [hfg] at hd
    simp only [sub_zero] at hd
    have hfr : Continuous fun T : ℂ →L[ℝ] ℂ => frame T := by
      unfold frame
      fun_prop
    set C := ‖frame (Jf z₀)‖ + 1
    have hb : ∀ᶠ z in 𝓝 z₀, ‖frame (Jf z)‖ ≤ C :=
      ((hfr.continuousAt.comp hf.contDiffAt_field.continuousAt).norm.eventually_lt
        continuousAt_const (lt_add_one _)).mono fun z hz => hz.le
    have hC : 0 < C := by positivity
    have hq' : 0 < ‖q z₀‖ := norm_pos_iff.2 hq
    have hev := eventually_nhdsWithin_of_eventually_nhds (s := {z₀}ᶜ) (hb.and
      ((hd.bound (show 0 < ‖q z₀‖ / (4 * C) by positivity)).and
        ((hqc.self_of_nhds.norm.eventually (eventually_gt_nhds (half_lt_self hq'))).and hqm)))
    obtain ⟨z, ⟨hzb, hzo, hzq, hzm⟩, hzne⟩ := (hev.and self_mem_nhdsWithin).exists
    have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hzne)
    have hz2 : ‖z - z₀‖ * ‖q z‖ ≤ C * (‖q z₀‖ / (4 * C) * ‖z - z₀‖) := by
      rw [← norm_mul, show (z - z₀) * q z = (z - z₀) ^ 1 * q z by rw [pow_one], ← hzm]
      exact ((frame _).le_opNorm _).trans (mul_le_mul hzb hzo (norm_nonneg _) hC.le)
    rw [show C * (‖q z₀‖ / (4 * C) * ‖z - z₀‖) = ‖z - z₀‖ * (‖q z₀‖ / 4) by field_simp] at hz2
    linarith [le_of_mul_le_mul_left hz2 hpos]

omit [RiemannSurface S] in
/-- **Immersed points.**  Two rotations of one map differ to the first order. -/
theorem hasOrder_rotated (h : IsSurfaceCurveOn J U W s) (hz : (0 : ℂ) ∈ s)
    (hne : fderiv ℝ (chartAt ℂ (U 0) ∘ U) 0 1 ≠ 0) {ω₁ ω₂ : ℂ} (hω : ω₁ ≠ ω₂) :
    HasOrder (fun ζ => chartAt ℂ (U 0) (U (ω₁ * ζ)) - chartAt ℂ (U 0) (U (ω₂ * ζ))) 0 1 := by
  set f := chartAt ℂ (U 0) ∘ U
  have hc := isCurveAt_chart h hz
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (hc.smooth.differentiableAt (by norm_num)).hasFDerivAt
  set D := fderiv ℝ f 0
  have hrot : ∀ c : ℂ, HasFDerivAt (fun ζ : ℂ => f (c * ζ)) (D.comp (c • (1 : ℂ →L[ℝ] ℂ))) 0 :=
    fun c => (show HasFDerivAt f D (c * 0) by rwa [mul_zero]).comp 0
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_smul c)
  refine hasOrder_of_hasFDerivAt ((hrot ω₁).sub (hrot ω₂)) (by simp) ?_ ?_
  · rw [← ContinuousLinearMap.comp_sub, show ω₁ • (1 : ℂ →L[ℝ] ℂ) - ω₂ • (1 : ℂ →L[ℝ] ℂ) =
      (ω₁ - ω₂) • (1 : ℂ →L[ℝ] ℂ) from ContinuousLinearMap.ext fun a => by simp [sub_mul]]
    show 0 < LinearMap.det ((D : ℂ →ₗ[ℝ] ℂ).comp
      (((ω₁ - ω₂) • (1 : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    refine mul_pos (det_fderiv_pos h hz hne) ?_
    show 0 < ((ω₁ - ω₂) • (1 : ℂ →L[ℝ] ℂ)).det
    rw [HeegaardFloer.ModelDisk.clm_det_smul]
    exact mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 hω)) (by simp [ContinuousLinearMap.det])
  · have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z :=
      (hc.smooth.eventually (by simp)).mono fun z hz => hz.continuousAt
    have hsc : ∀ c : ℂ, ∀ᶠ ζ in 𝓝 (0 : ℂ), ContinuousAt (fun ζ => f (c * ζ)) ζ := fun c =>
      ((continuousAt_const.mul continuousAt_id).tendsto.eventually
        (show ∀ᶠ z in 𝓝 (c * 0), ContinuousAt f z by rwa [mul_zero])).mono
          fun ζ hζ => ContinuousAt.comp (f := fun ζ => c * ζ) hζ (by fun_prop)
    exact (((hsc ω₁).and (hsc ω₂)).mono fun ζ hζ => hζ.1.sub hζ.2).filter_mono nhdsWithin_le_nhds

end BorderedFloer.Strips.Adjunction
