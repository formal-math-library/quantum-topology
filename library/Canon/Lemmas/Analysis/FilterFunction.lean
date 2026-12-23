/-
The filter function of the spectral flow of gapped Hamiltonians.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Odd rapidly decaying filters with Fourier transform `-i/ω` away from the origin

For every `γ > 0` there is an odd integrable function `W : ℝ → ℝ`, decaying faster than every
inverse power, with `∫ W t * exp (i ω t) = -i / ω` for all `|ω| ≥ γ`.  It is the weight with which
the generator of the spectral flow of a family of Hamiltonians with gap `γ` averages the Heisenberg
evolution of the derivative of the Hamiltonian.

The construction: an even kernel `g` of total mass `1` whose Fourier transform is supported in
`(-γ, γ)` has the antiderivative `u ↦ ∫ s in 0..u, g s`; subtracting half the sign of `u` gives
the filter.

## Main results

* `exists_even_kernel_fourier_eq_zero`
* `exists_odd_filter_fourier_eq_neg_I_div`
-/

open MeasureTheory Filter Set Real
open scoped FourierTransform Topology

/-- An even, bounded, continuous kernel of total integral `1`, integrable against every power,
whose Fourier integral vanishes for frequencies of modulus at least `γ`. -/
theorem exists_even_kernel_fourier_eq_zero {γ : ℝ} (hγ : 0 < γ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ u, g (-u) = g u) ∧ (∃ C, ∀ u, |g u| ≤ C) ∧
      (∀ k : ℕ, Integrable fun u => |u| ^ k * |g u|) ∧ ∫ u, g u = 1 ∧
      ∀ c : ℝ, γ ≤ |c| → ∫ u, (g u : ℂ) * Complex.exp ((c * u : ℝ) * Complex.I) = 0 := by
  have hπ : 0 < 2 * π := by positivity
  let b : ContDiffBump (0 : ℝ) :=
    ⟨γ / (4 * π), γ / (2 * π), by positivity,
      div_lt_div_of_pos_left hγ hπ (by linarith [Real.pi_pos])⟩
  have hsupp : HasCompactSupport fun x => ((b x : ℝ) : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ : SchwartzMap ℝ ℂ :=
    hsupp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hφ : ∀ x, φ x = (b x : ℂ) := fun x => rfl
  let G : SchwartzMap ℝ ℂ := 𝓕 φ
  have hG : ∀ u, G u = ∫ x : ℝ, Complex.exp ((-2 * π * x * u : ℝ) * Complex.I) * (b x : ℂ) := by
    intro u
    rw [show G u = 𝓕 (φ : ℝ → ℂ) u from rfl, Real.fourier_real_eq_integral_exp_smul]
    simp [smul_eq_mul, hφ]
  have heven : ∀ u, G (-u) = G u := by
    intro u
    rw [hG, hG, ← integral_neg_eq_self]
    simp only [ContDiffBump.neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Complex.exp _ * _ = _
    congr 3
    push_cast
    ring
  have hreal : ∀ u, G u = ((G u).re : ℂ) := by
    intro u
    have h : (starRingEnd ℂ) (G u) = G (-u) := by
      rw [hG, hG, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      push_cast
      ring
    exact (Complex.conj_eq_iff_re.1 (h.trans (heven u))).symm
  have hinv : ∀ x : ℝ,
      ∫ u, ((G u).re : ℂ) * Complex.exp ((2 * π * x * u : ℝ) * Complex.I) = (b x : ℂ) := by
    intro x
    have h := congrArg (fun f : SchwartzMap ℝ ℂ => f x)
      (FourierPair.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) φ)
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
    rw [← hφ x, ← h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show ((G u).re : ℂ) * _ = _
    simp only [← hreal, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (G u)]
    congr 3
    push_cast
    ring
  refine ⟨fun u => (G u).re, Complex.continuous_re.comp G.continuous,
    fun u => congrArg Complex.re (heven u), ⟨_, fun u => (Complex.abs_re_le_norm _).trans
      (SchwartzMap.norm_le_seminorm ℝ G u)⟩, fun k => ?_, ?_, fun c hc => ?_⟩
  · have hk : Integrable fun u => |u| ^ k * ‖G u‖ := by
      simpa [Real.norm_eq_abs] using G.integrable_pow_mul volume k
    refine hk.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  · have h := hinv 0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at h
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  · have h := hinv (c / (2 * π))
    rw [b.zero_of_le_dist (x := c / (2 * π)), Complex.ofReal_zero] at h
    · refine Eq.trans ?_ h
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      show _ * _ = _ * _
      congr 4
      field_simp
    · rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hπ]
      exact div_le_div_of_nonneg_right hc hπ.le

/-- For `γ > 0` there is an odd integrable function, decaying faster than every inverse power
together with all its moments, whose Fourier integral at every `|ω| ≥ γ` is `-i / ω`. -/
theorem exists_odd_filter_fourier_eq_neg_I_div {γ : ℝ} (hγ : 0 < γ) :
    ∃ W : ℝ → ℝ, Integrable W ∧ (∀ t, W (-t) = -W t) ∧
      (∀ k : ℕ, ∃ C, ∀ t, |t| ^ k * |W t| ≤ C) ∧
      (∀ k : ℕ, Integrable fun t => |t| ^ k * |W t|) ∧
      ∀ ω : ℝ, γ ≤ |ω| →
        ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω := by
  obtain ⟨g, hcont, heven, -, hmom, hone, hfourier⟩ := exists_even_kernel_fourier_eq_zero hγ
  have hg : Integrable g := by
    refine (hmom 0).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simp
  have hhalf : ∫ s in Ioi 0, g s = 1 / 2 := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) g
    simp only [heven, neg_zero] at h1
    have h2 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hg.integrableOn hg.integrableOn
    rw [← h1, hone] at h2
    linarith
  set A : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, g s with hA
  have hAderiv : ∀ u, HasDerivAt A (g u) u := fun u => hcont.integral_hasStrictDerivAt 0 u
    |>.hasDerivAt
  have hAcont : Continuous A := continuous_iff_continuousAt.2 fun u => (hAderiv u).continuousAt
  have hAodd : ∀ u, A (-u) = -A u := by
    intro u
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u) g
    simp only [heven, neg_zero] at h
    rw [hA]
    simp only
    rw [intervalIntegral.integral_symm, h]
  have htail : ∀ u : ℝ, 0 ≤ u → A u - 1 / 2 = -∫ s in Ioi u, g s := by
    intro u hu
    have h := intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := u) hg.integrableOn
      hg.integrableOn
    rw [hhalf] at h
    rw [hA]
    simp only
    linarith
  let W : ℝ → ℝ := fun u => A u - Real.sign u / 2
  have hWodd : ∀ t, W (-t) = -W t := fun t => by
    show A (-t) - Real.sign (-t) / 2 = -(A t - Real.sign t / 2)
    rw [hAodd, Real.sign_neg]
    ring
  have hWmeas : AEStronglyMeasurable W volume := by
    have hsign : Measurable Real.sign :=
      Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    exact (hAcont.measurable.sub (hsign.div_const 2)).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ t, |t| ^ k * |W t| ≤ ∫ s, |s| ^ k * |g s| := by
    intro k
    have hpos : ∀ t : ℝ, 0 < t → |t| ^ k * |W t| ≤ ∫ s, |s| ^ k * |g s| := by
      intro t ht
      have hW : W t = -∫ s in Ioi t, g s := by
        show A t - Real.sign t / 2 = _
        rw [Real.sign_of_pos ht, htail t ht.le]
      rw [hW, abs_neg]
      calc |t| ^ k * |∫ s in Ioi t, g s| ≤ |t| ^ k * ∫ s in Ioi t, |g s| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
        _ = ∫ s in Ioi t, |t| ^ k * |g s| := (integral_const_mul _ _).symm
        _ ≤ ∫ s in Ioi t, |s| ^ k * |g s| := by
            refine setIntegral_mono_on (hg.abs.const_mul _).integrableOn (hmom k).integrableOn
              measurableSet_Ioi fun s hs => ?_
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by rw [abs_of_pos ht]; exact (mem_Ioi.1 hs).le.trans (le_abs_self s)) k
        _ ≤ _ := setIntegral_le_integral (hmom k) (Eventually.of_forall fun s => by positivity)
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h := hpos (-t) (neg_pos.2 ht)
      rwa [abs_neg, hWodd, abs_neg] at h
    · have : W 0 = 0 := by simp [W, hA]
      rw [this, abs_zero, mul_zero]
      exact integral_nonneg fun s => by positivity
    · exact hpos t ht
  have hint : ∀ k : ℕ, Integrable fun t => |t| ^ k * |W t| := by
    intro k
    refine (integrable_inv_one_add_sq.const_mul
      ((∫ s, |s| ^ k * |g s|) + ∫ s, |s| ^ (k + 2) * |g s|)).mono'
      (((continuous_abs.pow k).aestronglyMeasurable).mul hWmeas.norm)
      (Eventually.of_forall fun t => ?_)
    have h0 := hbound k t
    have h2 := hbound (k + 2) t
    rw [pow_add, sq_abs] at h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    linear_combination h0 + h2
  have hWint : Integrable W := (hint 0).mono' hWmeas (Eventually.of_forall fun t => by simp)
  refine ⟨W, hWint, hWodd, fun k => ⟨_, hbound k⟩, hint, fun ω hω => ?_⟩
  have hω0 : (ω : ℂ) ≠ 0 := by
    have : ω ≠ 0 := fun h => by rw [h, abs_zero] at hω; linarith
    exact_mod_cast this
  set e : ℝ → ℂ := fun t => Complex.exp ((ω * t : ℝ) * Complex.I) with he
  have hnorm : ∀ t, ‖e t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hederiv : ∀ t, HasDerivAt e (e t * ((ω : ℂ) * Complex.I)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul ω).ofReal_comp.mul_const Complex.I).cexp
    simpa [he] using h
  have hWe : Integrable fun t => (W t : ℂ) * e t := by
    refine hWint.norm.mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hWint.aestronglyMeasurable).mul
      (by fun_prop : Continuous e).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    simp [hnorm t]
  have hge : Integrable fun t => (g t : ℂ) * e t := by
    refine hg.norm.mono' ((Complex.continuous_ofReal.comp hcont).mul
      (by fun_prop : Continuous e)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    simp [hnorm t]
  have hF : Integrable fun t => (g t : ℂ) * e t + (W t : ℂ) * e t * ((ω : ℂ) * Complex.I) :=
    hge.add (hWe.mul_const _)
  have hderiv : ∀ a t : ℝ, HasDerivAt (fun t => ((A t - a : ℝ) : ℂ) * e t)
      ((g t : ℂ) * e t + ((A t - a : ℝ) : ℂ) * e t * ((ω : ℂ) * Complex.I)) t := by
    intro a t
    refine ((((hAderiv t).sub_const a).ofReal_comp).mul (hederiv t)).congr_deriv ?_
    ring
  have hlim : ∀ (a : ℝ) (l : Filter ℝ), Tendsto A l (𝓝 a) →
      Tendsto (fun t => ((A t - a : ℝ) : ℂ) * e t) l (𝓝 0) := by
    intro a l hl
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simpa using (hl.sub_const a).abs
  have hAtop : Tendsto A atTop (𝓝 (1 / 2)) :=
    hhalf ▸ intervalIntegral_tendsto_integral_Ioi 0 hg.integrableOn tendsto_id
  have hAbot : Tendsto A atBot (𝓝 (-(1 / 2))) := by
    refine ((hAtop.comp tendsto_neg_atBot_atTop).neg).congr fun t => ?_
    simp [hAodd]
  have hright : ∫ t in Ioi 0, (g t : ℂ) * e t + (W t : ℂ) * e t * ((ω : ℂ) * Complex.I)
      = 1 / 2 := by
    have hW : ∀ t ∈ Ioi (0 : ℝ), W t = A t - 1 / 2 := fun t ht => by
      simp [W, Real.sign_of_pos (mem_Ioi.1 ht)]
    have heq : EqOn (fun t => (g t : ℂ) * e t + (W t : ℂ) * e t * ((ω : ℂ) * Complex.I))
        (fun t => (g t : ℂ) * e t + ((A t - 1 / 2 : ℝ) : ℂ) * e t * ((ω : ℂ) * Complex.I))
        (Ioi 0) := fun t ht => by simp only [hW t ht]
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv (1 / 2) t)
        (hF.integrableOn.congr_fun heq measurableSet_Ioi) (hlim _ _ hAtop)]
    simp [hA, he]
  have hleft : ∫ t in Iic 0, (g t : ℂ) * e t + (W t : ℂ) * e t * ((ω : ℂ) * Complex.I)
      = 1 / 2 := by
    rw [integral_Iic_eq_integral_Iio]
    have hW : ∀ t ∈ Iio (0 : ℝ), W t = A t - -(1 / 2) := fun t ht => by
      simp only [W, Real.sign_of_neg (mem_Iio.1 ht)]
      ring
    have heq : EqOn (fun t => (g t : ℂ) * e t + (W t : ℂ) * e t * ((ω : ℂ) * Complex.I))
        (fun t => (g t : ℂ) * e t + ((A t - -(1 / 2) : ℝ) : ℂ) * e t * ((ω : ℂ) * Complex.I))
        (Iio 0) := fun t ht => by simp only [hW t ht]
    have hint' := hF.integrableOn.congr_fun heq measurableSet_Iio
    rw [setIntegral_congr_fun measurableSet_Iio heq, ← integral_Iic_eq_integral_Iio,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hderiv (-(1 / 2)) t)
        ((integrableOn_Iic_iff_integrableOn_Iio (μ := volume)).2 hint') (hlim _ _ hAbot)]
    simp [hA, he]
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hF.integrableOn hF.integrableOn
  rw [hright, hleft, integral_add hge (hWe.mul_const _), integral_mul_const,
    show ∫ t, (g t : ℂ) * e t = 0 from hfourier ω hω, zero_add] at hsum
  rw [eq_div_iff hω0]
  linear_combination Complex.I * hsum + (∫ t, (W t : ℂ) * e t) * (ω : ℂ) * Complex.I_sq
