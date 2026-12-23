/-
A series in `q` is not a Mordell integral.
-/
import Canon.Lemmas.GukovManolescu.SeriesUniqueness
import Canon.Lemmas.Disproofs.GukovManolescu.Proofs.SechMeasure

/-!
# No series in `q` is a Mordell integral

* `Disproofs.GukovManolescu.not_forall_evalExp_eq`: no series in rational powers of `q` that
  converges in the unit disc takes at `q = e ^ h`, `h < 0` near `0`, the values
  `c ∫ exp (h (4 t² + 9) / 8) dt / cosh (π t)` with `c ≠ 0`.
-/

open MeasureTheory ProbabilityTheory Complex Filter TomitaTakesaki
open scoped Topology

namespace Disproofs.GukovManolescu

/-- The exponent `(4 t² + 9) / 8` of the Mordell integral. -/
noncomputable def mordellExponent (t : ℝ) : ℝ := (4 * t ^ 2 + 9) / 8

/-- The integral exists for negative arguments. -/
theorem mem_interior_mordellExponent {x : ℝ} (hx : x < 0) :
    x ∈ interior (integrableExpSet mordellExponent sechMeasure) := by
  refine mem_interior.2 ⟨Set.Iio 0, fun y hy => ?_, isOpen_Iio, hx⟩
  refine Integrable.of_bound
    (Continuous.aestronglyMeasurable (by unfold mordellExponent; fun_prop)) 1
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  refine mul_nonpos_of_nonpos_of_nonneg (le_of_lt hy) ?_
  unfold mordellExponent
  positivity

/-- The equality near `0` extends to the negative axis. -/
theorem evalExp_eq_of_near {f : HahnSeries ℚ ℚ}
    (hf : _root_.GukovManolescu.ConvergesInUnitDisc f) {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ Set.Ioo (-δ) 0, _root_.GukovManolescu.evalExp f x =
      c * ∫ t, Real.exp (x * mordellExponent t) ∂sechMeasure) {x : ℝ} (hx : x < 0) :
    _root_.GukovManolescu.evalExp f x = c * ∫ t, Real.exp (x * mordellExponent t) ∂sechMeasure := by
  have hU : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
  have h1 : AnalyticOnNhd ℂ (_root_.GukovManolescu.evalExp f) {z : ℂ | z.re < 0} :=
    hf.differentiableOn_evalExp.analyticOnNhd hU
  have h2 : AnalyticOnNhd ℂ (fun z => (c : ℂ) * complexMGF mordellExponent sechMeasure z)
      {z | z.re < 0} := fun z hz =>
    analyticAt_const.mul (analyticAt_complexMGF (mem_interior_mordellExponent hz))
  have hval : ∀ y : ℝ, (c : ℂ) * complexMGF mordellExponent sechMeasure y =
      ((c * ∫ t, Real.exp (y * mordellExponent t) ∂sechMeasure : ℝ) : ℂ) := fun y => by
    rw [complexMGF_ofReal, mgf]
    push_cast
    rfl
  have hz₀ : ((-δ / 2 : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} := by
    show ((-δ / 2 : ℝ) : ℂ).re < 0
    rw [ofReal_re]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] ((-δ / 2 : ℝ) : ℂ), _root_.GukovManolescu.evalExp f z =
      (c : ℂ) * complexMGF mordellExponent sechMeasure z := by
    have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] (-δ / 2)) (𝓝[≠] ((-δ / 2 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun y hy h => hy (ofReal_injective h)⟩
    refine ht.frequently (Eventually.frequently ?_)
    have hmem : Set.Ioo (-δ) 0 ∈ 𝓝 (-δ / 2) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [nhdsWithin_le_nhds hmem] with y hy
    rw [← _root_.GukovManolescu.ofReal_evalExp, hval, h y hy]
  have h3 := h1.eqOn_of_preconnected_of_frequently_eq h2
    (convex_halfSpace_re_lt 0).isPreconnected hz₀ hfreq (show ((x : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} by
      simpa using hx)
  beta_reduce at h3
  rw [← _root_.GukovManolescu.ofReal_evalExp, hval] at h3
  exact_mod_cast h3

/-- **No series is a Mordell integral.** -/
theorem not_forall_evalExp_eq {f : HahnSeries ℚ ℚ}
    (hf : _root_.GukovManolescu.ConvergesInUnitDisc f) {c δ : ℝ} (hc : c ≠ 0) (hδ : 0 < δ) :
    ¬ ∀ x ∈ Set.Ioo (-δ) 0, _root_.GukovManolescu.evalExp f x =
      c * ∫ t, Real.exp (x * mordellExponent t) ∂sechMeasure := by
  intro h
  have hall := fun (x : ℝ) (hx : x < 0) => evalExp_eq_of_near hf hδ h hx
  have hvol : ∀ s : Set ℝ, sechMeasure s = 0 → volume s = 0 := fun s hs => by
    have h1 : {t : ℝ | ENNReal.ofReal (kernel 0 t) ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall fun t => by
        have : 0 < kernel 0 t := div_pos (Real.exp_pos _) (Real.cosh_pos _)
        simpa using this
    rwa [sechMeasure, withDensity_apply_eq_zero (by fun_prop), h1, Set.univ_inter] at hs
  have : NeZero sechMeasure := ⟨fun h0 => by
    have := hvol Set.univ (by rw [h0]; rfl)
    simp at this⟩
  have hpos : ∀ x : ℝ, x < 0 → 0 < ∫ t, Real.exp (x * mordellExponent t) ∂sechMeasure := fun x hx =>
    integral_exp_pos (integrable_of_mem_integrableExpSet
      (interior_subset (mem_interior_mordellExponent hx)))
  have hf0 : f ≠ 0 := by
    rintro rfl
    have h1 := hall (-1) (by norm_num)
    have h2 := mul_ne_zero hc (hpos (-1) (by norm_num)).ne'
    apply h2
    rw [← h1, _root_.GukovManolescu.evalExp_eq_tsum_exp]
    simp
  have hlim := _root_.GukovManolescu.tendsto_exp_mul_evalExp hf
  set κ : ℝ := f.order - 9 / 8 with hκ
  have hW : Tendsto (fun x : ℝ => ∫ t, Real.exp (-x * (t ^ 2 / 2 - κ)) ∂sechMeasure) atTop
      (𝓝 (f.coeff f.order / c)) := by
    refine (hlim.div_const c).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hall (-x) (by linarith), mul_left_comm, mul_div_cancel_left₀ _ hc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [← Real.exp_add, mordellExponent, hκ]
    ring_nf
  have hne : (f.coeff f.order : ℝ) / c ≠ 0 :=
    div_ne_zero (by exact_mod_cast HahnSeries.coeff_order_eq_zero.not.2 hf0) hc
  rcases le_or_gt κ 0 with h0 | h0
  · refine hne (tendsto_nhds_unique hW ?_)
    have h1 := tendsto_integral_filter_of_dominated_convergence (μ := sechMeasure) (l := atTop)
      (F := fun (x t : ℝ) => Real.exp (-x * (t ^ 2 / 2 - κ))) (f := fun _ => 0) (fun _ => 1)
      (Eventually.of_forall fun x => Continuous.aestronglyMeasurable (by fun_prop)) ?_
      (integrable_const _) ?_
    · simpa using h1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      nlinarith [sq_nonneg t, mul_nonneg hx (sq_nonneg t), mul_nonneg hx (neg_nonneg.2 h0)]
    · have h2 : ∀ᵐ t ∂sechMeasure, t ≠ 0 :=
        (withDensity_absolutelyContinuous _ _).ae_le (compl_mem_ae_iff.2 (measure_singleton 0))
      filter_upwards [h2] with t ht
      have h3 : 0 < t ^ 2 / 2 - κ := by
        have := pow_pos (abs_pos.2 ht) 2
        rw [sq_abs] at this
        linarith
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.atBot_mul_const h3)
  · refine not_tendsto_nhds_of_tendsto_atTop ?_ _ hW
    have hm : 0 < sechMeasure.real (Set.Ioo (-√κ) √κ) := by
      refine ENNReal.toReal_pos (fun h1 => ?_) (measure_ne_top _ _)
      have h2 := hvol _ h1
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
      linarith [Real.sqrt_pos.2 h0]
    have h1 : Tendsto (fun x : ℝ => Real.exp (x * (κ / 2)) * sechMeasure.real (Set.Ioo (-√κ) √κ))
        atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (by linarith))).atTop_mul_const hm
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hi : Integrable (fun t => Real.exp (-x * (t ^ 2 / 2 - κ))) sechMeasure := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (x * κ))
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      nlinarith [mul_nonneg hx.le (sq_nonneg t)]
    refine le_trans ?_ (setIntegral_le_integral (s := Set.Ioo (-√κ) √κ) hi
      (Eventually.of_forall fun t => (Real.exp_pos _).le))
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioo fun t ht => ?_
    rw [Real.exp_le_exp]
    have h2 : t ^ 2 ≤ κ := by
      rw [← Real.sq_sqrt h0.le]
      exact sq_le_sq' ht.1.le ht.2.le
    nlinarith

end Disproofs.GukovManolescu

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
