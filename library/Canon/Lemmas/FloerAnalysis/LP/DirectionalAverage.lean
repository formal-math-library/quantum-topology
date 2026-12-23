/-
The Riesz transforms are bounded in `L^p` for `p` a power of two.
-/
import Canon.Lemmas.FloerAnalysis.LP.HalfSpaceProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Averages of half space projections

The integral of the points of the unit ball over the half of it that faces `ξ` is a positive
multiple of `ξ / |ξ|`, the same for every `ξ`.  So the multiplier `⟪v, ξ⟫ / |ξ|` of a Riesz
transform is an average of half space projections, and is bounded in `L^(2^(k+1))` with them.

In the plane the same holds for `conj ξ / |ξ|` and for its square `conj ξ / ξ`.  The square carries
`∂u/∂x + i ∂u/∂y` to `∂u/∂x - i ∂u/∂y`, so that the whole derivative of a test function is bounded
by its Cauchy-Riemann part.
-/

open MeasureTheory FourierTransform SchwartzMap LineDeriv Metric
open scoped ENNReal NNReal ComplexConjugate Real RealInnerProductSpace

noncomputable section

namespace FloerAnalysis

/-- A finite integral of maps of uniformly bounded `L^r` norm, `r ≥ 1` finite, has that norm at
most the total mass times the bound. -/
theorem eLpNorm_integral_le_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} [IsFiniteMeasure ν] {μ : Measure β} [SFinite μ] {G : α → β → ℂ}
    (hG : StronglyMeasurable (Function.uncurry G)) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ∞)
    {B : ℝ≥0∞} (hB : ∀ a, eLpNorm (G a) r μ ≤ B) :
    eLpNorm (fun x => ∫ a, G a x ∂ν) r μ ≤ ν Set.univ * B := by
  set s := r.toReal
  have hs : 1 ≤ s := by simpa using ENNReal.toReal_mono hr' hr
  have hs0 : 0 < s := by linarith
  have hr0 : r ≠ 0 := (one_pos.trans_le hr).ne'
  have hν : ν Set.univ ≠ ∞ := measure_ne_top ν _
  have hx : ∀ x, ‖∫ a, G a x ∂ν‖ₑ ^ s ≤
      ν Set.univ ^ (s - 1) * ∫⁻ a, ‖G a x‖ₑ ^ s ∂ν := by
    intro x
    have hm : AEStronglyMeasurable (fun a => G a x) ν :=
      (hG.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (f := fun a => G a x) zero_lt_one hs hm
    simp only [eLpNorm', ENNReal.rpow_one, div_one] at h
    calc ‖∫ a, G a x ∂ν‖ₑ ^ s ≤ ((∫⁻ a, ‖G a x‖ₑ ^ s ∂ν) ^ (1 / s) *
          ν Set.univ ^ (1 - 1 / s)) ^ s := by
          gcongr
          exact (enorm_integral_le_lintegral_enorm _).trans h
      _ = ν Set.univ ^ (s - 1) * ∫⁻ a, ‖G a x‖ₑ ^ s ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            mul_comm, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
          congr 2
          field_simp
  have hmeas : Measurable (Function.uncurry fun x a => ‖G a x‖ₑ ^ s) :=
    (hG.comp_measurable measurable_swap).enorm.pow_const s
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr', one_div,
    ENNReal.rpow_inv_le_iff hs0]
  calc (∫⁻ x, ‖∫ a, G a x ∂ν‖ₑ ^ s ∂μ)
      ≤ ∫⁻ x, ν Set.univ ^ (s - 1) * ∫⁻ a, ‖G a x‖ₑ ^ s ∂ν ∂μ := lintegral_mono hx
    _ = ν Set.univ ^ (s - 1) * ∫⁻ a, ∫⁻ x, ‖G a x‖ₑ ^ s ∂μ ∂ν := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hν),
          lintegral_lintegral_swap hmeas.aemeasurable]
    _ ≤ ν Set.univ ^ (s - 1) * (B ^ s * ν Set.univ) := by
        gcongr
        rw [← lintegral_const]
        refine lintegral_mono fun a => ?_
        have := hB a
        rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr', one_div,
          ENNReal.rpow_inv_le_iff hs0] at this
    _ = (ν Set.univ * B) ^ s := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, mul_left_comm, mul_comm (ν Set.univ ^ s)]
        congr 1
        conv_lhs => rw [mul_comm]
        conv_rhs => rw [show s = 1 + (s - 1) by ring,
          ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An isometry carries the integral over a half ball to that over its image. -/
theorem integral_halfBall_map (R : V ≃ₗᵢ[ℝ] V) (ξ : V) :
    ∫ y in ball (0 : V) 1 ∩ {y | 0 < ⟪y, R ξ⟫}, y =
      R (∫ y in ball (0 : V) 1 ∩ {y | 0 < ⟪y, ξ⟫}, y) := by
  rw [← R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding]
  refine Eq.trans ?_ (R.toContinuousLinearEquiv.integral_comp_comm _)
  congr 2
  ext y
  simp

variable (V) in
/-- The integral of the points of the unit ball over the half that faces `ξ` is a positive
multiple of `ξ / ‖ξ‖`, the same for every `ξ`. -/
theorem exists_integral_halfBall_eq : ∃ c : ℝ, 0 < c ∧
    ∀ ξ : V, ∫ y in ball (0 : V) 1 ∩ {y | 0 < ⟪y, ξ⟫}, y = (c / ‖ξ‖) • ξ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, one_pos, fun ξ => Subsingleton.elim _ _⟩
  obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
  set s : Set V := ball (0 : V) 1 ∩ {y | 0 < ⟪y, u⟫} with hs
  have hso : IsOpen s :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  have hint : IntegrableOn (fun y : V => y) s :=
    (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall (0 : V) 1)).mono_set
      (Set.inter_subset_left.trans ball_subset_closedBall)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • u = ∫ y in s, y := by
    rw [← Submodule.mem_span_singleton, ← Submodule.reflection_eq_self_iff]
    have h := integral_halfBall_map (Submodule.reflection (ℝ ∙ u)) u
    rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)] at h
    exact h.symm
  have hc' : ∫ y in s, ⟪u, y⟫ = c := by
    rw [integral_inner hint u, ← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  refine ⟨c, ?_, fun ξ => ?_⟩
  · rw [← hc', setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le (hso.measure_pos volume ⟨(2⁻¹ : ℝ) • u, ?_⟩)
        (measure_mono fun y hy => ⟨?_, hy⟩)
      · simp [hs, norm_smul, hu, real_inner_smul_left]
        norm_num
      · rw [Function.mem_support, real_inner_comm]
        exact ne_of_gt hy.2
    · filter_upwards [ae_restrict_mem hso.measurableSet] with y hy
      rw [real_inner_comm]
      exact le_of_lt hy.2
    · exact hint.const_inner u
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hn : ‖u‖ = ‖(‖ξ‖⁻¹ : ℝ) • ξ‖ := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ'.ne']
    have h := integral_halfBall_map (Submodule.reflection (ℝ ∙ (u - (‖ξ‖⁻¹ : ℝ) • ξ))ᗮ) u
    rw [Submodule.reflection_sub hn, ← hc, map_smul, Submodule.reflection_sub hn, smul_smul,
      ← div_eq_mul_inv] at h
    rw [← h]
    congr 2
    ext y
    simp [real_inner_smul_right, hξ']

variable (V) in
/-- **The Riesz transforms are bounded in `L^(2^(k+1))`.** -/
theorem exists_eLpNorm_fourier_riesz_le (k : ℕ) :
    ∃ A : ℝ≥0, ∀ (v : V) (g : V → ℂ), Integrable g → (∃ C : ℝ, ∀ ξ, ‖g ξ‖ ≤ C) →
      eLpNorm (𝓕 fun ξ => ((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * g ξ) (2 ^ (k + 1)) (volume : Measure V) ≤
        A * ‖v‖ₑ * eLpNorm (𝓕 g) (2 ^ (k + 1)) volume := by
  obtain ⟨A, hA⟩ := exists_eLpNorm_fourier_halfSpace_le (V := V) k
  obtain ⟨c, hc, hball⟩ := exists_integral_halfBall_eq V
  set ν : Measure V := volume.restrict (ball 0 1) with hν
  have : IsFiniteMeasure ν := ⟨by simpa [hν] using measure_ball_lt_top⟩
  refine ⟨(Real.toNNReal c⁻¹ * (ν Set.univ).toNNReal) * A, fun v g hg hbd => ?_⟩
  set q : ℝ≥0∞ := 2 ^ (k + 1)
  obtain ⟨g', hg'm, hgg'⟩ := hg.aestronglyMeasurable
  have hg'i : Integrable g' := hg.congr hgg'
  set T : Set (V × V) := Prod.fst ⁻¹' ball 0 1 ∩ {p | 0 < ⟪p.1, p.2⟫} with hT
  have hTm : MeasurableSet T := ((isOpen_ball.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_fst.inner continuous_snd))).measurableSet
  set J : V × V → ℂ := T.indicator fun p => (⟪v, p.1⟫ : ℂ) * g' p.2 with hJ
  have hJm : StronglyMeasurable J := ((Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_fst)).stronglyMeasurable.mul
    (hg'm.comp_measurable measurable_snd)).indicator hTm
  set G : V → V → ℂ := fun y x => 𝓕 (fun ξ => J (y, ξ)) x with hG
  have hΦ : StronglyMeasurable fun p : (V × V) × V => 𝐞 (-⟪p.2, p.1.2⟫) • J (p.1.1, p.2) :=
    (Real.continuous_fourierChar.comp
      ((continuous_snd.inner (continuous_snd.comp continuous_fst)).neg)).stronglyMeasurable.smul
      (hJm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hGm : StronglyMeasurable (Function.uncurry G) := hΦ.integral_prod_right'
  have hGB : ∀ y, eLpNorm (G y) q (volume : Measure V) ≤ ‖v‖ₑ * (A * eLpNorm (𝓕 g) q volume) := by
    intro y
    by_cases hy : y ∈ ball (0 : V) 1
    · have heq : G y = fun x => (⟪v, y⟫ : ℂ) • 𝓕 ({ξ | 0 < innerSL ℝ y ξ}.indicator g) x := by
        funext x
        simp only [hG]
        rw [Real.fourier_congr_ae (f₂ := (⟪v, y⟫ : ℂ) • {ξ | 0 < innerSL ℝ y ξ}.indicator g) ?_ x]
        · exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ _ (⟪v, y⟫ : ℂ)) x
        filter_upwards [hgg'] with ξ hξ
        by_cases h : 0 < ⟪y, ξ⟫
        · simp [hJ, hT, h, hξ, mem_ball_zero_iff.1 hy]
        · simp [hJ, hT, h]
      rw [heq]
      refine (eLpNorm_const_smul_le (c := (⟪v, y⟫ : ℂ))
        (f := 𝓕 ({ξ | 0 < innerSL ℝ y ξ}.indicator g))).trans (mul_le_mul' ?_ (hA _ g hg hbd))
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
      refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm v y).trans ?_)
      exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hy).le
    · have heq : G y = 0 := by
        funext x
        simp only [hG]
        rw [show (fun ξ => J (y, ξ)) = 0 from funext fun ξ => Set.indicator_of_notMem
          (fun h => hy h.1) _]
        simp [Real.fourier_eq]
      simp [heq]
  have hswap : ∀ x, 𝓕 (fun ξ => ((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * g ξ) x =
      ((c⁻¹ : ℝ) : ℂ) • ∫ y, G y x ∂ν := by
    intro x
    have hint : Integrable (fun p : V × V => 𝐞 (-⟪p.2, x⟫) • J p) (ν.prod volume) := by
      refine ((integrable_const ‖v‖).mul_prod hg'i.norm).mono ?_ (.of_forall fun p => ?_)
      · exact ((Real.continuous_fourierChar.comp
          ((continuous_snd.inner continuous_const).neg)).stronglyMeasurable.smul
          hJm).aestronglyMeasurable
      · rw [Circle.norm_smul]
        by_cases hp : p ∈ T
        · rw [hJ, Set.indicator_of_mem hp, norm_mul, norm_mul, norm_norm, norm_norm,
            Complex.norm_real]
          refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm v p.1).trans ?_) (norm_nonneg _)
          exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hp.1).le
        · rw [hJ, Set.indicator_of_notMem hp, norm_zero]
          positivity
    have : (∫ y, G y x ∂ν) = ∫ ξ, ∫ y, 𝐞 (-⟪ξ, x⟫) • J (y, ξ) ∂ν :=
      integral_integral_swap hint
    rw [this, ← integral_smul, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [hgg'] with ξ hξ
    have hdir : (∫ y, J (y, ξ) ∂ν) = ((c * (⟪v, ξ⟫ / ‖ξ‖) : ℝ) : ℂ) * g' ξ := by
      have hm : MeasurableSet {y : V | 0 < ⟪y, ξ⟫} :=
        (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
      have hi : IntegrableOn (fun y : V => y) (ball (0 : V) 1 ∩ {y | 0 < ⟪y, ξ⟫}) :=
        (continuous_id.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : V) 1)).mono_set
            (Set.inter_subset_left.trans ball_subset_closedBall)
      calc (∫ y, J (y, ξ) ∂ν)
          = ∫ y in ball 0 1, {y | 0 < ⟪y, ξ⟫}.indicator (fun y => (⟪v, y⟫ : ℂ) * g' ξ) y :=
            setIntegral_congr_fun measurableSet_ball fun y hy => by
              by_cases h : 0 < ⟪y, ξ⟫
              · simp [hJ, hT, h, mem_ball_zero_iff.1 hy]
              · simp [hJ, hT, h]
        _ = ((∫ y in ball (0 : V) 1 ∩ {y | 0 < ⟪y, ξ⟫}, ⟪v, y⟫ : ℝ) : ℂ) * g' ξ := by
            rw [setIntegral_indicator hm, integral_mul_const, integral_complex_ofReal]
        _ = ((c * (⟪v, ξ⟫ / ‖ξ‖) : ℝ) : ℂ) * g' ξ := by
            rw [integral_inner hi, hball, real_inner_smul_right]
            congr 2
            ring
    simp only [Circle.smul_def, smul_eq_mul, integral_const_mul, hdir, hξ]
    have hc0 : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
    rw [Complex.ofReal_mul]
    linear_combination (-(𝐞 (-⟪ξ, x⟫) : ℂ) * ((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * g' ξ) * hc0
  rw [funext hswap]
  refine (eLpNorm_const_smul_le (c := ((c⁻¹ : ℝ) : ℂ)) (f := fun x => ∫ y, G y x ∂ν)).trans ?_
  refine (mul_le_mul' le_rfl (eLpNorm_integral_le_mul hGm (one_le_pow₀ one_le_two)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hGB)).trans (le_of_eq ?_)
  have h1 : ‖((c⁻¹ : ℝ) : ℂ)‖ₑ = (c⁻¹.toNNReal : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc.le), ENNReal.ofReal]
  rw [h1, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top ν _)]
  ring

/-- The multiplier of a Riesz transform preserves bounded integrable functions. -/
theorem riesz_mul_integrable_bounded (v : V) {g : V → ℂ} (hg : Integrable g) {C : ℝ}
    (hC : ∀ ξ, ‖g ξ‖ ≤ C) : Integrable (fun ξ => ((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * g ξ) ∧
      ∀ ξ, ‖((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * g ξ‖ ≤ ‖v‖ * C := by
  have hm : ∀ ξ : V, ‖((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ)‖ ≤ ‖v‖ := fun ξ => by
    rw [Complex.norm_real, norm_div, norm_norm]
    exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (norm_inner_le_norm v ξ)
  refine ⟨hg.bdd_mul (Complex.measurable_ofReal.comp
    ((continuous_const.inner continuous_id).measurable.div measurable_norm)).aestronglyMeasurable
    (.of_forall hm), fun ξ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hm ξ) (hC ξ) (norm_nonneg _) (norm_nonneg _)

/-- The multiplier `conj ξ / |ξ|` is bounded in `L^(2^(k+1))`. -/
theorem exists_eLpNorm_fourier_unitConj_le (k : ℕ) :
    ∃ A : ℝ≥0, ∀ g : ℂ → ℂ, Integrable g → (∃ C : ℝ, ∀ ξ, ‖g ξ‖ ≤ C) →
      eLpNorm (𝓕 fun ξ => conj ξ / (‖ξ‖ : ℂ) * g ξ) (2 ^ (k + 1)) (volume : Measure ℂ) ≤
        A * eLpNorm (𝓕 g) (2 ^ (k + 1)) volume := by
  obtain ⟨A, hA⟩ := exists_eLpNorm_fourier_riesz_le ℂ k
  refine ⟨2 * A, fun g hg hbd => ?_⟩
  obtain ⟨C, hC⟩ := hbd
  set R : ℂ → ℂ → ℂ := fun v ξ => ((⟪v, ξ⟫ / ‖ξ‖ : ℝ) : ℂ) * g ξ with hR
  have hRi : ∀ v, Integrable (R v) := fun v => (riesz_mul_integrable_bounded v hg hC).1
  have hc : ∀ v, AEStronglyMeasurable (𝓕 (R v)) (volume : Measure ℂ) := fun v =>
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
      (hRi v)).aestronglyMeasurable
  have e : (fun ξ => conj ξ / (‖ξ‖ : ℂ) * g ξ) =
      R 1 + (-Complex.I) • R Complex.I := by
    funext ξ
    have : conj ξ = (⟪1, ξ⟫ : ℂ) - Complex.I * (⟪Complex.I, ξ⟫ : ℂ) := by
      apply Complex.ext <;> simp [Complex.inner]
    simp only [this, hR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
    ring
  have e' : (𝓕 fun ξ => conj ξ / (‖ξ‖ : ℂ) * g ξ) =
      𝓕 (R 1) + (-Complex.I) • 𝓕 (R Complex.I) := by
    rw [e]
    refine (VectorFourier.fourierIntegral_add (L := innerₗ ℂ) (μ := (volume : Measure ℂ))
      Real.continuous_fourierChar continuous_inner (hRi 1) ((hRi _).smul _)).trans ?_
    exact congrArg _ (VectorFourier.fourierIntegral_const_smul _ _ _ _ _)
  rw [e']
  refine (eLpNorm_add_le (hc 1) ((hc _).const_smul _) (one_le_pow₀ one_le_two)).trans ?_
  refine (add_le_add (hA 1 g hg ⟨C, hC⟩) (eLpNorm_const_smul_le.trans
    (mul_le_mul' le_rfl (hA Complex.I g hg ⟨C, hC⟩)))).trans (le_of_eq ?_)
  have h1 : ‖(1 : ℂ)‖ₑ = 1 := by simp
  have h2 : ‖Complex.I‖ₑ = 1 := by simp [← ofReal_norm]
  rw [enorm_neg, h1, h2, ENNReal.coe_mul]
  push_cast
  ring

/-- The multiplier `conj ξ / ξ`, applied to a test function, is bounded in `L^(2^(k+1))`. -/
theorem exists_eLpNorm_conjQuotient_le (k : ℕ) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(ℂ, ℂ),
      eLpNorm (𝓕 fun ξ => conj ξ / ξ * 𝓕⁻ (f : ℂ → ℂ) ξ) (2 ^ (k + 1)) (volume : Measure ℂ) ≤
        C * eLpNorm f (2 ^ (k + 1)) volume := by
  obtain ⟨A, hA⟩ := exists_eLpNorm_fourier_unitConj_le k
  refine ⟨A * A, fun f => ?_⟩
  set g : ℂ → ℂ := fun ξ => 𝓕⁻ f ξ with hg
  have hgi : Integrable g := (𝓕⁻ f).integrable
  have hgb : ∀ ξ, ‖g ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ f) := fun ξ =>
    norm_le_seminorm ℝ (𝓕⁻ f) ξ
  set h : ℂ → ℂ := fun ξ => conj ξ / (‖ξ‖ : ℂ) * g ξ with hh
  have hm : ∀ ξ : ℂ, ‖conj ξ / (‖ξ‖ : ℂ)‖ ≤ 1 := fun ξ => by
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hhi : Integrable h := hgi.bdd_mul
    ((Complex.continuous_conj.measurable.div
      (Complex.measurable_ofReal.comp measurable_norm)).aestronglyMeasurable)
    (.of_forall hm)
  have hhb : ∀ ξ, ‖h ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ f) := fun ξ => by
    rw [hh, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm ξ)).trans (hgb ξ)
  have e1 : (fun ξ : ℂ => conj ξ / ξ * 𝓕⁻ (f : ℂ → ℂ) ξ) =
      fun ξ => conj ξ / (‖ξ‖ : ℂ) * h ξ := by
    funext ξ
    rw [← fourierInv_coe]
    simp only [hh, hg, ← mul_assoc]
    congr 1
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have hn : (‖ξ‖ : ℂ) ≠ 0 := by simpa using hξ
      field_simp
      linear_combination (conj ξ) * (Complex.conj_mul' ξ).symm
  have e2 : 𝓕 g = (f : ℂ → ℂ) := by
    rw [hg, ← fourier_coe, fourier_fourierInv_eq]
  rw [e1, ENNReal.coe_mul, mul_assoc, ← e2]
  exact (hA h hhi ⟨_, hhb⟩).trans (mul_le_mul' le_rfl (hA g hgi ⟨_, hgb⟩))

/-- The multiplier `conj ξ / ξ` carries `∂u/∂x + i ∂u/∂y` to `∂u/∂x - i ∂u/∂y`. -/
theorem conjQuotient_dbar_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    𝓕 (fun ξ => conj ξ / ξ *
        𝓕⁻ (fun w => fderiv ℝ u w 1 + Complex.I * fderiv ℝ u w Complex.I) ξ) z =
      fderiv ℝ u z 1 - Complex.I * fderiv ℝ u z Complex.I := by
  set P : 𝓢(ℂ, ℂ) := ∂_{(1 : ℂ)} u + Complex.I • ∂_{Complex.I} u with hP
  set M : 𝓢(ℂ, ℂ) := ∂_{(1 : ℂ)} u - Complex.I • ∂_{Complex.I} u with hM
  have hPc : (fun w => fderiv ℝ u w 1 + Complex.I * fderiv ℝ u w Complex.I) = (P : ℂ → ℂ) := by
    funext w; simp [hP, lineDerivOp_apply_eq_fderiv]
  have hd : ∀ (m ξ : ℂ), 𝓕⁻ (∂_{m} u) ξ =
      -(2 * π * Complex.I) * ((inner ℝ ξ m : ℝ) : ℂ) * 𝓕⁻ u ξ := fun m ξ => by
    have : (inner ℝ · m : ℂ → ℝ).HasTemperateGrowth := by fun_prop
    rw [fourierInv_lineDerivOp_eq]
    simp only [smul_apply, smulLeftCLM_apply_apply this, smul_eq_mul, Complex.real_smul]
    ring
  have hquot : (fun ξ => conj ξ / ξ * 𝓕⁻ (P : ℂ → ℂ) ξ) =ᵐ[volume] (𝓕⁻ M : 𝓢(ℂ, ℂ)) := by
    have : ∀ᵐ ξ : ℂ, ξ ≠ 0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [this] with ξ hξ
    have h1 : ((inner ℝ ξ 1 : ℝ) : ℂ) = ξ.re := by simp [Complex.inner]
    have h2 : ((inner ℝ ξ Complex.I : ℝ) : ℂ) = ξ.im := by simp [Complex.inner]
    rw [← fourierInv_coe]
    simp only [hP, hM, FourierTransform.fourierInv_add, FourierTransform.fourierInv_smul,
      sub_eq_add_neg, ← neg_smul, add_apply, smul_apply, smul_eq_mul, hd, h1, h2]
    have e : ξ = ξ.re + ξ.im * Complex.I := (Complex.re_add_im ξ).symm
    have ec : conj ξ = ξ.re - ξ.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [div_mul_eq_mul_div, div_eq_iff hξ]
    linear_combination (-(2 * π * Complex.I) * 𝓕⁻ u ξ) *
      ((conj ξ) * e.symm - ξ * ec.symm)
  rw [hPc, Real.fourier_congr_ae hquot, ← fourier_coe, fourier_fourierInv_eq]
  simp [hM, lineDerivOp_apply_eq_fderiv]

end FloerAnalysis
