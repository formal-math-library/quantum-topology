import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Interpolation between two strong types

Marcinkiewicz interpolation for two finite exponents `p₀ < p < p₁`: a map which is subadditive on
truncations and bounded from `L^p₀` to `L^p₀` and from `L^p₁` to `L^p₁` is bounded from `L^p`
to `L^p` on functions lying in both end spaces.
-/

open MeasureTheory Set ENNReal
open scoped ContDiff

namespace FloerAnalysis

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- `∫_0^y t ^ (r - 1) dt = y ^ r / r` as a lower Lebesgue integral. -/
theorem lintegral_rpow_Ioo_zero {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) :
    ∫⁻ t in Ioo 0 y, ENNReal.ofReal (t ^ (r - 1)) = ENNReal.ofReal (y ^ r / r) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (r - 1)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hio : IntegrableOn (fun t : ℝ => t ^ (r - 1)) (Ioo 0 y) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).1 hint).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hr.ne', sub_zero]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  exact Real.rpow_nonneg ht.1.le _

/-- `∫_y^∞ t ^ (-r - 1) dt = y ^ (-r) / r` as a lower Lebesgue integral, for `y > 0`. -/
theorem lintegral_rpow_Ioi {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    ∫⁻ t in Ioi y, ENNReal.ofReal (t ^ (-r - 1)) = ENNReal.ofReal (y ^ (-r) / r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hy),
    integral_Ioi_rpow_of_lt (by linarith) hy, sub_add_cancel, neg_div_neg_eq]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg (hy.le.trans ht.le) _

/-- Integrating the tail moments `∫_{u > t} u ^ p₀` against `t ^ (p - 1 - p₀)` gives the `p`-th
moment. -/
theorem lintegral_tail_moment [SFinite μ] {u : α → ℝ} (hu : Measurable u) (hu0 : ∀ a, 0 ≤ u a)
    {p₀ p : ℝ} (hp₀ : 0 < p₀) (h : p₀ < p) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (p - p₀ - 1)) *
        ∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ =
      ENNReal.ofReal (p - p₀)⁻¹ * ∫⁻ a, ENNReal.ofReal (u a ^ p) ∂μ := by
  have hs : ∀ t : ℝ, MeasurableSet {a | t < u a} := fun t => measurableSet_lt measurable_const hu
  set g : ℝ → α → ℝ≥0∞ := fun t a => {z : ℝ × α | z.1 < u z.2}.indicator
    (fun z => ENNReal.ofReal (z.1 ^ (p - p₀ - 1)) * ENNReal.ofReal (u z.2 ^ p₀)) (t, a) with hg
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst (hu.comp measurable_snd))
    fun_prop
  calc _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ a, g t a ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator (hs t)]
        rfl
    _ = ∫⁻ a, (∫⁻ t in Ioi (0 : ℝ), g t a) ∂μ := lintegral_lintegral_swap hgm.aemeasurable
    _ = ∫⁻ a, ENNReal.ofReal (p - p₀)⁻¹ * ENNReal.ofReal (u a ^ p) ∂μ := by
        refine lintegral_congr fun a => ?_
        have h1 : ∀ t, g t a = (Iio (u a)).indicator
            (fun t => ENNReal.ofReal (t ^ (p - p₀ - 1)) * ENNReal.ofReal (u a ^ p₀)) t :=
          fun t => rfl
        simp_rw [h1]
        rw [setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
          lintegral_mul_const _ (by fun_prop), lintegral_rpow_Ioo_zero (sub_pos.2 h) (hu0 a),
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (hu0 a) _) (sub_pos.2 h).le),
          ← ENNReal.ofReal_mul (inv_nonneg.2 (sub_pos.2 h).le), div_mul_eq_mul_div, inv_mul_eq_div,
          ← Real.rpow_add' (hu0 a) (by linarith), sub_add_cancel]
    _ = _ := lintegral_const_mul _ (by fun_prop)

/-- Integrating the head moments `∫_{u ≤ t} u ^ p₁` against `t ^ (p - 1 - p₁)` gives the `p`-th
moment. -/
theorem lintegral_head_moment [SFinite μ] {u : α → ℝ} (hu : Measurable u) (hu0 : ∀ a, 0 ≤ u a)
    {p p₁ : ℝ} (hp : 0 < p) (h : p < p₁) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (-(p₁ - p) - 1)) *
        ∫⁻ a in {a | u a ≤ t}, ENNReal.ofReal (u a ^ p₁) ∂μ =
      ENNReal.ofReal (p₁ - p)⁻¹ * ∫⁻ a, ENNReal.ofReal (u a ^ p) ∂μ := by
  have hs : ∀ t : ℝ, MeasurableSet {a | u a ≤ t} := fun t => measurableSet_le hu measurable_const
  set g : ℝ → α → ℝ≥0∞ := fun t a => {z : ℝ × α | u z.2 ≤ z.1}.indicator
    (fun z => ENNReal.ofReal (z.1 ^ (-(p₁ - p) - 1)) * ENNReal.ofReal (u z.2 ^ p₁)) (t, a) with hg
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.indicator ?_ (measurableSet_le (hu.comp measurable_snd) measurable_fst)
    fun_prop
  calc _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ a, g t a ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator (hs t)]
        rfl
    _ = ∫⁻ a, (∫⁻ t in Ioi (0 : ℝ), g t a) ∂μ := lintegral_lintegral_swap hgm.aemeasurable
    _ = ∫⁻ a, ENNReal.ofReal (p₁ - p)⁻¹ * ENNReal.ofReal (u a ^ p) ∂μ := by
        refine lintegral_congr fun a => ?_
        have h1 : ∀ t, g t a = (Ici (u a)).indicator
            (fun t => ENNReal.ofReal (t ^ (-(p₁ - p) - 1)) * ENNReal.ofReal (u a ^ p₁)) t :=
          fun t => rfl
        simp_rw [h1]
        rw [setLIntegral_indicator measurableSet_Ici, lintegral_mul_const _ (by fun_prop)]
        rcases (hu0 a).eq_or_lt with h0 | h0
        · simp [← h0, Real.zero_rpow (hp.trans h).ne', Real.zero_rpow hp.ne']
        · rw [inter_eq_left.2 (Ici_subset_Ioi.2 h0), setLIntegral_congr Ioi_ae_eq_Ici.symm,
            lintegral_rpow_Ioi (sub_pos.2 h) h0,
            ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg h0.le _) (sub_pos.2 h).le),
            ← ENNReal.ofReal_mul (inv_nonneg.2 (sub_pos.2 h).le), div_mul_eq_mul_div,
            inv_mul_eq_div, ← Real.rpow_add h0, neg_sub, sub_add_cancel]
    _ = _ := lintegral_const_mul _ (by fun_prop)

/-- The analytic core of interpolation: a distribution bound by the two truncated moments of `u`
bounds the `p`-th moment of `v` by that of `u`. -/
theorem lintegral_rpow_le_of_meas_lt_le [SFinite μ] {u : α → ℝ} (hu : Measurable u)
    (hu0 : ∀ a, 0 ≤ u a) {v : β → ℝ} (hv : AEMeasurable v ν) (hv0 : 0 ≤ᵐ[ν] v)
    {p₀ p p₁ : ℝ} (hp₀ : 0 < p₀) (h₀ : p₀ < p) (h₁ : p < p₁) {A₀ A₁ : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → ν {b | t < v b} ≤
      A₀ * ENNReal.ofReal (t ^ (-p₀)) * ∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ +
        A₁ * ENNReal.ofReal (t ^ (-p₁)) * ∫⁻ a in {a | u a ≤ t}, ENNReal.ofReal (u a ^ p₁) ∂μ) :
    ∫⁻ b, ENNReal.ofReal (v b ^ p) ∂ν ≤
      ENNReal.ofReal p * (A₀ * ENNReal.ofReal (p - p₀)⁻¹ + A₁ * ENNReal.ofReal (p₁ - p)⁻¹) *
        ∫⁻ a, ENNReal.ofReal (u a ^ p) ∂μ := by
  have hp : 0 < p := hp₀.trans h₀
  set I₀ : ℝ → ℝ≥0∞ := fun t => ∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ
  set I₁ : ℝ → ℝ≥0∞ := fun t => ∫⁻ a in {a | u a ≤ t}, ENNReal.ofReal (u a ^ p₁) ∂μ
  have hm₀ : Measurable I₀ := Antitone.measurable fun s t hst =>
    lintegral_mono_set fun a ha => lt_of_le_of_lt hst ha
  have hm₁ : Measurable I₁ := Monotone.measurable fun s t hst =>
    lintegral_mono_set fun a ha => le_trans (show u a ≤ s from ha) hst
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν hv0 hv hp, mul_assoc (ENNReal.ofReal p)]
  gcongr
  calc ∫⁻ t in Ioi (0 : ℝ), ν {b | t < v b} * ENNReal.ofReal (t ^ (p - 1))
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (A₀ * (ENNReal.ofReal (t ^ (p - p₀ - 1)) * I₀ t) +
          A₁ * (ENNReal.ofReal (t ^ (-(p₁ - p) - 1)) * I₁ t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        refine (mul_le_mul_left (h t ht) _).trans (le_of_eq ?_)
        have e₀ : ENNReal.ofReal (t ^ (p - p₀ - 1)) =
            ENNReal.ofReal (t ^ (-p₀)) * ENNReal.ofReal (t ^ (p - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht]; ring_nf
        have e₁ : ENNReal.ofReal (t ^ (-(p₁ - p) - 1)) =
            ENNReal.ofReal (t ^ (-p₁)) * ENNReal.ofReal (t ^ (p - 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht]; ring_nf
        rw [e₀, e₁]
        ring
    _ = _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_tail_moment hu hu0 hp₀ h₀,
          lintegral_head_moment hu hu0 hp h₁]
        ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A strong type bound gives the distribution bound of one half of a sum. -/
theorem meas_half_lt_enorm_le {g : β → F} {p : ℝ} (hp : 0 < p) (hg : AEStronglyMeasurable g ν)
    {t : ℝ} (ht : 0 < t) :
    ν {b | t / 2 < ‖g b‖} ≤
      ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (t ^ (-p)) *
        eLpNorm g (ENNReal.ofReal p) ν ^ p := by
  have h := meas_ge_le_mul_pow_eLpNorm_enorm ν (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hg (ε := ENNReal.ofReal (t / 2)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (fun h => absurd h ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal hp.le] at h
  refine (measure_mono fun b (hb : t / 2 < ‖g b‖) => ?_).trans (h.trans (le_of_eq ?_))
  · show ENNReal.ofReal (t / 2) ≤ ‖g b‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hb.le
  · congr 1
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow (by positivity),
      Real.div_rpow ht.le zero_le_two, inv_div, Real.rpow_neg ht.le, div_eq_mul_inv]

/-- Splitting a function at height `t` costs, in the end spaces, at most the two truncated moments
which enter the interpolation. -/
theorem eLpNorm_split_le {f g h : α → E} {u : α → ℝ} (hu : Measurable u)
    (hfu : ∀ᵐ a ∂μ, ‖f a‖ = u a) {t p₀ p₁ : ℝ} (ht : 0 < t) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hg : ∀ a, ‖g a‖ ≤ ‖f a‖) (hg0 : ∀ a, ‖f a‖ ≤ t → g a = 0)
    (hh : ∀ a, ‖h a‖ ≤ min ‖f a‖ (2 * t)) :
    eLpNorm g (ENNReal.ofReal p₀) μ ^ p₀ ≤
        ∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ ∧
      eLpNorm h (ENNReal.ofReal p₁) μ ^ p₁ ≤
        ∫⁻ a in {a | u a ≤ t}, ENNReal.ofReal (u a ^ p₁) ∂μ +
          ENNReal.ofReal (2 ^ p₁) * ENNReal.ofReal (t ^ p₁) * ENNReal.ofReal (t ^ (-p₀)) *
            ∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ := by
  have hs : MeasurableSet {a | t < u a} := measurableSet_lt measurable_const hu
  have key : ∀ {q : ℝ} (_ : 0 < q) (k : α → E), eLpNorm k (ENNReal.ofReal q) μ ^ q =
      ∫⁻ a, ENNReal.ofReal (‖k a‖ ^ q) ∂μ := fun {q} hq k => by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
    refine lintegral_congr fun a => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  have htail : ∀ᵐ a ∂μ, t < u a → ENNReal.ofReal ((2 * t) ^ p₁) ≤
      ENNReal.ofReal (2 ^ p₁) * ENNReal.ofReal (t ^ p₁) * ENNReal.ofReal (t ^ (-p₀)) *
        ENNReal.ofReal (u a ^ p₀) := by
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two ht.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc _ (t ^ (-p₀)), Real.rpow_neg ht.le, inv_mul_eq_div,
      ← Real.div_rpow (ht.trans ha).le ht.le]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow ((one_le_div ht).2 ha.le) hp₀.le)
  constructor
  · rw [key hp₀, ← lintegral_indicator hs]
    refine lintegral_mono_ae ?_
    filter_upwards [hfu] with a ha
    by_cases hta : t < u a
    · rw [Set.indicator_of_mem (s := {a | t < u a}) hta, ← ha]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hg a) hp₀.le)
    · rw [Set.indicator_of_notMem (s := {a | t < u a}) hta, hg0 a (ha.trans_le (not_lt.1 hta)),
        norm_zero, Real.zero_rpow hp₀.ne', ENNReal.ofReal_zero]
  · have hsc : {a | u a ≤ t} = {a | t < u a}ᶜ := by ext a; simp
    rw [key hp₁, ← lintegral_const_mul' _ _ (by finiteness), hsc,
      ← lintegral_add_compl (fun a => ENNReal.ofReal (‖h a‖ ^ p₁)) hs, add_comm]
    refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono_ae ?_)
    · filter_upwards [ae_restrict_of_ae hfu] with a ha
      rw [← ha]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) ((hh a).trans (min_le_left _ _)) hp₁.le)
    · filter_upwards [ae_restrict_of_ae htail, self_mem_ae_restrict hs] with a ha hmem
      exact (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) ((hh a).trans (min_le_right _ _)) hp₁.le)).trans
        (ha hmem)

/-- **Marcinkiewicz interpolation** between two strong types, for a map which need only be
subadditive and bounded on a class `P` of functions that can be split at every height. The class
of all functions in both end spaces (split by indicators) and that of smooth compactly supported
functions (split by smooth truncation) are examples. -/
theorem exists_eLpNorm_le_of_interpolate [SFinite μ] {p₀ p p₁ : ℝ}
    (hp₀ : 0 < p₀) (h₀ : p₀ < p) (h₁ : p < p₁) (C₀ C₁ : NNReal) :
    ∃ C : NNReal, ∀ (T : (α → E) → β → F) (P : (α → E) → Prop),
      (∀ f, P f → AEStronglyMeasurable f μ ∧ AEStronglyMeasurable (T f) ν) →
      (∀ f, P f → ∀ t : ℝ, 0 < t → ∃ g h, P g ∧ P h ∧ g + h = f ∧
        (∀ a, ‖g a‖ ≤ ‖f a‖) ∧ (∀ a, ‖f a‖ ≤ t → g a = 0) ∧
        ∀ a, ‖h a‖ ≤ min ‖f a‖ (2 * t)) →
      (∀ g h, P g → P h → ∀ᵐ b ∂ν, ‖T (g + h) b‖ ≤ ‖T g b‖ + ‖T h b‖) →
      (∀ g, P g →
        eLpNorm (T g) (ENNReal.ofReal p₀) ν ≤ C₀ * eLpNorm g (ENNReal.ofReal p₀) μ ∧
        eLpNorm (T g) (ENNReal.ofReal p₁) ν ≤ C₁ * eLpNorm g (ENNReal.ofReal p₁) μ) →
      ∀ f, P f → eLpNorm (T f) (ENNReal.ofReal p) ν ≤ C * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp : 0 < p := hp₀.trans h₀
  have hp₁ : 0 < p₁ := hp.trans h₁
  set A₁ : ℝ≥0∞ := ENNReal.ofReal (2 ^ p₁) * (C₁ : ℝ≥0∞) ^ p₁
  set A₀ : ℝ≥0∞ :=
    ENNReal.ofReal (2 ^ p₀) * (C₀ : ℝ≥0∞) ^ p₀ + A₁ * ENNReal.ofReal (2 ^ p₁)
  set B : ℝ≥0∞ :=
    ENNReal.ofReal p * (A₀ * ENNReal.ofReal (p - p₀)⁻¹ + A₁ * ENNReal.ofReal (p₁ - p)⁻¹)
  have hB : B ^ p⁻¹ ≠ ⊤ := by
    simp only [B, A₀, A₁]
    finiteness
  refine ⟨(B ^ p⁻¹).toNNReal, fun T P hmeas hsplit hadd hT f hf => ?_⟩
  rw [ENNReal.coe_toNNReal hB]
  obtain ⟨hfm, hTf⟩ := hmeas f hf
  set u : α → ℝ := fun a => ‖hfm.mk f a‖
  have hu : Measurable u := hfm.stronglyMeasurable_mk.norm.measurable
  have hfu : ∀ᵐ a ∂μ, ‖f a‖ = u a := by
    filter_upwards [hfm.ae_eq_mk] with a ha
    simp only [u, ← ha]
  have hfu' : ∀ᵐ a ∂μ, ‖f a‖ₑ ^ p = ENNReal.ofReal (u a ^ p) := by
    filter_upwards [hfu] with a ha
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ha]
  have hdist : ∀ t : ℝ, 0 < t → ν {b | t < ‖T f b‖} ≤
      A₀ * ENNReal.ofReal (t ^ (-p₀)) * ∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ +
        A₁ * ENNReal.ofReal (t ^ (-p₁)) *
          ∫⁻ a in {a | u a ≤ t}, ENNReal.ofReal (u a ^ p₁) ∂μ := by
    intro t ht
    obtain ⟨g, h, hPg, hPh, rfl, hg, hg0, hh⟩ := hsplit f hf t ht
    obtain ⟨hgI, hhI⟩ := eLpNorm_split_le hu hfu ht hp₀ hp₁ hg hg0 hh
    refine (measure_mono_ae (t := {b | t / 2 < ‖T g b‖} ∪ {b | t / 2 < ‖T h b‖}) ?_).trans
      ((measure_union_le _ _).trans ?_)
    · filter_upwards [hadd g h hPg hPh] with b hb (hlt : t < ‖T (g + h) b‖)
      refine (lt_or_ge (t / 2) ‖T g b‖).imp id fun h1 => ?_
      show t / 2 < ‖T h b‖
      linarith
    · grw [meas_half_lt_enorm_le hp₀ (hmeas g hPg).2 ht,
        meas_half_lt_enorm_le hp₁ (hmeas h hPh).2 ht, (hT g hPg).1, (hT h hPh).2,
        ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ENNReal.mul_rpow_of_nonneg _ _ hp₁.le, hgI, hhI]
      have e : ENNReal.ofReal (t ^ (-p₁)) * ENNReal.ofReal (t ^ p₁) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht, neg_add_cancel,
          Real.rpow_zero, ENNReal.ofReal_one]
      refine le_of_eq ?_
      simp only [A₀, A₁]
      calc _ = ENNReal.ofReal (2 ^ p₀) * (C₀ : ℝ≥0∞) ^ p₀ * ENNReal.ofReal (t ^ (-p₀)) *
              (∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ) +
            (ENNReal.ofReal (2 ^ p₁) * (C₁ : ℝ≥0∞) ^ p₁ * ENNReal.ofReal (t ^ (-p₁)) *
              (∫⁻ a in {a | u a ≤ t}, ENNReal.ofReal (u a ^ p₁) ∂μ) +
            ENNReal.ofReal (2 ^ p₁) * (C₁ : ℝ≥0∞) ^ p₁ * ENNReal.ofReal (2 ^ p₁) *
              (ENNReal.ofReal (t ^ (-p₁)) * ENNReal.ofReal (t ^ p₁)) *
              ENNReal.ofReal (t ^ (-p₀)) *
              ∫⁻ a in {a | t < u a}, ENNReal.ofReal (u a ^ p₀) ∂μ) := by ring
        _ = _ := by rw [e]; ring
  have hfin := lintegral_rpow_le_of_meas_lt_le (p := p) hu (fun a => norm_nonneg _)
    hTf.norm.aemeasurable (Filter.Eventually.of_forall fun b => norm_nonneg _) hp₀ h₀ h₁ hdist
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm,
    one_div, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), lintegral_congr_ae hfu']
  gcongr
  refine le_of_eq_of_le (lintegral_congr fun b => ?_) hfin
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- A smooth compactly supported function splits at every height into two such functions, the
first vanishing where `‖f‖ ≤ t` and the second bounded by `2 * t`. -/
theorem exists_smooth_split [NormedSpace ℝ E] [HasContDiffBump E] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {t : ℝ} (ht : 0 < t) :
    ∃ g h : V → E, (ContDiff ℝ ∞ g ∧ HasCompactSupport g) ∧
      (ContDiff ℝ ∞ h ∧ HasCompactSupport h) ∧ g + h = f ∧
      (∀ a, ‖g a‖ ≤ ‖f a‖) ∧ (∀ a, ‖f a‖ ≤ t → g a = 0) ∧
      ∀ a, ‖h a‖ ≤ min ‖f a‖ (2 * t) := by
  let b : ContDiffBump (0 : E) := ⟨t, 2 * t, ht, by linarith⟩
  have hb : ContDiff ℝ ∞ fun a => b (f a) := b.contDiff.comp hf
  refine ⟨fun a => (1 - b (f a)) • f a, fun a => b (f a) • f a,
    ⟨(contDiff_const.sub hb).smul hf, hc.smul_left⟩, ⟨hb.smul hf, hc.smul_left⟩, ?_, fun a => ?_,
    fun a ha => ?_, fun a => ?_⟩
  · ext a
    simp [sub_smul]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 b.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ b.nonneg)
  · show (1 - b (f a)) • f a = 0
    rw [b.one_of_mem_closedBall (by simpa [b] using ha), sub_self, zero_smul]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    refine le_min (mul_le_of_le_one_left (norm_nonneg _) b.le_one) ?_
    rcases lt_or_ge ‖f a‖ (2 * t) with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h.le
    · rw [b.zero_of_le_dist (by simpa [b, dist_zero_right] using h), zero_mul]
      positivity

end FloerAnalysis
