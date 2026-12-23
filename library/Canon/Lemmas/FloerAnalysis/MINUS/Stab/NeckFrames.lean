/-
Small frames for functions of small Dirichlet integral on the strip.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Small frames

A function on the strip that is zero on the two edges and has a small Dirichlet integral is
small on the boundary of some rectangle of size `δ` about every point: most horizontal segments
carry little of the integral, and most vertical segments between two of them do so too.  In the
stabilisation of the minus complex this is the statement that a holomorphic curve passes a long
neck only in small discs.

## Main results

* `FloerAnalysis.exists_small_horizontal`, `FloerAnalysis.exists_small_vertical`: good segments.
* `FloerAnalysis.exists_small_frame`: the rectangle.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace FloerAnalysis

/-- A function on an interval moves at most by the mean of `λ` times the length and `λ⁻¹` times
the integral of the square of its derivative. -/
theorem abs_sub_le_of_lintegral_sq_le {g g' : ℝ → ℝ} {a x l H : ℝ} (hax : a ≤ x) (hl : 0 < l)
    (hH0 : 0 ≤ H) (hg : ContinuousOn g (Icc a x)) (hd : ∀ r ∈ Ioo a x, HasDerivAt g (g' r) r)
    (hm : Measurable g') (hH : ∫⁻ r in Ioo a x, ENNReal.ofReal (g' r ^ 2) ≤ ENNReal.ofReal H) :
    |g x - g a| ≤ ((x - a) * l + H / l) / 2 := by
  have hsq : IntegrableOn (fun r => g' r ^ 2) (Ioo a x) := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun r => sq_nonneg (g' r))]
    exact hH.trans_lt ENNReal.ofReal_lt_top
  have hsqle : ∫ r in Ioo a x, g' r ^ 2 ≤ H := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun r => sq_nonneg (g' r))
      hsq.1]
    exact ENNReal.toReal_le_of_le_ofReal hH0 hH
  have hconst : IntegrableOn (fun _ => l) (Ioo a x) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hbound : ∀ r, |g' r| ≤ (l + g' r ^ 2 / l) / 2 := fun r => by
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have : l + g' r ^ 2 / l - |g' r| * 2 = (l - |g' r|) ^ 2 / l := by
      field_simp
      nlinarith [sq_abs (g' r)]
    rw [this]
    positivity
  have hmaj : IntegrableOn (fun r => (l + g' r ^ 2 / l) / 2) (Ioo a x) :=
    (hconst.add (hsq.div_const l)).div_const 2
  have hint : IntegrableOn g' (Ioo a x) :=
    hmaj.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hval : ∫ r in Ioo a x, g' r = g x - g a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax hg hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).2 hint)
  rw [← hval]
  refine abs_integral_le_integral_abs.trans ((integral_mono hint.abs hmaj hbound).trans ?_)
  rw [integral_div, integral_add hconst (hsq.div_const l), integral_div, setIntegral_const,
    Real.volume_real_Ioo_of_le hax, smul_eq_mul]
  gcongr

/-- A measurable function of small integral is small somewhere in an interval off any countable
set. -/
theorem exists_mem_notMem_lt {h : ℝ → ℝ≥0∞} (hh : Measurable h) {u v η : ℝ} {E : ℝ} {C : Set ℝ}
    (hC : C.Countable) (hE0 : 0 ≤ E) (hη : 0 < η) (hint : ∫⁻ r, h r ≤ ENNReal.ofReal E)
    (hE : E < η * (v - u)) : ∃ r ∈ Ioo u v, r ∉ C ∧ h r < ENNReal.ofReal η := by
  by_contra! hcon
  have hsub : Ioo u v ⊆ C ∪ {r | ENNReal.ofReal η ≤ h r} := fun r hr =>
    (em (r ∈ C)).imp id fun hrC => hcon r hr hrC
  have hmarkov := mul_meas_ge_le_lintegral (μ := volume) hh (ENNReal.ofReal η)
  have hlen : ENNReal.ofReal (v - u) ≤ volume {r | ENNReal.ofReal η ≤ h r} := by
    rw [← Real.volume_Ioo]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (by rw [hC.measure_zero, zero_add]))
  have h2 : ENNReal.ofReal (η * (v - u)) ≤ ENNReal.ofReal E := by
    rw [ENNReal.ofReal_mul hη.le]
    exact ((mul_le_mul' le_rfl hlen).trans hmarkov).trans hint
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hE0).1 h2) hE.not_ge

/-- The open strip. -/
theorem mem_openStrip {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((s, t) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
  ⟨hs, mem_univ _⟩

variable {G : ℝ × ℝ → ℝ} {F : Set (ℝ × ℝ)} {E ε : ℝ}

/-- **A good horizontal segment.**  Every interval of times of length more than `4 E / ε²` has
a time at which the function is below `ε / 2` on the whole segment. -/
theorem exists_small_horizontal (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : F.Countable)
    (hd : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ F → DifferentiableAt ℝ G z)
    (h₀ : ∀ t, G (0, t) = 0)
    (hE : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (fderiv ℝ G z (1, 0) ^ 2) ≤ ENNReal.ofReal E)
    (hE0 : 0 ≤ E) (hε : 0 < ε) {u v : ℝ} (huv : 4 * E < ε ^ 2 * (v - u)) :
    ∃ t ∈ Ioo u v, ∀ s ∈ Icc (0 : ℝ) 1, |G (s, t)| < ε / 2 := by
  have hmeas : Measurable fun z => ENNReal.ofReal (fderiv ℝ G z (1, 0) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_fderiv_apply_const ℝ G (1, 0)).pow_const 2)
  set h : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (fderiv ℝ G (s, t) (1, 0) ^ 2)
  have hint : ∫⁻ t, h t ≤ ENNReal.ofReal E := by
    refine le_of_eq_of_le ?_ hE
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm' _ hmeas,
      Measure.restrict_univ]
  obtain ⟨t, ht, htF, hlt⟩ := exists_mem_notMem_lt (h := h) hmeas.lintegral_prod_left'
    (hF.image Prod.snd) hE0 (show 0 < ε ^ 2 / 4 by positivity) hint
    (show E < ε ^ 2 / 4 * (v - u) by linarith)
  refine ⟨t, ht, fun s hs => ?_⟩
  set H := (h t).toReal
  have hfin : h t ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hHlt : H < ε ^ 2 / 4 := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hc : ContinuousOn (fun r => G (r, t)) (Icc 0 s) :=
    hG.comp (by fun_prop) fun r hr => ⟨⟨hr.1, hr.2.trans hs.2⟩, mem_univ _⟩
  have hder : ∀ r ∈ Ioo 0 s, HasDerivAt (fun r => G (r, t)) (fderiv ℝ G (r, t) (1, 0)) r :=
    fun r hr => (hd (r, t) (mem_openStrip ⟨hr.1, hr.2.trans_le hs.2⟩)
      fun h' => htF ⟨_, h', rfl⟩).hasFDerivAt.comp_hasDerivAt r
      (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r t))
  have hb := abs_sub_le_of_lintegral_sq_le hs.1 (half_pos hε) ENNReal.toReal_nonneg hc hder
    ((measurable_fderiv_apply_const ℝ G (1, 0)).comp (by fun_prop))
    (H := H) ((lintegral_mono_set (Ioo_subset_Ioo_right hs.2)).trans
      (ENNReal.ofReal_toReal hfin).ge)
  rw [h₀, sub_zero] at hb
  refine hb.trans_lt ?_
  have h1 : H / (ε / 2) < ε / 2 := by rw [div_lt_iff₀ (half_pos hε)]; nlinarith
  nlinarith [hs.2, hs.1]

/-- **A good vertical segment.**  Between two times at distance at most `ℓ`, at the first of
which the function is below `ε / 2`, every interval of the segment of length more than
`4 E ℓ / ε²` has a point at which it stays below `ε` in between. -/
theorem exists_small_vertical (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : F.Countable)
    (hd : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ F → DifferentiableAt ℝ G z)
    (hE : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (fderiv ℝ G z (0, 1) ^ 2) ≤ ENNReal.ofReal E)
    (hE0 : 0 ≤ E) (hε : 0 < ε) {c e ℓ : ℝ} (hℓ : 0 < ℓ) (hlen : e - c ≤ ℓ)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, |G (s, c)| < ε / 2) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (huv : 4 * E * ℓ < ε ^ 2 * (v - u)) :
    ∃ s ∈ Ioo u v, ∀ t ∈ Icc c e, |G (s, t)| < ε := by
  have hmeas : Measurable fun z => ENNReal.ofReal (fderiv ℝ G z (0, 1) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_fderiv_apply_const ℝ G (0, 1)).pow_const 2)
  set h : ℝ → ℝ≥0∞ := fun s => (Ioo (0 : ℝ) 1).indicator
    (fun s => ∫⁻ t, ENNReal.ofReal (fderiv ℝ G (s, t) (0, 1) ^ 2)) s
  have hint : ∫⁻ s, h s ≤ ENNReal.ofReal E := by
    refine le_of_eq_of_le ?_ hE
    rw [lintegral_indicator measurableSet_Ioo, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hmeas.aemeasurable, Measure.restrict_univ]
  have hη : 0 < ε ^ 2 / (4 * ℓ) := by positivity
  obtain ⟨s, hs, hsF, hlt⟩ := exists_mem_notMem_lt (h := h)
    (hmeas.lintegral_prod_right'.indicator measurableSet_Ioo) (hF.image Prod.fst) hE0 hη hint
    (show E < ε ^ 2 / (4 * ℓ) * (v - u) by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith)
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans_lt hs.1, hs.2.trans_le hv⟩
  simp only [h, indicator_of_mem hs01] at hlt
  set V := (∫⁻ t, ENNReal.ofReal (fderiv ℝ G (s, t) (0, 1) ^ 2)).toReal
  have hfin := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hVlt : V < ε ^ 2 / (4 * ℓ) := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hlt
    rwa [ENNReal.toReal_ofReal hη.le] at this
  refine ⟨s, hs, fun t ht => ?_⟩
  have hcont : ContinuousOn (fun r => G (s, r)) (Icc c t) :=
    hG.comp (by fun_prop) fun r _ => ⟨Ioo_subset_Icc_self hs01, mem_univ _⟩
  have hder : ∀ r ∈ Ioo c t, HasDerivAt (fun r => G (s, r)) (fderiv ℝ G (s, r) (0, 1)) r :=
    fun r _ => (hd (s, r) (mem_openStrip hs01) fun h' => hsF ⟨_, h', rfl⟩).hasFDerivAt
      |>.comp_hasDerivAt r (HasDerivAt.prodMk (hasDerivAt_const r s) (hasDerivAt_id r))
  have hb := abs_sub_le_of_lintegral_sq_le ht.1 (l := ε / (2 * ℓ)) (by positivity)
    ENNReal.toReal_nonneg hcont hder
    ((measurable_fderiv_apply_const ℝ G (0, 1)).comp (by fun_prop))
    (H := V) ((setLIntegral_le_lintegral _ _).trans (ENNReal.ofReal_toReal hfin).ge)
  have h1 : (t - c) * (ε / (2 * ℓ)) ≤ ε / 2 := by
    calc (t - c) * (ε / (2 * ℓ)) ≤ ℓ * (ε / (2 * ℓ)) :=
          mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : V / (ε / (2 * ℓ)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    calc V < ε ^ 2 / (4 * ℓ) := hVlt
      _ = ε / 2 * (ε / (2 * ℓ)) := by field_simp; ring
  have := abs_sub_abs_le_abs_sub (G (s, t)) (G (s, c))
  linarith [hc s (Ioo_subset_Icc_self hs01)]

/-- **The frame.**  If `16 E < δ ε²` every point of the strip is in a rectangle inside its
square of half side `δ`, clipped by the strip, on whose boundary the function is below `ε`. -/
theorem exists_small_frame (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : F.Countable)
    (hd : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ F → DifferentiableAt ℝ G z)
    (h₀ : ∀ t, G (0, t) = 0) (h₁ : ∀ t, G (1, t) = 0)
    (hE : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ENNReal.ofReal
      (fderiv ℝ G z (1, 0) ^ 2 + fderiv ℝ G z (0, 1) ^ 2) ≤ ENNReal.ofReal E)
    (hE0 : 0 ≤ E) (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hEδ : 16 * E < δ * ε ^ 2)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ∃ a b c e : ℝ, 0 ≤ a ∧ a ≤ z.1 ∧ z.1 ≤ b ∧ b ≤ 1 ∧ c < z.2 ∧ z.2 < e ∧
      Icc a b ×ˢ Icc c e ⊆ closedBall z δ ∧
      ∀ w ∈ Icc a b ×ˢ Icc c e, (w.1 = a ∨ w.1 = b ∨ w.2 = c ∨ w.2 = e) → |G w| < ε := by
  obtain ⟨s₀, t₀⟩ := z
  have hEs : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (fderiv ℝ G z (1, 0) ^ 2) ≤ ENNReal.ofReal E :=
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))).trans
      hE
  have hEt : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (fderiv ℝ G z (0, 1) ^ 2) ≤ ENNReal.ofReal E :=
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))).trans
      hE
  have hδε : 0 < δ * ε ^ 2 := by positivity
  obtain ⟨c, hc, hcG⟩ := exists_small_horizontal hG hF hd h₀ hEs hE0 hε
    (u := t₀ - δ) (v := t₀ - δ / 2) (by linarith)
  obtain ⟨e, he, heG⟩ := exists_small_horizontal hG hF hd h₀ hEs hE0 hε
    (u := t₀ + δ / 2) (v := t₀ + δ) (by linarith)
  have hv : ∀ u : ℝ, 0 ≤ u → u + δ / 2 ≤ 1 →
      ∃ s ∈ Ioo u (u + δ / 2), ∀ t ∈ Icc c e, |G (s, t)| < ε := fun u hu hu' =>
    exists_small_vertical hG hF hd hEt hE0 hε (ℓ := 2 * δ) (by linarith)
      (by linarith [hc.1, he.2]) hcG hu hu' (by nlinarith)
  obtain ⟨a, ha0, has, has', haG⟩ : ∃ a, 0 ≤ a ∧ a ≤ s₀ ∧ s₀ - δ ≤ a ∧
      ∀ t ∈ Icc c e, |G (a, t)| < ε := by
    rcases le_or_gt δ s₀ with h | h
    · obtain ⟨a, ha, haG⟩ := hv (s₀ - δ) (by linarith) (by linarith [hz.1.2])
      exact ⟨a, by linarith [ha.1], by linarith [ha.2], ha.1.le, haG⟩
    · exact ⟨0, le_rfl, hz.1.1, by linarith, fun t _ => by rw [h₀, abs_zero]; exact hε⟩
  obtain ⟨b, hb1, hbs, hbs', hbG⟩ : ∃ b, b ≤ 1 ∧ s₀ ≤ b ∧ b ≤ s₀ + δ ∧
      ∀ t ∈ Icc c e, |G (b, t)| < ε := by
    rcases le_or_gt (s₀ + δ) 1 with h | h
    · obtain ⟨b, hb, hbG⟩ := hv (s₀ + δ / 2) (by linarith [hz.1.1]) (by linarith)
      exact ⟨b, by linarith [hb.2], by linarith [hb.1], by linarith [hb.2], hbG⟩
    · exact ⟨1, le_rfl, hz.1.2, h.le, fun t _ => by rw [h₁, abs_zero]; exact hε⟩
  refine ⟨a, b, c, e, ha0, has, hbs, hb1, by linarith [hc.2], by linarith [he.1], ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    constructor <;> constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hc.1, he.2]
  · rintro ⟨s, t⟩ ⟨hs, ht⟩ (rfl | rfl | rfl | rfl)
    · exact haG t ht
    · exact hbG t ht
    · exact (hcG s ⟨ha0.trans hs.1, hs.2.trans hb1⟩).trans (half_lt_self hε)
    · exact (heG s ⟨ha0.trans hs.1, hs.2.trans hb1⟩).trans (half_lt_self hε)

/-- Where the frames are small every point at which the function reaches `ε` is inside a
rectangle of size `δ` on whose boundary it does not. -/
theorem exists_interior_frame (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : F.Countable)
    (hd : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ F → DifferentiableAt ℝ G z)
    (h₀ : ∀ t, G (0, t) = 0) (h₁ : ∀ t, G (1, t) = 0)
    (hE : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ENNReal.ofReal
      (fderiv ℝ G z (1, 0) ^ 2 + fderiv ℝ G z (0, 1) ^ 2) ≤ ENNReal.ofReal E)
    (hE0 : 0 ≤ E) (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hEδ : 16 * E < δ * ε ^ 2)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hGz : ε ≤ |G z|) :
    ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ z ∈ interior Q ∧
      Q ⊆ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ ∧ ∀ w ∈ Q, w ∉ interior Q → |G w| < ε := by
  obtain ⟨a, b, c, e, ha, haz, hbz, hb, hcz, hze, hsub, hfr⟩ :=
    exists_small_frame hG hF hd h₀ h₁ hE hE0 hε hδ hδ₁ hEδ hz
  have hint : interior (Icc a b ×ˢ Icc c e) = Ioo a b ×ˢ Ioo c e := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hfr' : ∀ w ∈ Icc a b ×ˢ Icc c e, w ∉ interior (Icc a b ×ˢ Icc c e) → |G w| < ε := by
    intro w hw hwi
    refine hfr w hw ?_
    by_contra! hne
    rw [hint] at hwi
    exact hwi ⟨⟨lt_of_le_of_ne hw.1.1 (Ne.symm hne.1), lt_of_le_of_ne hw.1.2 hne.2.1⟩,
      ⟨lt_of_le_of_ne hw.2.1 (Ne.symm hne.2.2.1), lt_of_le_of_ne hw.2.2 hne.2.2.2⟩⟩
  refine ⟨_, isCompact_Icc.prod isCompact_Icc, ?_, fun w hw => ⟨hsub hw,
    ⟨ha.trans hw.1.1, hw.1.2.trans hb⟩, mem_univ _⟩, hfr'⟩
  by_contra hni
  exact (hfr' z ⟨⟨haz, hbz⟩, hcz.le, hze.le⟩ hni).not_ge hGz

end FloerAnalysis
