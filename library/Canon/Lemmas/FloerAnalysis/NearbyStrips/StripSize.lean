/-
Functions on a strip that are controlled near the edges and far away.
-/
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Weights

/-!
# The size of a function on a strip

We consider bounded functions on a strip whose mean squares over lines near the edges and far away
are controlled by those over nearby lines and by a function `E` of the time. We use a weight that
decays slowly. If the integral of `E` is small compared to the one of the square of the function,
then most of the latter is in a compact part of the strip.

## Main results

* `FloerAnalysis.NearbyStrips.integrableOn_div_cosh_sq`: the integrals are finite.
* `FloerAnalysis.NearbyStrips.exists_size`: the compact part.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- Integrals over parts of a set, with a weight. -/
theorem setIntegral_le_mul {α : Type*} [MeasurableSpace α] {ν : Measure α} {A B : Set α}
    (hA : MeasurableSet A) (hAB : A ⊆ B) {f h : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x)
    (h0 : ∀ x, 0 ≤ h x) (hh : IntegrableOn h B ν) (hfh : ∀ x ∈ A, f x ≤ c * h x) :
    ∫ x in A, f x ∂ν ≤ c * ∫ x in B, h x ∂ν := by
  refine (integral_mono_of_nonneg (.of_forall hf) ((hh.mono_set hAB).const_mul c)
    ((ae_restrict_mem hA).mono hfh)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hh (.of_forall h0)
    (LE.le.eventuallyLE hAB)) hc

/-- Iterated integrals over a rectangle. -/
private theorem setLIntegral_reProdIm {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (I T : Set ℝ) : ∫⁻ ζ in I ×ℂ T, f ζ.re ζ.im = ∫⁻ s in I, ∫⁻ t in T, f s t := by
  have h1 := Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun ζ : ℂ => f ζ.re ζ.im) (I ×ℂ T)
  have h2 : Complex.measurableEquivRealProd.symm ⁻¹' (I ×ℂ T) = I ×ˢ T := rfl
  rw [← h1, h2, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod (Function.uncurry f) hf.aemeasurable

/-- The weight is integrable. -/
theorem integrable_inv_cosh_sq {γ : ℝ} (hγ : γ ≠ 0) :
    Integrable fun t : ℝ => (Real.cosh (γ * t) ^ 2)⁻¹ := by
  refine (integrable_inv_one_add_sq.comp_mul_left' hγ).mono' (by fun_prop)
    (.of_forall fun t => ?_)
  rw [norm_inv, norm_pow, Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_sq']
  refine inv_anti₀ (by positivity) (add_le_add_right (sq_le_sq.2 ?_) _)
  rw [Real.abs_sinh]
  exact Real.self_le_sinh_iff.2 (abs_nonneg _)

/-- The strip is a product. -/
private theorem setOf_re_mem_eq (μ : ℝ) :
    {ζ : ℂ | ζ.re ∈ Icc μ (1 - μ)} = Icc μ (1 - μ) ×ℂ univ := by
  ext ζ
  simp [Complex.mem_reProdIm]

variable {F : Type*} [NormedAddCommGroup F]

/-- Bounded functions on a strip are square integrable with the weight. -/
theorem integrableOn_div_cosh_sq {G : ℂ → F} {μ γ : ℝ} (hγ : γ ≠ 0)
    (hG : ContinuousOn G {ζ | ζ.re ∈ Icc μ (1 - μ)})
    (hG1 : ∀ ζ, ζ.re ∈ Icc μ (1 - μ) → ‖G ζ‖ ≤ 1) :
    IntegrableOn (fun ζ => (‖G ζ‖ / Real.cosh (γ * ζ.im)) ^ 2) {ζ | ζ.re ∈ Icc μ (1 - μ)} := by
  have h1 : MeasurableSet {ζ : ℂ | ζ.re ∈ Icc μ (1 - μ)} := by
    rw [setOf_re_mem_eq]
    exact (isClosed_Icc.reProdIm isClosed_univ).measurableSet
  have h2 : IntegrableOn (fun ζ : ℂ => (Real.cosh (γ * ζ.im) ^ 2)⁻¹)
      {ζ | ζ.re ∈ Icc μ (1 - μ)} := by
    have h3 := (lintegral_ofReal_ne_top_iff_integrable
      (integrable_inv_cosh_sq hγ).aestronglyMeasurable (.of_forall fun t => by positivity)).2
        (integrable_inv_cosh_sq hγ)
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (.of_forall fun t => by positivity)).1 ?_
    rw [setOf_re_mem_eq, setLIntegral_reProdIm
      (f := fun _ t => ENNReal.ofReal (Real.cosh (γ * t) ^ 2)⁻¹) (by fun_prop), setLIntegral_const,
        Measure.restrict_univ]
    exact ENNReal.mul_ne_top h3 measure_Icc_lt_top.ne
  refine h2.mono' ?_ ((ae_restrict_mem h1).mono fun ζ hζ => ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ h1
    exact (hG.norm.div (by fun_prop) fun ζ _ => (Real.cosh_pos _).ne').pow 2
  · rw [norm_pow, norm_div, norm_norm, Real.norm_of_nonneg (Real.cosh_pos _).le, div_pow,
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hG1 ζ hζ))

/-- **The size of a function on a strip**: lines near the edges have bounded mean squares, and most
of the mean square of the function is in a compact part of the strip, if the one of `E` is small. -/
theorem exists_size {C ℓ T₀ : ℝ} (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) :
    ∃ K A r₀ ε₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ ℓ / 2 ∧ 0 < ε₀ ∧
      ∀ μ ∈ Ioo 0 r₀, ∀ γ ∈ Ioc 0 ε₀, ∀ (G : ℂ → F) (E : ℝ → ℝ),
      ContinuousOn G {ζ | ζ.re ∈ Icc μ (1 - μ)} → (∀ ζ, ζ.re ∈ Icc μ (1 - μ) → ‖G ζ‖ ≤ 1) →
      Continuous E → (∀ t, 0 ≤ E t) → Integrable (fun t => E t / Real.cosh (γ * t) ^ 2) →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ T, ∀ r₁ ∈ Ioc μ ℓ, ∀ r ∈ Icc μ r₁,
        ∫ t in T..(T + 1), ‖G ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ ^ 2 ≤
          C * ((∫ t in (T - 1)..(T + 2), ‖G ⟨1 / 2 + σ * (1 / 2 - r₁), t⟩‖ ^ 2 + E t) +
            ∫ r in μ..r₁, ∫ t in (T - 1)..(T + 2), ‖G ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ ^ 2)) →
      (∀ L ≥ 1, ∀ T : ℝ, T₀ + 2 * L ≤ |T| → ∀ s ∈ Icc μ (1 - μ),
        ∫ t in (T - L)..(T + L), ‖G ⟨s, t⟩‖ ^ 2 ≤ C * ((∫ t in (T - 2 * L)..(T + 2 * L), E t) +
          L⁻¹ * ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L), ‖G ⟨s, t⟩‖ ^ 2)) →
      let e := ∫ t, E t / Real.cosh (γ * t) ^ 2
      let N := ∫ ζ in {ζ | ζ.re ∈ Icc μ (1 - μ)}, (‖G ζ‖ / Real.cosh (γ * ζ.im)) ^ 2
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ r ∈ Icc μ (ℓ / 2),
        Integrable (fun t => (‖G ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ / Real.cosh (γ * t)) ^ 2) ∧
        ∫ t, (‖G ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ / Real.cosh (γ * t)) ^ 2 ≤ K * (e + N)) ∧
      (e ≤ ε₀ * N → N ≤ 2 * ∫ ζ in Icc r₀ (1 - r₀) ×ℂ Icc (-A) A, ‖G ζ‖ ^ 2) := by
  obtain ⟨K, A, r₀, ε₀, hK, hr₀, hr₀ℓ, hε₀, key⟩ := exists_lintegral_le (T₀ := T₀) hC hℓ hℓ2
  refine ⟨K, A, r₀, ε₀, hK, hr₀, hr₀ℓ, hε₀, fun μ hμ γ hγ G E hG hG1 hE hE0 hEi H2 H3 => ?_⟩
  -- the function on the strip, extended to the plane
  set f : ℝ → ℝ → ℝ := fun s t => ‖G ⟨max μ (min s (1 - μ)), t⟩‖ ^ 2
  have hclamp (s : ℝ) : max μ (min s (1 - μ)) ∈ Icc μ (1 - μ) :=
    ⟨le_max_left _ _, max_le (by linarith [hμ.2]) (min_le_right _ _)⟩
  have hf : Continuous (Function.uncurry f) := by
    refine ((hG.comp_continuous (f := fun p : ℝ × ℝ => (⟨max μ (min p.1 (1 - μ)), p.2⟩ : ℂ)) ?_
      fun p => hclamp p.1).norm).pow 2
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => (max μ (min p.1 (1 - μ)), p.2))
  have hfG {s : ℝ} (hs : s ∈ Icc μ (1 - μ)) (t : ℝ) : f s t = ‖G ⟨s, t⟩‖ ^ 2 := by
    simp only [f, min_eq_left hs.2, max_eq_right hs.1]
  have hf0 (s t : ℝ) : 0 ≤ f s t := sq_nonneg _
  have hside {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : r ∈ Icc μ ℓ) :
      1 / 2 + σ * (1 / 2 - r) ∈ Icc μ (1 - μ) := by
    rcases hσ with rfl | rfl
    · exact ⟨by linarith [hr.2, hμ.2], by linarith [hr.1]⟩
    · exact ⟨by linarith [hr.1], by linarith [hr.2, hμ.2]⟩
  have hw (a t : ℝ) : ENNReal.ofReal (a / Real.cosh (γ * t) ^ 2) =
      timeWeight γ t * ENNReal.ofReal a := by
    rw [timeWeight, ← ENNReal.ofReal_mul (by positivity), ← div_eq_inv_mul]
  have hwf : Measurable (Function.uncurry fun s t => timeWeight γ t * ENNReal.ofReal (f s t)) :=
    ((measurable_timeWeight γ).comp measurable_snd).mul hf.measurable.ennreal_ofReal
  have h0 := key μ hμ γ ⟨hγ.1.le, hγ.2⟩ f E hf hf0 hE hE0 (fun σ hσ T r₁ hr₁ r hr => ?_)
    (fun L hL T hT s hs => ?_)
  · intro e N
    have he : ∫⁻ t, timeWeight γ t * ENNReal.ofReal (E t) = ENNReal.ofReal e := by
      simp only [← hw]
      exact (ofReal_integral_eq_lintegral_ofReal hEi
        (.of_forall fun t => div_nonneg (hE0 t) (sq_nonneg _))).symm
    have hM : ∫⁻ s in Icc μ (1 - μ), ∫⁻ t, timeWeight γ t * ENNReal.ofReal (f s t) =
        ENNReal.ofReal N := by
      have h3 := setLIntegral_reProdIm hwf (Icc μ (1 - μ)) univ
      simp only [Measure.restrict_univ] at h3
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_div_cosh_sq hγ.1.ne' hG hG1)
        (.of_forall fun _ => sq_nonneg _), setOf_re_mem_eq, ← h3]
      refine setLIntegral_congr_fun (isClosed_Icc.reProdIm isClosed_univ).measurableSet
        fun ζ hζ => ?_
      simp only [hfG hζ.1, div_pow, hw]
    have he0 : 0 ≤ e := integral_nonneg fun t => div_nonneg (hE0 t) (sq_nonneg _)
    have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
    simp only [he, hM, ← ENNReal.ofReal_add he0 hN0, ← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_mul hε₀.le] at h0
    refine ⟨fun σ hσ r hr => ?_, fun h1 => ?_⟩
    · have h1 := hside hσ ⟨hr.1, hr.2.trans (half_le_self hℓ.le)⟩
      have h2 : Continuous fun t => f (1 / 2 + σ * (1 / 2 - r)) t / Real.cosh (γ * t) ^ 2 :=
        Continuous.div (by fun_prop) (by fun_prop) fun t => (pow_pos (Real.cosh_pos _) 2).ne'
      have h3 := h0.1 σ hσ r hr
      simp only [← hw] at h3
      simp only [div_pow, ← hfG h1]
      have h4 (t : ℝ) : 0 ≤ f (1 / 2 + σ * (1 / 2 - r)) t / Real.cosh (γ * t) ^ 2 :=
        div_nonneg (hf0 _ _) (sq_nonneg _)
      have h5 := (lintegral_ofReal_ne_top_iff_integrable h2.aestronglyMeasurable
        (.of_forall h4)).1 (h3.trans_lt ENNReal.ofReal_lt_top).ne
      refine ⟨h5, ?_⟩
      rwa [← ofReal_integral_eq_lintegral_ofReal h5 (.of_forall h4),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    · have h2 := h0.2 (ENNReal.ofReal_le_ofReal h1) ENNReal.ofReal_ne_top
      have h3 : ContinuousOn (fun ζ => ‖G ζ‖ ^ 2) (Icc r₀ (1 - r₀) ×ℂ Icc (-A) A) :=
        (hG.mono fun ζ hζ => ⟨hμ.2.le.trans hζ.1.1, hζ.1.2.trans (by linarith [hμ.2])⟩).norm.pow 2
      have h4 : ∫⁻ ζ in Icc r₀ (1 - r₀) ×ℂ Icc (-A) A, ENNReal.ofReal (‖G ζ‖ ^ 2) =
          ∫⁻ s in Icc r₀ (1 - r₀), ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f s t) := by
        rw [← setLIntegral_reProdIm (f := fun s t => ENNReal.ofReal (f s t))
          hf.measurable.ennreal_ofReal]
        refine setLIntegral_congr_fun (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
          fun ζ hζ => ?_
        rw [hfG ⟨hμ.2.le.trans hζ.1.1, hζ.1.2.trans (by linarith [hμ.2])⟩]
      rw [← h4, ← ofReal_integral_eq_lintegral_ofReal
        (h3.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc))
          (.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul zero_le_two] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two
        (integral_nonneg fun _ => sq_nonneg _))).1 h2
  · have h4 := H2 σ hσ T r₁ hr₁ r hr
    have h5 : ∫ r in μ..r₁, ∫ t in (T - 1)..(T + 2), f (1 / 2 + σ * (1 / 2 - r)) t =
        ∫ r in μ..r₁, ∫ t in (T - 1)..(T + 2), ‖G ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ ^ 2 :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le hr₁.1.le] at hr
        simp only [hfG (hside hσ ⟨hr.1, hr.2.trans hr₁.2⟩)]
    simp only [h5, hfG (hside hσ ⟨hr.1, hr.2.trans hr₁.2⟩), hfG (hside hσ ⟨hr₁.1.le, hr₁.2⟩)]
    exact h4
  · have h4 := H3 L hL T hT s hs
    have h5 : ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L), f s t =
        ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L), ‖G ⟨s, t⟩‖ ^ 2 :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le (by linarith [hμ.2])] at hr
        simp only [hfG hr]
    simp only [h5, hfG hs]
    exact h4

end FloerAnalysis.NearbyStrips
