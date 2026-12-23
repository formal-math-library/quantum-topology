/-
Paths of finite length, and limits of maps with bounded energy.
-/
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Paths of finite length

Maps of a rectangle with bounded energy may have a limit that is continuous only.  Still, this limit
has finite length on a dense set of lines.

## Main results

* `BoundedVariationOn.exists_cover`: small sets that cover a path of finite length.
* `eVariationOn_le_of_hasDerivAt`: the length of a path is bounded by its energy.
* `exists_boundedVariationOn_of_tendstoUniformlyOn`: lines on which the limit has finite length.
-/

open Filter MeasureTheory Set
open scoped ENNReal

/-- A path of finite length is covered by `n` parts with a diameter of order `1 / n`. -/
theorem BoundedVariationOn.exists_cover {V : Type*} [PseudoMetricSpace V] {f : ℝ → V} {s : Set ℝ}
    (hf : BoundedVariationOn f s) : ∃ D > 0, ∀ n : ℕ, 0 < n → ∃ i : ℝ → ℕ, (∀ t ∈ s, i t < n) ∧
      ∀ t ∈ s, ∀ t' ∈ s, i t = i t' → dist (f t) (f t') ≤ D / n := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨1, one_pos, fun n hn => ⟨fun _ => 0, by simp, by simp⟩⟩
  let φ := variationOnFromTo f s t₀
  set Λ := (eVariationOn f s).toReal
  have hφ (t) : |φ t| ≤ Λ := variationOnFromTo.abs_le_eVariationOn hf
  have hdist {t t' : ℝ} (ht : t ∈ s) (ht' : t' ∈ s) (htt : t ≤ t') :
      dist (f t) (f t') ≤ φ t' - φ t := by
    rw [variationOnFromTo.sub_right hf.locallyBoundedVariationOn ht₀ ht' ht,
      variationOnFromTo.eq_of_le _ _ htt]
    exact (hf.mono inter_subset_left).dist_le ⟨ht, left_mem_Icc.2 htt⟩ ⟨ht', right_mem_Icc.2 htt⟩
  have hΛ : 0 ≤ Λ := ENNReal.toReal_nonneg
  refine ⟨2 * Λ + 1, by positivity, fun n hn => ⟨fun t => ⌊(φ t + Λ) * n / (2 * Λ + 1)⌋₊,
    fun t ht => ?_, fun t ht t' ht' h => ?_⟩⟩
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 := abs_le.1 (hφ t)
    rw [Nat.floor_lt (div_nonneg (mul_nonneg (by linarith) hn'.le) (by linarith)),
      div_lt_iff₀ (by positivity), mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith) hn'
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h0 (t) : 0 ≤ (φ t + Λ) * n / (2 * Λ + 1) :=
      div_nonneg (mul_nonneg (by linarith [(abs_le.1 (hφ t)).1]) hn'.le) (by linarith)
    have h1 (t t') (h : ⌊(φ t + Λ) * n / (2 * Λ + 1)⌋₊ = ⌊(φ t' + Λ) * n / (2 * Λ + 1)⌋₊) :
        φ t - φ t' ≤ (2 * Λ + 1) / n := by
      have h2 := Nat.lt_floor_add_one ((φ t + Λ) * n / (2 * Λ + 1))
      have h3 := Nat.floor_le (h0 t')
      rw [h] at h2
      have h4 : (φ t + Λ) * n / (2 * Λ + 1) - (φ t' + Λ) * n / (2 * Λ + 1) ≤ 1 := by linarith
      rw [← sub_div, div_le_one (by positivity), ← sub_mul] at h4
      rw [le_div_iff₀ hn']
      linarith
    rcases le_total t t' with htt | htt
    · exact (hdist ht ht' htt).trans (h1 t' t h.symm)
    · rw [dist_comm]
      exact (hdist ht' ht htt).trans (h1 t t' h)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The length of a path is at most the length of the interval plus the energy. -/
theorem eVariationOn_le_of_hasDerivAt [CompleteSpace V] {f f' : ℝ → V} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    eVariationOn f (Icc a b) ≤
      ENNReal.ofReal (b - a) + ∫⁻ x in Icc a b, ENNReal.ofReal (‖f' x‖ ^ 2) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  have hi {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b)
      (hy : y ∈ Icc a b) : IntervalIntegrable g volume x y :=
    (hg.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hg : ContinuousOn (fun x => 1 + ‖f' x‖ ^ 2) (Icc a b) := by fun_prop
  let φ (x : ℝ) : ℝ := ∫ t in a..x, (1 + ‖f' t‖ ^ 2)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hφ {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      ‖f y - f x‖ ≤ φ y - φ x := by
    rw [intervalIntegral.integral_interval_sub_left (hi hg ha hy) (hi hg ha hx),
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f')
        (fun t ht => hf t (uIcc_subset_Icc hx hy ht))
        (hf'.mono (uIcc_subset_Icc hx hy)).intervalIntegrable]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans
      (intervalIntegral.integral_mono_on hxy (hi hf'.norm hx hy) (hi hg hx hy) fun t _ => ?_)
    nlinarith [sq_nonneg (‖f' t‖ - 1 / 2), sq_nonneg ‖f' t‖]
  have hmono : MonotoneOn φ (Icc a b) := fun x hx y hy hxy =>
    sub_nonneg.1 ((norm_nonneg _).trans (hφ hx hy hxy))
  calc eVariationOn f (Icc a b) ≤ eVariationOn φ (Icc a b) := by
        refine iSup_mono fun p => Finset.sum_le_sum fun i _ => ?_
        have h1 := hφ (p.2.2.2 i) (p.2.2.2 (i + 1)) (p.2.2.1 i.le_succ)
        rw [edist_eq_enorm_sub, edist_eq_enorm_sub, enorm_le_iff_norm_le]
        exact h1.trans (le_abs_self _)
    _ ≤ ENNReal.ofReal (φ b - φ a) := by
        simpa using (hmono.eVariationOn_eq ha (right_mem_Icc.2 hab)).le
    _ = _ := by
        have h0 : ContinuousOn (fun x => ‖f' x‖ ^ 2) (Icc a b) := by fun_prop
        have h1 : IntegrableOn (fun x => ‖f' x‖ ^ 2) (Icc a b) := h0.integrableOn_Icc
        have h2 : φ b - φ a = b - a + ∫ x in Icc a b, ‖f' x‖ ^ 2 := by
          simp only [φ]
          rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_add
            intervalIntegrable_const (hi h0 ha (right_mem_Icc.2 hab)),
            intervalIntegral.integral_const, smul_eq_mul, mul_one,
            intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
        rw [h2, ENNReal.ofReal_add (sub_nonneg.2 hab) (integral_nonneg fun x => by positivity),
          ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun x => by positivity)]

/-- **Lines of finite length**: a continuous map is the limit of maps of a rectangle with bounded
energy.  Then between any two lines there is one on which it has finite length. -/
theorem exists_boundedVariationOn_of_tendstoUniformlyOn [FiniteDimensional ℝ V] {α : Type*}
    {l : Filter α} [l.NeBot] {f : α → ℝ × ℝ → V} {g : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} {a b c d : ℝ}
    (hab : a < b) (hU : IsOpen U) (hQ : Icc a b ×ˢ Icc c d ⊆ U)
    (hf : ∀ᶠ k in l, ContDiffOn ℝ 1 (f k) U) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ᶠ k in l, ∫⁻ z in Icc a b ×ˢ Icc c d,
      ENNReal.ofReal (‖fderiv ℝ (f k) z (0, 1)‖ ^ 2) ≤ M)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hfg : TendstoUniformlyOn f g l (Icc a b ×ˢ Icc c d)) :
    ∃ t ∈ Icc a b, BoundedVariationOn (fun s => g (t, s)) (Icc c d) := by
  have := FiniteDimensional.complete ℝ V
  borelize V
  set B : ℝ≥0∞ := ENNReal.ofReal (d - c) + M / ENNReal.ofReal (b - a)
  -- the maps have bounded length on some lines
  have h1 : ∀ᶠ k in l, ∃ t, t ∈ Icc a b ∧ eVariationOn (fun s => f k (t, s)) (Icc c d) ≤ B := by
    filter_upwards [hf, hfM] with k hk hkM
    have h2 : Measurable fun z => ENNReal.ofReal (‖fderiv ℝ (f k) z (0, 1)‖ ^ 2) :=
      ((measurable_fderiv_apply_const ℝ (f k) (0, 1)).norm.pow_const 2).ennreal_ofReal
    obtain ⟨t, ht, h3⟩ := exists_le_setLAverage (μ := volume) (s := Icc a b)
      (f := fun t => ∫⁻ s in Icc c d, ENNReal.ofReal (‖fderiv ℝ (f k) (t, s) (0, 1)‖ ^ 2))
      (by simp [hab]) (by simp) h2.lintegral_prod_right'.aemeasurable
    refine ⟨t, ht, (eVariationOn_le_of_hasDerivAt (f' := fun s => fderiv ℝ (f k) (t, s) (0, 1))
      (fun s hs => ?_) ?_).trans (add_le_add_right (h3.trans ?_) _)⟩
    · exact ((hk.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds
        (hQ ⟨ht, hs⟩))).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk
          (hasDerivAt_id s))
    · exact ((hk.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).comp
        (by fun_prop) fun s hs => hQ ⟨ht, hs⟩
    · rw [setLAverage_eq, Real.volume_Icc, ← setLIntegral_prod _ h2.aemeasurable]
      exact ENNReal.div_le_div_right hkM _
  obtain ⟨T, hT⟩ := h1.choice
  -- their limit
  have hle := Ultrafilter.of_le l
  obtain ⟨t, ht, htT⟩ := isCompact_Icc.ultrafilter_le_nhds ((Ultrafilter.of l).map T)
    (le_principal_iff.2 (hle (hT.mono fun k hk => hk.1)))
  refine ⟨t, ht, fun htop => ?_⟩
  have h2 : B < eVariationOn (fun s => g (t, s)) (Icc c d) := by
    rw [htop]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.div_lt_top hM (by simp [hab])⟩
  have h3 := eVariationOn.lowerSemicontinuous_aux (F := fun k s => f k (T k, s))
    (p := (Ultrafilter.of l : Filter α)) (fun s hs => ?_) h2
  · obtain ⟨k, hk, hk'⟩ := (h3.and (hle hT)).exists
    exact hk.not_ge hk'.2
  · refine TendstoUniformlyOn.tendsto_comp (fun u hu => hle (hfg u hu)) (hg (t, s) ⟨ht, hs⟩)
      (tendsto_nhdsWithin_iff.2 ⟨?_, hle (hT.mono fun k hk => ⟨hk.1, hs⟩)⟩)
    exact Tendsto.prodMk_nhds htT tendsto_const_nhds

/-- **Lines of finite length** in the other direction. -/
theorem exists_boundedVariationOn_of_tendstoUniformlyOn_swap [FiniteDimensional ℝ V] {α : Type*}
    {l : Filter α} [l.NeBot] {f : α → ℝ × ℝ → V} {g : ℝ × ℝ → V} {U : Set (ℝ × ℝ)} {a b c d : ℝ}
    (hab : a < b) (hU : IsOpen U) (hQ : Icc c d ×ˢ Icc a b ⊆ U)
    (hf : ∀ᶠ k in l, ContDiffOn ℝ 1 (f k) U) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfM : ∀ᶠ k in l, ∫⁻ z in Icc c d ×ˢ Icc a b,
      ENNReal.ofReal (‖fderiv ℝ (f k) z (1, 0)‖ ^ 2) ≤ M)
    (hg : ContinuousOn g (Icc c d ×ˢ Icc a b))
    (hfg : TendstoUniformlyOn f g l (Icc c d ×ˢ Icc a b)) :
    ∃ t ∈ Icc a b, BoundedVariationOn (fun s => g (s, t)) (Icc c d) := by
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have h1 : Icc a b ×ˢ Icc c d = e ⁻¹' (Icc c d ×ˢ Icc a b) := (preimage_swap_prod _ _).symm
  have h2 : ∀ᶠ k in l, ContDiffOn ℝ 1 (f k ∘ e) (e ⁻¹' U) := by
    filter_upwards [hf] with k hk using hk.comp e.contDiff.contDiffOn (mapsTo_preimage e U)
  refine exists_boundedVariationOn_of_tendstoUniformlyOn (f := fun k => f k ∘ e) (g := g ∘ e)
    hab (hU.preimage e.continuous) (h1 ▸ preimage_mono hQ) h2 hM ?_ ?_ ?_
  · filter_upwards [hf, hfM] with k hk hkM
    have h3 (F : ℝ × ℝ → ℝ≥0∞) : ∫⁻ z in e ⁻¹' (Icc c d ×ˢ Icc a b), F (e z) =
        ∫⁻ z in Icc c d ×ˢ Icc a b, F z :=
      Measure.measurePreserving_swap.setLIntegral_comp_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding F _
    refine le_trans (le_of_eq ?_) hkM
    rw [h1, ← h3]
    refine setLIntegral_congr_fun ((measurableSet_Icc.prod measurableSet_Icc).preimage
      measurable_swap) fun z hz => ?_
    have h4 := ((hk.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hQ hz))
      ).hasFDerivAt.comp z e.hasFDerivAt
    rw [h4.fderiv]
    rfl
  · rw [h1]
    exact hg.comp e.continuous.continuousOn (mapsTo_preimage e _)
  · rw [h1]
    exact hfg.comp e
