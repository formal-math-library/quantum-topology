/-
Measures on spaces in which most of a compact space is embedded.
-/
import Canon.Lemmas.BareCurves.AreaLimit.Pushed
import Canon.Lemmas.BareCurves.AreaLimit.Riesz
import Mathlib.Topology.PartitionOfUnity

/-!
# Measures on spaces in which most of a compact space is embedded

## Main definition

* `BareCurves.IsEmbeddedOff`: the compact space `S` is embedded in the spaces `T i` off each
  neighbourhood of `P`.

## Main results

* `BareCurves.IsEmbeddedOff.exists_tendsto`: convergence of the integrals of the functions that
  vanish near `P` is a local question.
* `BareCurves.IsEmbeddedOff.exists_measure`: the limit is a measure on `S`.
* `BareCurves.IsEmbeddedOff.tendsto_integral`: if no mass is lost, all integrals converge.
-/

open Filter Function MeasureTheory Set Topology

namespace BareCurves

/-- Bounded families of numbers that differ little converge. -/
theorem exists_tendsto_of_forall_exists {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (h : ∀ ε > 0, ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, |a i - a j| ≤ ε) : ∃ c, Tendsto a l (𝓝 c) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨0, tendsto_bot⟩
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨s, hs, hs'⟩ := h (ε / 2) (half_pos hε)
  refine ⟨a '' s, image_mem_map hs, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  exact (hs' i hi j hj).trans_lt (half_lt_self hε)

variable {S : Type*} [TopologicalSpace S] {ι : Type*} {T : ι → Type*} [∀ i, TopologicalSpace (T i)]
  [∀ i, MeasurableSpace (T i)] {m : ∀ i, Measure (T i)} {ψ : ∀ i, S → T i} {P : Set S} {A : ℝ}
  {l : Filter ι} {f g : S → ℝ}

/-- The measures `m i` on the spaces `T i` have at most the mass `A`, and the maps `ψ i` are open
embeddings of `S` off each neighbourhood of `P`. -/
structure IsEmbeddedOff (m : ∀ i, Measure (T i)) (ψ : ∀ i, S → T i) (P : Set S) (A : ℝ)
    (l : Filter ι) : Prop where
  eventually_measure_le : ∀ᶠ i in l, IsFiniteMeasure (m i) ∧ (m i).real univ ≤ A
  eventually_isOpenEmbedding : ∀ W, IsOpen W → P ⊆ W →
    ∀ᶠ i in l, ∃ O : Set S, Wᶜ ⊆ O ∧ IsOpenEmbedding fun p : O => ψ i p

namespace IsEmbeddedOff

variable (h : IsEmbeddedOff m ψ P A l)
include h

theorem eventually_injOn {K : Set S} (hK : IsClosed K) (hKP : K ⊆ Pᶜ) :
    ∀ᶠ i in l, InjOn (ψ i) K := by
  filter_upwards [h.eventually_isOpenEmbedding Kᶜ hK.isOpen_compl (subset_compl_comm.1 hKP)]
    with i hi
  obtain ⟨O, hO, hψ⟩ := hi
  rw [compl_compl] at hO
  exact fun a ha b hb hab =>
    congrArg Subtype.val (hψ.injective (a₁ := ⟨a, hO ha⟩) (a₂ := ⟨b, hO hb⟩) hab)

variable [CompactSpace S] [∀ i, CompactSpace (T i)] [∀ i, T2Space (T i)] [∀ i, BorelSpace (T i)]

omit [∀ i, CompactSpace (T i)] [∀ i, BorelSpace (T i)] in
theorem eventually_isClosed_image {W : Set S} (hW : IsOpen W) (hPW : P ⊆ W) :
    ∀ᶠ i in l, IsClosed (ψ i '' Wᶜ) := by
  filter_upwards [h.eventually_isOpenEmbedding W hW hPW] with i hi
  obtain ⟨O, hO, hψ⟩ := hi
  exact (hW.isClosed_compl.isCompact.image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.2 hψ.continuous).mono hO)).isClosed

theorem eventually_integrable (hf : Continuous f) (hfP : tsupport f ⊆ Pᶜ) :
    ∀ᶠ i in l, Integrable (pushed (ψ i) f) (m i) := by
  filter_upwards [h.eventually_measure_le, h.eventually_isOpenEmbedding _
    (isClosed_tsupport f).isOpen_compl (subset_compl_comm.1 hfP)] with i hi hi'
  obtain ⟨O, hO, hψ⟩ := hi'
  rw [compl_compl] at hO
  have := hi.1
  exact (continuous_pushed hψ hf hO).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The integrals are additive. -/
theorem eventually_integral_add (hf : Continuous f) (hg : Continuous g) (hfP : tsupport f ⊆ Pᶜ)
    (hgP : tsupport g ⊆ Pᶜ) : ∀ᶠ i in l, ∫ x, pushed (ψ i) (f + g) x ∂(m i) =
      ∫ x, pushed (ψ i) f x ∂(m i) + ∫ x, pushed (ψ i) g x ∂(m i) := by
  filter_upwards [h.eventually_integrable hf hfP, h.eventually_integrable hg hgP,
    h.eventually_injOn ((isClosed_tsupport f).union (isClosed_tsupport g)) (union_subset hfP hgP)]
    with i h1 h2 h3
  rw [← integral_add h1 h2]
  refine congrArg _ (funext fun x => ?_)
  have hf := (subset_tsupport f).trans (subset_union_left (t := tsupport g))
  have hg := (subset_tsupport g).trans (subset_union_right (s := tsupport f))
  have hfg : support (f + g) ⊆ tsupport f ∪ tsupport g :=
    (support_add f g).trans (union_subset hf hg)
  obtain h4 | ⟨p, h4⟩ := pushed_eq h3 x
  · rw [h4 _ hf, h4 _ hg, h4 _ hfg, add_zero]
  · rw [h4 _ hf, h4 _ hg, h4 _ hfg, Pi.add_apply]

omit [CompactSpace S] [∀ i, CompactSpace (T i)] [∀ i, T2Space (T i)] [∀ i, BorelSpace (T i)] in
/-- The integrals are homogeneous. -/
theorem eventually_integral_smul (hfP : tsupport f ⊆ Pᶜ) (c : ℝ) :
    ∀ᶠ i in l, ∫ x, pushed (ψ i) (c • f) x ∂(m i) = c * ∫ x, pushed (ψ i) f x ∂(m i) := by
  filter_upwards [h.eventually_injOn (isClosed_tsupport f) hfP] with i h3
  rw [← integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  have hcf := (support_const_smul_subset c f).trans (subset_tsupport f)
  obtain h4 | ⟨p, h4⟩ := pushed_eq h3 x
  · rw [h4 _ (subset_tsupport f), h4 _ hcf, mul_zero]
  · rw [h4 _ (subset_tsupport f), h4 _ hcf, Pi.smul_apply, smul_eq_mul]

/-- The integrals are continuous. -/
theorem eventually_abs_integral_sub_le (hf : Continuous f) (hg : Continuous g)
    (hfP : tsupport f ⊆ Pᶜ) (hgP : tsupport g ⊆ Pᶜ) {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ p, |f p - g p| ≤ ε) :
    ∀ᶠ i in l, |∫ x, pushed (ψ i) f x ∂(m i) - ∫ x, pushed (ψ i) g x ∂(m i)| ≤ ε * A := by
  filter_upwards [h.eventually_integrable hf hfP, h.eventually_integrable hg hgP,
    h.eventually_injOn ((isClosed_tsupport f).union (isClosed_tsupport g)) (union_subset hfP hgP),
    h.eventually_measure_le] with i h1 h2 h3 h5
  have := h5.1
  rw [← integral_sub h1 h2]
  refine (norm_integral_le_of_norm_le_const (f := fun x => pushed (ψ i) f x - pushed (ψ i) g x)
    (C := ε) (.of_forall fun x => ?_)).trans (mul_le_mul_of_nonneg_left h5.2 hε)
  have hf := (subset_tsupport f).trans (subset_union_left (t := tsupport g))
  have hg := (subset_tsupport g).trans (subset_union_right (s := tsupport f))
  obtain h4 | ⟨p, h4⟩ := pushed_eq h3 x
  · rwa [h4 _ hf, h4 _ hg, sub_zero, norm_zero]
  · rw [h4 _ hf, h4 _ hg]
    exact hfg p

variable [T2Space S]

/-- **Convergence is a local question.** -/
theorem exists_tendsto (hl : ∀ p ∉ P, ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ f, Continuous f → tsupport f ⊆ U →
      ∃ c, Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 c))
    (hP : IsClosed P) (hf : Continuous f) (hfP : tsupport f ⊆ Pᶜ) :
    ∃ c, Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 c) := by
  choose! U hU hpU hUf using hl
  obtain ⟨t, ht⟩ := (isClosed_tsupport f).isCompact.elim_finite_subcover
    (fun p : ↥Pᶜ => U p ∩ Pᶜ) (fun p => (hU p p.2).inter hP.isOpen_compl) fun p hp =>
      mem_iUnion.2 ⟨⟨p, hfP hp⟩, hpU p (hfP hp), hfP hp⟩
  obtain ⟨k, hk, hk1, -, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun j => U (t.equivFin.symm j) ∩ Pᶜ)
    (fun j => (hU _ (t.equivFin.symm j).1.2).inter hP.isOpen_compl) (isClosed_tsupport f).isCompact
    fun p hp => by
      obtain ⟨q, hq, hqp⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion.2 ⟨t.equivFin ⟨q, hq⟩, by simpa using hqp⟩
  have h1 : f = ∑ j, k j * f := by
    rw [← Finset.sum_mul]
    funext p
    by_cases hp : p ∈ tsupport f
    · rw [Pi.mul_apply, hk1 hp, Pi.one_apply, one_mul]
    · rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hp, mul_zero]
  suffices h2 : Continuous f ∧ tsupport f ⊆ Pᶜ ∧
      ∃ c, Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 c) from h2.2.2
  rw [h1]
  refine Finset.sum_induction (fun j => ⇑(k j) * f) (fun f => Continuous f ∧ tsupport f ⊆ Pᶜ ∧
    ∃ c, Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 c)) ?_ ?_ fun j _ => ?_
  · rintro f g ⟨hf, hfP, c, hc⟩ ⟨hg, hgP, d, hd⟩
    refine ⟨hf.add hg, (tsupport_add f g).trans (union_subset hfP hgP), c + d,
      (hc.add hd).congr' ?_⟩
    filter_upwards [h.eventually_integral_add hf hg hfP hgP] with i hi
    exact hi.symm
  · refine ⟨continuous_zero, by simp [tsupport], 0, tendsto_const_nhds.congr fun i => ?_⟩
    exact (integral_eq_zero_of_ae (.of_forall fun x => pushed_eq_zero (by simp))).symm
  · have h2 := tsupport_mul_subset_left (f := k j) (g := f)
    exact ⟨(k j).continuous.mul hf, h2.trans ((hk j).trans inter_subset_right),
      hUf _ (t.equivFin.symm j).1.2 _ ((k j).continuous.mul hf)
        (h2.trans ((hk j).trans inter_subset_left))⟩

variable [MeasurableSpace S] [BorelSpace S] {μ : Measure S}

/-- **The limit is a measure.** -/
theorem exists_measure [l.NeBot] (hP : IsClosed P)
    (hl : ∀ f, Continuous f → tsupport f ⊆ Pᶜ →
      ∃ c, Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 c)) :
    ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ P = 0 ∧ ∀ f, Continuous f → tsupport f ⊆ Pᶜ →
      Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 (∫ p, f p ∂μ)) := by
  choose! c hc using hl
  obtain ⟨μ, h1, h2, h3⟩ : ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ P = 0 ∧
      ∀ f, Continuous f → tsupport f ⊆ Pᶜ → ∫ p, f p ∂μ = c f := by
    refine exists_measure_integral_eq_of_tsupport hP (A := A) (fun f g hf hg hfP hgP => ?_)
      (fun r f hf hfP => ?_) (fun f hf hfP h0 => ?_) fun f hf hfP h0 => ?_
    · exact tendsto_nhds_unique_of_eventuallyEq (hc _ (hf.add hg)
        ((tsupport_add f g).trans (union_subset hfP hgP))) ((hc f hf hfP).add (hc g hg hgP))
          (h.eventually_integral_add hf hg hfP hgP)
    · exact tendsto_nhds_unique_of_eventuallyEq (hc _ (hf.const_smul r)
        ((closure_mono (support_const_smul_subset r f)).trans hfP)) ((hc f hf hfP).const_mul r)
          (h.eventually_integral_smul hfP r)
    · exact ge_of_tendsto' (hc f hf hfP) fun i => integral_nonneg fun x =>
        pushed_mem (s := Ici (0 : ℝ)) (by simp) h0 x
    · refine le_of_tendsto (hc f hf hfP) ?_
      filter_upwards [h.eventually_integrable hf hfP, h.eventually_measure_le] with i hi hi'
      have := hi'.1
      exact (integral_mono hi (integrable_const (1 : ℝ)) fun x =>
        pushed_mem (s := Iic (1 : ℝ)) (by simp) h0 x).trans (by simpa using hi'.2)
  exact ⟨μ, h1, h2, fun f hf hfP => h3 f hf hfP ▸ hc f hf hfP⟩

/-- **The limit has no atoms** if no mass is lost. -/
theorem measure_singleton_eq_zero [l.NeBot] [IsFiniteMeasure μ] (hP : IsClosed P)
    (hμ : ∀ f, Continuous f → tsupport f ⊆ Pᶜ →
      Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 (∫ p, f p ∂μ))) {p : S} (hp : p ∉ P)
    (hl : ∀ ε > 0, ∃ W, IsOpen W ∧ insert p P ⊆ W ∧ ∀ᶠ i in l, (m i).real (ψ i '' Wᶜ)ᶜ ≤ ε) :
    μ {p} = 0 := by
  refine (measureReal_eq_zero_iff).1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    measureReal_nonneg)
  rw [zero_add]
  obtain ⟨W, hW, hPW, hWl⟩ := hl ε hε
  obtain ⟨χ, hχ, hχ1, hχ'⟩ := exists_tsupport_one_of_isOpen_isClosed (hW.inter hP.isOpen_compl)
    isClosed_closure.isCompact isClosed_singleton
      (singleton_subset_iff.2 ⟨hPW (mem_insert p P), hp⟩)
  have h1 : μ.real {p} ≤ ∫ q, χ q ∂μ := by
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (.of_forall fun q => (hχ' q).1)
      (χ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) 1
    rw [one_mul] at h2
    exact (measureReal_mono (s₂ := {q | 1 ≤ χ q}) (singleton_subset_iff.2 (hχ1 rfl).ge)).trans h2
  refine h1.trans (le_of_tendsto (hμ χ χ.continuous (hχ.trans inter_subset_right)) ?_)
  have hW' := h.eventually_isClosed_image hW ((subset_insert p P).trans hPW)
  filter_upwards [hWl, h.eventually_measure_le, hW', h.eventually_integrable χ.continuous
    (hχ.trans inter_subset_right),
    h.eventually_injOn (hW.isClosed_compl.union (isClosed_tsupport χ))
      (union_subset (compl_subset_compl.2 ((subset_insert p P).trans hPW))
        (hχ.trans inter_subset_right))] with i hi hi' h1 h2 h3
  have := hi'.1
  have h4 : ∀ x, pushed (ψ i) χ x ≤ (ψ i '' Wᶜ)ᶜ.indicator 1 x := fun x => by
    by_cases hx : x ∈ ψ i '' Wᶜ
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [indicator_of_notMem (not_not.2 (mem_image_of_mem _ hq)),
        pushed_apply h3 ((subset_tsupport χ).trans subset_union_right) (.inl hq)]
      exact (image_eq_zero_of_notMem_tsupport fun h5 => hq (hχ h5).1).le
    · rw [indicator_of_mem hx]
      exact pushed_mem (s := Iic (1 : ℝ)) (by simp) (fun q => (hχ' q).2) x
  exact (integral_mono h2 ((integrable_const (1 : ℝ)).indicator h1.measurableSet.compl) h4).trans
    ((integral_indicator_one h1.measurableSet.compl).trans_le hi)

/-- **All integrals converge** if no mass is lost. -/
theorem tendsto_integral [IsFiniteMeasure μ] [μ.OuterRegular] (hP : IsClosed P) (hμP : μ P = 0)
    (hμ : ∀ f, Continuous f → tsupport f ⊆ Pᶜ →
      Tendsto (fun i => ∫ x, pushed (ψ i) f x ∂(m i)) l (𝓝 (∫ p, f p ∂μ)))
    (hl : ∀ ε > 0, ∃ W, IsOpen W ∧ P ⊆ W ∧ ∀ᶠ i in l, (m i).real (ψ i '' Wᶜ)ᶜ ≤ ε)
    {F : ∀ i, T i → ℝ} {B : ℝ} (hB : 0 ≤ B) (hFm : ∀ i, Measurable (F i)) (hF : ∀ i x, |F i x| ≤ B)
    (hg : ∀ p, |g p| ≤ B) (hgP : ContinuousOn g Pᶜ)
    (hFg : ∀ O, IsOpen O → P ⊆ O → ∀ ε > 0, ∀ᶠ i in l, ∀ p ∉ O, |F i (ψ i p) - g p| ≤ ε) :
    Tendsto (fun i => ∫ x, F i x ∂(m i)) l (𝓝 (∫ p, g p ∂μ)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * (|A| + 3 * B + 1) < ε := by
    refine ⟨ε / (|A| + 3 * B + 2), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨W', hPW', hW', hμW'⟩ := P.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal δ)
    (by rw [hμP]; exact ENNReal.ofReal_pos.2 hδ)
  obtain ⟨W, hW, hPW, hWl⟩ := hl δ hδ
  obtain ⟨χ, hχ, hχ1, hχ'⟩ := exists_tsupport_one_of_isOpen_isClosed hP.isOpen_compl
    isClosed_closure.isCompact (hW.inter hW').isClosed_compl
      (compl_subset_compl.2 (subset_inter hPW hPW'))
  have hχg : tsupport (⇑χ * g) ⊆ Pᶜ := tsupport_mul_subset_left.trans hχ
  have hc : Continuous (⇑χ * g) := continuous_of_tsupport fun p hp => χ.continuous.continuousAt.mul
    (hgP.continuousAt (hP.isOpen_compl.mem_nhds (hχg hp)))
  have hχg' : ∀ p, |(⇑χ * g) p| ≤ B := fun p => by
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hχ' p).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ' p).2).trans (hg p)
  -- the measure of the neighbourhood of `P`
  have h1 : |∫ p, (⇑χ * g) p ∂μ - ∫ p, g p ∂μ| ≤ B * δ := by
    have hgm := hgP.aestronglyMeasurable hP.measurableSet.compl (μ := μ)
    rw [Measure.restrict_eq_self_of_ae_mem (s := Pᶜ) (measure_eq_zero_iff_ae_notMem.1 hμP)] at hgm
    rw [← integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_bound hgm B (.of_forall hg))]
    have hW'' : Integrable (W'.indicator fun _ => B) μ :=
      (integrable_const B).indicator hW'.measurableSet
    refine (norm_integral_le_of_norm_le (f := fun p => (⇑χ * g) p - g p) hW''
      (.of_forall fun p => ?_)).trans ?_
    · by_cases hp : p ∈ W ∩ W'
      · rw [indicator_of_mem hp.2, Pi.mul_apply, ← sub_one_mul, norm_mul, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [(hχ' p).2])]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hχ' p).1])).trans (hg p)
      · rw [Pi.mul_apply, hχ1 hp, Pi.one_apply, one_mul, sub_self, norm_zero]
        exact indicator_nonneg (fun _ _ => hB) p
    · rw [integral_indicator_const _ hW'.measurableSet, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ.le hμW'.le) hB
  have h2 := Metric.tendsto_nhds.1 (hμ _ hc hχg) δ hδ
  filter_upwards [h2, hWl, h.eventually_measure_le, h.eventually_integrable hc hχg,
    hFg _ (hW.inter hW') (subset_inter hPW hPW') δ hδ,
    h.eventually_isClosed_image (hW.inter hW') (subset_inter hPW hPW'),
    h.eventually_injOn ((hW.inter hW').isClosed_compl.union (isClosed_tsupport (⇑χ * g)))
      (union_subset (compl_subset_compl.2 (subset_inter hPW hPW')) hχg)]
    with i h2 h3 h4 h5 h6 h7 h8
  have := h4.1
  set Z := (ψ i '' (W ∩ W')ᶜ)ᶜ
  have h9 : ∀ x, ‖F i x - pushed (ψ i) (⇑χ * g) x‖ ≤ δ + Z.indicator (fun _ => 2 * B) x := by
    intro x
    by_cases hx : x ∈ ψ i '' (W ∩ W')ᶜ
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [indicator_of_notMem (not_not.2 (mem_image_of_mem _ hq)), add_zero,
        pushed_apply h8 ((subset_tsupport _).trans subset_union_right) (.inl hq), Pi.mul_apply,
        hχ1 hq, Pi.one_apply, one_mul]
      exact h6 q hq
    · rw [indicator_of_mem hx]
      have h10 := pushed_mem (ψ := ψ i) (s := Icc (-B) B) (by simpa using hB)
        (fun q => abs_le.1 (hχg' q)) x
      have h11 := abs_le.1 (hF i x)
      exact abs_le.2 ⟨by linarith [h10.2, h11.1], by linarith [h10.1, h11.2]⟩
  have h10 : |∫ x, F i x ∂(m i) - ∫ x, pushed (ψ i) (⇑χ * g) x ∂(m i)| ≤ δ * |A| + 2 * B * δ := by
    have hFi : Integrable (F i) (m i) :=
      .of_bound (hFm i).aestronglyMeasurable B (.of_forall (hF i))
    have hZ : Integrable (Z.indicator fun _ => 2 * B) (m i) :=
      (integrable_const _).indicator h7.measurableSet.compl
    rw [← integral_sub hFi h5]
    refine (norm_integral_le_of_norm_le ((integrable_const δ).add hZ) (.of_forall h9)).trans ?_
    rw [integral_add' (integrable_const δ) hZ, integral_const, smul_eq_mul, mul_comm,
      integral_indicator_const _ h7.measurableSet.compl, smul_eq_mul, mul_comm (Measure.real _ _)]
    refine add_le_add (mul_le_mul_of_nonneg_left (h4.2.trans (le_abs_self A)) hδ.le)
      (mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans h3) (by positivity))
    exact compl_subset_compl.2 (image_mono (compl_subset_compl.2 inter_subset_left))
  have h11 := abs_le.1 h1
  have h12 := abs_le.1 h10
  have h13 := abs_lt.1 h2
  exact (abs_lt.2 ⟨by linarith [h11.1, h12.1, h13.1], by linarith [h11.2, h12.2, h13.2]⟩)

end IsEmbeddedOff

end BareCurves
