/-
Limits of branched covers of the sphere are degenerations of their total spaces.
-/
import Canon.Lemmas.BareCurves.CoverLimit

/-!
# From limits of covers to degenerations of surfaces

Where branched covers of the sphere are equal to their limit, so are their total spaces.  The rest
of the sphere lies in open sets of small mass with at most two ends, and the components of their
preimages are the parts of the total spaces that disappear in the limit.

## Main results

* `BareCurves.IsScaling.exists_measure_le`: small sets of the limit have small mass.
* `BareCurves.IsCoverLimit.eventually_injOn`: the covers and their limit in all scales together.
* `BareCurves.IsCoverLimit.isDegeneration`: the degeneration.
-/

open Filter MeasureTheory Metric Set Topology
open scoped Manifold

noncomputable section

namespace BareCurves

variable {α : Type*} {l : Filter α} {Z : α → Finset ℂ} {m : ℕ} {s : Fin m → Fin m}
  {c : Fin m → α → ℂ} {r : Fin m → α → ℝ} {E : Fin m → Finset (OnePoint ℂ)}

/-- In a scale, annuli without ends have small mass. -/
theorem IsScaling.eventually_measure_le (hs : IsScaling l Z s c r E) {i : Fin m} {v₀ : ℂ} {δ ρ : ℝ}
    (h : ∀ v : ℂ, δ / 4 ≤ ‖v - v₀‖ → ‖v - v₀‖ ≤ 4 * ρ → (v : OnePoint ℂ) ∉ E i) :
    ∀ᶠ a in l, ∀ ħ ν, IsResolved ħ (Z a) ν →
      ν {w | ∃ v, δ < ‖v - v₀‖ ∧ ‖v - v₀‖ < ρ ∧ w = c i a + r i a * v} ≤ ENNReal.ofReal ħ := by
  have hK : IsCompactOff (E i) ((fun v => ‖v - v₀‖) ⁻¹' Icc (δ / 4) (4 * ρ)) :=
    ⟨(isCompact_closedBall v₀ (4 * ρ)).of_isClosed_subset (isClosed_Icc.preimage (by fun_prop))
      fun v hv => mem_closedBall_iff_norm.2 hv.2, fun v hv => h v hv.1 hv.2⟩
  filter_upwards [hs.eventually_notMem i _ hK, hs.eventually_conj] with a h1 h2 ħ ν hν
  have hr := (h2 i).1
  have h3 (v : ℂ) : ‖c i a + r i a * v - (c i a + r i a * v₀)‖ = r i a * ‖v - v₀‖ := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine (measure_mono ?_).trans (hν (c i a + r i a * v₀) (r i a * δ) (r i a * ρ) fun z hz => ?_)
  · rintro _ ⟨v, h4, h5, rfl⟩
    simp only [mem_ofPred_eq, h3]
    exact ⟨by gcongr, by gcongr⟩
  · obtain ⟨v, rfl⟩ : ∃ v, c i a + r i a * v = z := ⟨(z - c i a) / r i a, by
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]⟩
    rw [h3]
    by_contra! h4
    exact h1 v ⟨(lt_of_mul_lt_mul_left (by linarith) hr.le).le,
      (lt_of_mul_lt_mul_left (by linarith) hr.le).le⟩ hz

/-- In a scale, compact sets near a point have small mass. -/
theorem IsScaling.exists_measure_le (hs : IsScaling l Z s c r E) (i : Fin m) (e : OnePoint ℂ) :
    ∃ U ∈ 𝓝 e, ∀ K, IsCompactOff (E i) K → (∀ v ∈ K, (v : OnePoint ℂ) ∈ U) →
      ∀ᶠ a in l, ∀ ħ ν, IsResolved ħ (Z a) ν →
        ν ((fun v => c i a + r i a * v) '' K) ≤ ENNReal.ofReal ħ := by
  have hfin : {v : ℂ | (v : OnePoint ℂ) ∈ E i}.Finite :=
    (E i).finite_toSet.preimage OnePoint.coe_injective.injOn
  suffices h : ∃ T ∈ comap ((↑) : ℂ → OnePoint ℂ) (𝓝 e), ∀ K ⊆ T, IsCompactOff (E i) K →
      ∃ (v₀ : ℂ) (δ ρ : ℝ), (∀ v ∈ K, δ < ‖v - v₀‖ ∧ ‖v - v₀‖ < ρ) ∧ ∀ v : ℂ, δ / 4 ≤ ‖v - v₀‖ →
        ‖v - v₀‖ ≤ 4 * ρ → (v : OnePoint ℂ) ∉ E i by
    obtain ⟨T, ⟨U, hU, hUT⟩, h⟩ := h
    refine ⟨U, hU, fun K hK hKU => ?_⟩
    obtain ⟨v₀, δ, ρ, h1, h2⟩ := h K (subset_trans hKU hUT) hK
    filter_upwards [hs.eventually_measure_le h2] with a h3 ħ ν hν
    refine (measure_mono ?_).trans (h3 ħ ν hν)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, (h1 v hv).1, (h1 v hv).2, rfl⟩
  induction e using OnePoint.rec with
  | infty =>
    obtain ⟨R, hR, hRE⟩ := hfin.isBounded.exists_pos_norm_lt
    refine ⟨{v | 4 * R < ‖v‖}, ?_, fun K hKR hK => ?_⟩
    · rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
      exact tendsto_norm_cobounded_atTop.eventually_gt_atTop _
    obtain ⟨ρ, -, hρ⟩ := hK.1.isBounded.exists_pos_norm_lt
    refine ⟨0, 4 * R, ρ, fun v hv => ?_, fun v hv _ h => ?_⟩
    · rw [sub_zero]
      exact ⟨hKR hv, hρ v hv⟩
    · rw [sub_zero] at hv
      linarith [hRE v h]
  | coe v₀ =>
    obtain ⟨ε, hε, hεE⟩ := Metric.mem_nhds_iff.1 ((hfin.subset (sdiff_subset (t := {v₀}))
      ).isClosed.isOpen_compl.mem_nhds (by simp : v₀ ∉ _))
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap]
    refine ⟨ball v₀ (ε / 8), ball_mem_nhds _ (by positivity), fun K hKε hK => ?_⟩
    obtain ⟨δ, hδK, hδ⟩ : ∃ δ : ℝ, (∀ v ∈ K, δ < ‖v - v₀‖) ∧
        ((v₀ : OnePoint ℂ) ∈ E i → 0 < δ) := by
      by_cases h : (v₀ : OnePoint ℂ) ∈ E i
      · obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1
          (hK.1.isClosed.isOpen_compl.mem_nhds fun h1 => hK.2 v₀ h1 h)
        refine ⟨δ / 2, fun v hv => (half_lt_self hδ).trans_le (not_lt.1 fun h2 => ?_),
          fun _ => half_pos hδ⟩
        exact h1 (mem_ball_iff_norm.2 h2) hv
      · exact ⟨-1, fun v _ => neg_one_lt_zero.trans_le (norm_nonneg _), fun h1 => absurd h1 h⟩
    refine ⟨v₀, δ, ε / 8, fun v hv => ⟨hδK v hv, mem_ball_iff_norm.1 (hKε hv)⟩,
      fun v hv hv' h => ?_⟩
    refine hεE (mem_ball_iff_norm.2 (by linarith)) ⟨h, ?_⟩
    rintro rfl
    rw [sub_self, norm_zero] at hv
    linarith [hδ h]

variable {D : α → Type*} [∀ a, TopologicalSpace (D a)] [∀ a, ChartedSpace ℂ (D a)]
  {τ : ∀ a, D a → D a} {f : ∀ a, D a → ℂ} {P : ∀ a, Finset (D a)} {d : ℕ} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {σ : Y → Y} {Q : Finset Y} {ψ : ∀ a, Y → D a}
  {t : Y → Fin m} {φ : Y → ℂ}

/-- Over compact parts in all scales the covers are equal to their limit. -/
theorem IsCoverLimit.eventually_injOn (hs : IsScaling l Z s c r E)
    (H : IsCoverLimit l τ σ Q f P d c r E t φ ψ) {K : Fin m → Set ℂ}
    (hK : ∀ i, IsCompactOff (E i) (K i)) :
    ∀ᶠ a in l, InjOn (ψ a) {y | y ∉ Q ∧ φ y ∈ K (t y)} ∧
      (∀ y ∉ Q, φ y ∈ K (t y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ a) y ∧ ψ a (σ y) = τ a (ψ a y) ∧
        ψ a y ∉ P a ∧ f a (ψ a y) = c (t y) a + r (t y) a * φ y) ∧
      ∀ i, ∀ x ∉ P a, ∀ v ∈ K i, f a x = c i a + r i a * v →
        ∃ y ∉ Q, t y = i ∧ φ y = v ∧ ψ a y = x := by
  choose O hO hKO hψ using fun i => H.eventually_embedding i (K i) (hK i)
  have h1 : ∀ᶠ a in l, ∀ i j, i ≠ j → ∀ v ∈ K i, ∀ v' ∈ K j,
      c i a + r i a * v ≠ c j a + r j a * v' := by
    simp only [eventually_all]
    exact fun i j hij => hs.eventually_ne i j _ _ hij (hK i) (hK j)
  filter_upwards [eventually_all.2 hψ, h1] with a h2 h3
  have h4 (y) (hy : y ∉ Q) (hyK : φ y ∈ K (t y)) := (h2 (t y)).2.1 y (hKO _ ⟨hy, rfl, hyK⟩)
  refine ⟨fun y hy y' hy' h => ?_, h4, fun i => (h2 i).2.2⟩
  have htt : t y = t y' := by
    by_contra htt
    exact h3 _ _ htt _ hy.2 _ hy'.2 (by
      rw [← (h4 y hy.1 hy.2).2.2.2, ← (h4 y' hy'.1 hy'.2).2.2.2, h])
  exact (h2 (t y)).1 (hKO _ ⟨hy.1, rfl, hy.2⟩) (hKO _ ⟨hy'.1, htt.symm, htt ▸ hy'.2⟩) h

/-- Closed sets without points of `Q` lie over compact sets. -/
theorem IsCoverLimit.exists_isCompactOff [CompactSpace Y]
    (H : IsCoverLimit l τ σ Q f P d c r E t φ ψ) {C : Set Y} (hC : IsClosed C)
    (hCQ : ∀ y ∈ C, y ∉ Q) :
    ∃ K : Fin m → Set ℂ, (∀ i, IsCompactOff (E i) (K i)) ∧ ∀ y ∈ C, φ y ∈ interior (K (t y)) := by
  have h (i) : ∃ K, IsCompact K ∧ φ '' (C ∩ t ⁻¹' {i}) ⊆ interior K ∧
      K ⊆ {v | (v : OnePoint ℂ) ∉ E i} := by
    refine exists_compact_between ?_ ?_ ?_
    · exact (hC.inter (H.isLocallyConstant.isClosed_fiber i)).isCompact.image_of_continuousOn
        fun y hy => (H.continuousAt y (hCQ y hy.1)).1.continuousWithinAt
    · exact ((E i).finite_toSet.isClosed.preimage OnePoint.continuous_coe).isOpen_compl
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.2 ▸ (H.continuousAt y (hCQ y hy.1)).2
  choose K hK hCK hKE using h
  exact ⟨K, fun i => ⟨hK i, hKE i⟩, fun y hy => hCK _ (mem_image_of_mem φ ⟨hy, rfl⟩)⟩

variable [∀ a, RiemannSurface (D a)] [∀ a, CompactSpace (D a)] [CompactSpace Y] [T1Space Y]

/-- **A limit of covers is a degeneration of the surfaces.** -/
theorem IsCoverLimit.isDegeneration (hs : IsScaling l Z s c r E)
    (hf : ∀ a, IsBranchedCover (f a) (P a) (Z a) d)
    (H : IsCoverLimit l τ σ Q f P d c r E t φ ψ) [∀ a, MeasurableSpace (D a)]
    [∀ a, BorelSpace (D a)] {μ : ∀ a, Measure (D a)} [∀ a, NullSingletonClass (μ a)] {ħ : ℝ}
    (hr : ∀ a, IsResolved ħ (Z a) ((μ a).map (f a))) : IsDegeneration l τ σ Q μ ħ (2 * d) ψ := by
  have hnull (a) {S : Set (D a)} (hS : S.Finite) : μ a S = 0 := hS.measure_zero _
  have hmap (a) (T : Set ℂ) : μ a (f a ⁻¹' T) ≤ (μ a).map (f a) T := by
    have h1 : ContinuousOn (f a) (P a : Set (D a))ᶜ := fun x hx =>
      ((hf a).mdifferentiableAt x hx).continuousAt.continuousWithinAt
    have h2 := h1.aemeasurable (μ := μ a) (P a).finite_toSet.isClosed.isOpen_compl.measurableSet
    rw [Measure.restrict_eq_self_of_ae_mem (s := (P a : Set (D a))ᶜ)
      (measure_eq_zero_iff_ae_notMem.1 (hnull a (P a).finite_toSet))] at h2
    exact Measure.le_map_apply h2 T
  refine ⟨H.isRealStructure, H.mem_iff, fun W hW hQW => ?_, fun y => ?_, fun W hW => ?_⟩
  · obtain ⟨K, hK, hWK⟩ := H.exists_isCompactOff hW.isClosed_compl fun y hy hyQ => hy (hQW hyQ)
    filter_upwards [H.eventually_injOn hs hK] with a ha
    refine ⟨{y | y ∉ Q ∧ φ y ∈ interior (K (t y))}, ?_, fun y hy => ⟨fun hyQ => hy (hQW hyQ),
      hWK y hy⟩, ha.1.mono (ofPred_subset_ofPred.2 fun y hy => ⟨hy.1, interior_subset hy.2⟩),
        fun y hy => ?_⟩
    · refine isOpen_iff_eventually.2 fun y hy => ?_
      filter_upwards [H.isLocallyConstant.eventually_eq y,
        Q.finite_toSet.isClosed.isOpen_compl.mem_nhds hy.1, (H.continuousAt y hy.1).1.eventually
          (isOpen_interior.eventually_mem hy.2)] with z h1 h2 h3
      exact ⟨h2, h1 ▸ h3⟩
    · obtain ⟨h1, h2, -⟩ := ha.2.1 y hy.1 (interior_subset hy.2)
      exact ⟨h1, h2⟩
  · obtain ⟨e, he, hye⟩ : ∃ e, Tendsto (fun z => (φ z : OnePoint ℂ)) (𝓝[≠] y) (𝓝 e) ∧
        (y ∉ Q → φ y = e) := by
      by_cases hy : y ∈ Q
      · obtain ⟨e, -, he⟩ := H.exists_tendsto y hy
        exact ⟨e, he, fun h => absurd hy h⟩
      · exact ⟨φ y, (OnePoint.continuous_coe.continuousAt.comp (H.continuousAt y hy).1).mono_left
          nhdsWithin_le_nhds, fun _ => rfl⟩
    obtain ⟨U, hU, h1⟩ := hs.exists_measure_le (t y) e
    refine ⟨{z | t z = t y ∧ (z ∉ Q → (φ z : OnePoint ℂ) ∈ U)}, ?_, fun K hK hKc => ?_⟩
    · filter_upwards [H.isLocallyConstant.eventually_eq y,
        eventually_nhdsWithin_iff.1 (he.eventually hU)] with z h2 h3
      refine ⟨h2, fun hz => ?_⟩
      by_cases hzy : z = y
      · rw [hzy, hye (hzy ▸ hz)]
        exact mem_of_mem_nhds hU
      · exact h3 hzy
    have hφK : IsCompactOff (E (t y)) (φ '' K) := by
      refine ⟨hKc.image_of_continuousOn fun z hz =>
        (H.continuousAt z (hK hz).2).1.continuousWithinAt, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hK hz).1.1 ▸ (H.continuousAt z (hK hz).2).2
    obtain ⟨O, -, hKO, h2⟩ := H.eventually_embedding _ _ hφK
    filter_upwards [h1 _ hφK (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hK hz).1.2 (hK hz).2), h2] with a h3 h4
    refine ((measure_mono ?_).trans (hmap a _)).trans (h3 ħ _ (hr a))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨φ z, mem_image_of_mem φ hz, (h4.2.1 z (hKO ⟨(hK hz).2, (hK hz).1.1,
      mem_image_of_mem φ hz⟩)).2.2.2.symm⟩
  · have h1 (i) (e : OnePoint ℂ) : ∃ U ∈ 𝓝 e, ∃ A ⊆ Q, A.card ≤ d ∧
        (e ∈ E i → ∀ y ∉ Q, t y = i → (φ y : OnePoint ℂ) ∈ U → ∃ q ∈ A, y ∈ W q) := by
      by_cases he : e ∈ E i
      · obtain ⟨A, hA, hd, h1⟩ := H.exists_card_le i e he
        obtain ⟨U, hU, h2⟩ := h1 W fun q hq => hW q (hA hq)
        exact ⟨U, hU, A, hA, hd, fun _ => h2⟩
      · exact ⟨univ, univ_mem, ∅, Finset.empty_subset _, Nat.zero_le _, fun h => absurd h he⟩
    choose U hU A hAQ hAd hA using h1
    obtain ⟨K, hK, h2⟩ := hs.exists_cells U fun i e _ => hU i e
    refine ⟨{y | y ∉ Q ∧ φ y ∈ K (t y)}, ?_, fun q hq h => h.1 hq, ?_⟩
    · have h3 := isCompact_iUnion fun i => isCompact_setOf_mem H.isLocallyConstant
        (fun y hy => (H.continuousAt y hy).1) H.exists_tendsto (hK i)
      convert h3 using 1
      ext y
      simp
    filter_upwards [h2, H.eventually_injOn hs hK] with a h3 h4 x
    have := ChartedSpace.locallyConnectedSpace ℂ (D a)
    obtain ⟨F, hF, hFP, hFf⟩ := (hf a).exists_sphereMap
    have h5 (x : D a) (i) (v) (hv : v ∈ K i)
        (h : F x = ((c i a + r i a * v : ℂ) : OnePoint ℂ)) :
        ∃ y ∉ Q, t y = i ∧ φ y = v ∧ ψ a y = x := by
      have hx : x ∉ P a := fun hx => OnePoint.infty_ne_coe _ ((hFP x hx).symm.trans h)
      exact h4.2.2 i x hx v hv (OnePoint.coe_injective ((hFf x hx).symm.trans h))
    obtain ⟨i, v, hv, hx⟩ | ⟨N, hN, hxN, hNu, hNm, i, e, he, j, e', he', hNf⟩ := h3 (F x)
    · obtain ⟨y, hy, rfl, rfl, rfl⟩ := h5 x i v hv hx
      exact Or.inl (mem_image_of_mem _ ⟨hy, hv⟩)
    have hO : IsOpen (connectedComponentIn (F ⁻¹' N) x) := (hN.preimage hF).connectedComponentIn
    have hxO : x ∈ connectedComponentIn (F ⁻¹' N) x := mem_connectedComponentIn hxN
    have hON := connectedComponentIn_subset (F ⁻¹' N) x
    classical
    refine Or.inr ⟨_, hO, isPreconnected_connectedComponentIn, hxO, ?_, ?_, A i e ∪ A j e',
      Finset.union_subset (hAQ _ _) (hAQ _ _), ?_, fun x' hx' => ?_⟩
    · refine (measure_mono (t := f a ⁻¹' ((↑) ⁻¹' N \ ↑(Z a)) ∪ (↑(P a) ∪
        ⋃ z ∈ (Z a : Set ℂ), {x | x ∉ P a ∧ f a x = z})) fun z hz => ?_).trans
          ((measure_union_le _ _).trans ?_)
      · by_cases hzP : z ∈ P a
        · exact Or.inr (Or.inl hzP)
        by_cases hzZ : f a z ∈ Z a
        · exact Or.inr (Or.inr (mem_biUnion hzZ ⟨hzP, rfl⟩))
        · exact Or.inl ⟨mem_preimage.2 (hFf z hzP ▸ hON hz), hzZ⟩
      · rw [hnull a ((P a).finite_toSet.union ((Z a).finite_toSet.biUnion fun z _ =>
          (hf a).finite_setOf_eq z)), add_zero]
        exact (hmap a _).trans (hNm ħ _ (hr a))
    · -- each component covers the sphere
      by_contra h6
      have h7 := isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 h6)
      refine hNu (eq_univ_of_forall fun w => ?_)
      induction w using OnePoint.rec with
      | infty =>
        obtain ⟨p, hp, hpx⟩ := (hf a).exists_mem x
        exact hFP p hp ▸ hON (h7.connectedComponent_subset hxO hpx)
      | coe w =>
        obtain ⟨z, hz, hzP, rfl⟩ := (hf a).exists_eq h7 ⟨x, hxO⟩ w
        exact hFf z hzP ▸ hON hz
    · refine (Finset.card_union_le _ _).trans ?_
      linarith [hAd i e, hAd j e']
    · have h6 : F x' ∈ frontier N := by
        rw [hO.frontier_eq] at hx'
        rw [hN.frontier_eq]
        refine ⟨hF.closure_preimage_subset N (closure_mono hON hx'.1), fun h6 => hx'.2 ?_⟩
        obtain ⟨z, hzx', hz⟩ := mem_closure_iff.1 hx'.1 _ (hN.preimage hF).connectedComponentIn
          (mem_connectedComponentIn h6)
        rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hzx']
        exact mem_connectedComponentIn h6
      obtain ⟨v, hv, hvU, h7⟩ | ⟨v, hv, hvU, h7⟩ := hNf _ h6
      · obtain ⟨y, hy, rfl, rfl, rfl⟩ := h5 x' i v hv h7
        obtain ⟨q, hq, hyq⟩ := hA _ e he y hy rfl hvU
        exact ⟨q, Finset.mem_union_left _ hq, mem_image_of_mem _ ⟨⟨hy, hv⟩, hyq⟩⟩
      · obtain ⟨y, hy, rfl, rfl, rfl⟩ := h5 x' j v hv h7
        obtain ⟨q, hq, hyq⟩ := hA _ e' he' y hy rfl hvU
        exact ⟨q, Finset.mem_union_right _ hq, mem_image_of_mem _ ⟨⟨hy, hv⟩, hyq⟩⟩

end BareCurves
