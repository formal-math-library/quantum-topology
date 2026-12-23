/-
From limits of maps of doubles to limits of bare maps.
-/
import Canon.Lemmas.BareCurves.ExactApproach
import Canon.Lemmas.BareCurves.Half
import Canon.Lemmas.BareCurves.HalfMaps
import Canon.Lemmas.BareCurves.LimitSide

/-!
# Limits of bare maps

If the maps on the doubles of the domains of bare maps have a limit, a half of its domain is the
domain of a bare map, to which the bare maps tend.

## Main result

* `BareCurves.IsLimit.exists_tendsto_approach`
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Set SkeinCount Topology
open scoped Manifold

noncomputable section

namespace BareCurves

/-- A boundary point is a limit of other boundary points. -/
theorem frequently_mem_boundary {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {s : S}
    (hs : s ∈ (𝓡∂ 2).boundary S) : ∃ᶠ r in 𝓝[≠] s, r ∈ (𝓡∂ 2).boundary S := by
  set c := chartAt (EuclideanHalfSpace 2) s with hc
  have hsc : s ∈ c.source := mem_chart_source _ s
  have hb (r : S) (hr : r ∈ c.source) : r ∈ (𝓡∂ 2).boundary S ↔ (toComplex (c r)).im = 0 := by
    have h1 := (isInteriorPoint_iff (chart_mem_atlas (EuclideanHalfSpace 2) s) hr).not
    rw [not_lt, (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at h1
    exact h1.trans ⟨fun h => h.antisymm (c r).2, fun h => h.le⟩
  set z := toComplex (c s) with hz
  have hz0 : z.im = 0 := (hb s hsc).1 hs
  have h1 : ofComplex (z + (0 : ℝ)) ∈ c.target := by
    rw [Complex.ofReal_zero, add_zero, ofComplex_toComplex]
    exact c.map_source hsc
  have h2 : ContinuousAt (fun t : ℝ => z + t) 0 := by fun_prop
  have h3 : Tendsto (fun t : ℝ => insideParam c (z + t)) (𝓝 0) (𝓝 s) := by
    have h4 : insideParam c (z + (0 : ℝ)) = s := by
      rw [Complex.ofReal_zero, add_zero, insideParam_toComplex hsc]
    have h5 := ContinuousAt.comp (f := fun t : ℝ => z + t) (continuousAt_insideParam h1) h2
    rwa [ContinuousAt, Function.comp_apply, h4] at h5
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, toComplex (c (insideParam c (z + t))) = z + t ∧
      insideParam c (z + t) ∈ c.source := by
    filter_upwards [h2.preimage_mem_nhds
      ((c.open_target.preimage continuous_ofComplex).mem_nhds h1)] with t ht
    refine ⟨?_, c.map_target ht⟩
    rw [insideParam, c.right_inv ht, toComplex_ofComplex]
    simp [hz0]
  have h5 : Tendsto (fun t : ℝ => insideParam c (z + t)) (𝓝[≠] 0) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h3.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with t ht ht0 hts
    have h6 := ht.1
    rw [show insideParam c (z + t) = s from hts, ← hz] at h6
    exact ht0 (by simpa using h6)
  refine h5.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds h4] with t ht
  rw [hb _ ht.2, ht.1]
  simp [hz0]

/-- A function that is invariant under an involution and constant on no component is constant on no
component of a half. -/
theorem exists_ne_of_half {Y V : Type*} [TopologicalSpace Y] {σ : Y → Y} (hσ : Continuous σ)
    {A : Set Y} [LocallyConnectedSpace A] (hA : IsClosed A) (hAσ : ∀ y, y ∈ A ∨ σ y ∈ A)
    (hAσ' : ∀ y ∈ A, σ y ∈ A → σ y = y) {h : Y → V} (hh : ∀ y, h (σ y) = h y)
    (hY : ∀ y, ∃ z ∈ connectedComponent y, h z ≠ h y) (p : A) :
    ∃ q ∈ connectedComponent p, h q ≠ h p := by
  by_contra! hp
  obtain ⟨N, hN, hNA⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := p))
  have h1 : A ∩ N = Subtype.val '' connectedComponent p := by
    rw [← hNA, Subtype.image_preimage_coe]
  have h2 : IsClosed (A ∩ N) :=
    h1 ▸ hA.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have h3 : A ∩ N ∪ σ ⁻¹' (A ∩ N) = N ∩ σ ⁻¹' N ∪ (N \ σ ⁻¹' A ∪ σ ⁻¹' N \ A) := by
    ext y
    have h4 := hAσ y
    have h5 := hAσ' y
    simp only [mem_union, mem_inter_iff, mem_preimage, Set.mem_sdiff]
    by_cases h6 : y ∈ A
    · by_cases h7 : σ y ∈ A
      · simp [h6, h5 h6 h7]
      · simp [h6, h7]
        tauto
    · simp [h6, h4.resolve_left h6]
  have h4 : IsClopen (A ∩ N ∪ σ ⁻¹' (A ∩ N)) := by
    refine ⟨h2.union (h2.preimage hσ), ?_⟩
    rw [h3]
    exact (hN.inter (hN.preimage hσ)).union ((hN.sdiff (hA.preimage hσ)).union
      ((hN.preimage hσ).sdiff hA))
  have h5 (y : Y) (hy : y ∈ A ∩ N) : h y = h p := by
    rw [h1] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact hp q hq
  obtain ⟨z, hz, hzp⟩ := hY p
  have h6 : (p : Y) ∈ A ∩ N := h1 ▸ mem_image_of_mem _ mem_connectedComponent
  rcases h4.connectedComponent_subset (Or.inl h6) hz with h7 | h7
  · exact hzp (h5 z h7)
  · exact hzp ((hh z).symm.trans (h5 _ h7))

variable {V : Type*} [NormedAddCommGroup V]

/-- The maps tend to the limit at each point off the finite set. -/
theorem IsLimit.tendsto {α : Type*} {l : Filter α} {D : α → Type*} [∀ a, TopologicalSpace (D a)]
    [∀ a, ChartedSpace ℂ (D a)] {τ : ∀ a, D a → D a} {g : ∀ a, D a → V} {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [ChartedSpace ℂ Y] {σ : Y → Y} {Q : Finset Y} {h : Y → V}
    {ψ : ∀ a, Y → D a} (H : IsLimit l τ g σ Q h ψ) {y : Y} (hy : y ∉ Q) :
    Tendsto (fun a => g a (ψ a y)) l (𝓝 (h y)) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [H.eventually_norm_le {y}ᶜ isClosed_singleton.isOpen_compl
    (fun q hq hqy => hy (by simpa [← show q = y from hqy] using hq)) (δ / 2) (half_pos hδ)]
    with a ha
  rw [dist_eq_norm]
  exact (ha.1 y (by simp)).trans_lt (half_lt_self hδ)

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- **A limit of the maps on the doubles** gives a limit of the bare maps. -/
theorem IsLimit.exists_tendsto_approach {α : Type*} {l : Ultrafilter α} {u : α → BareMap L}
    {D : α → Type} [∀ a, TopologicalSpace (D a)] [∀ a, ChartedSpace ℂ (D a)]
    [∀ a, RiemannSurface (D a)] {τ : ∀ a, D a → D a} {w : X → V}
    (hw : IsEmbedding w) {K : Set X} (hK : IsCompact K) (hL : IsClosed L)
    (hu : ∀ a p, (u a).toFun p ∈ K) {ι : ∀ a, (u a).carrier → D a} (hι : ∀ a, IsHalf (τ a) (ι a))
    {g : ∀ a, D a → V} (hg : ∀ a s, g a (ι a s) = w ((u a).toFun s)) {Y : Type}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] {σ : Y → Y}
    {Q : Finset Y} {h : Y → V} {ψ : ∀ a, Y → D a} (H : IsLimit (l : Filter α) τ g σ Q h ψ)
    (hY : ∀ y, ∃ z ∈ connectedComponent y, h z ≠ h y) :
    ∃ (v : BareMap L) (P : Finset v.carrier) (φ : ∀ a, v.carrier → (u a).carrier),
      Tendsto (fun a => (⟨u a, φ a⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
        (v.exactApproach P) ∧ ∀ p, v.toFun p ∈ K := by
  classical
  have hσ := H.isRealStructure.continuous
  have hσσ := H.isRealStructure.involutive
  obtain ⟨A, hA, hAσ, hAσ', hside⟩ := H.exists_side hι
  obtain ⟨hc, hb, hAh⟩ := isHalf_subtype_val H.isRealStructure hA hAσ hAσ'
  have hCA : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) A
  -- points of the half are limits of points off `Q`
  have hWy (y : Y) (hy : y ∉ Q) : IsOpen ({y}ᶜ : Set Y) ∧ (Q : Set Y) ⊆ {y}ᶜ :=
    ⟨isClosed_singleton.isOpen_compl,
      fun q hq hqy => hy (by simpa [← show q = y from hqy] using hq)⟩
  have hfr {s : A} {M : Set V} (hM : IsClosed M) {p : A → Prop} (hp : ∃ᶠ r in 𝓝[≠] s, p r)
      (h1 : ∀ r : A, p r → (r : Y) ∉ Q → ∀ᶠ a in l, g a (ψ a r) ∈ M) : h s ∈ M := by
    have h2 : ∀ᶠ r : A in 𝓝[≠] s, (r : Y) ∉ Q := by
      have h3 : ((Subtype.val : A → Y) ⁻¹' Q \ {s}).Finite :=
        (Q.finite_toSet.preimage Subtype.val_injective.injOn).subset sdiff_subset
      filter_upwards [nhdsWithin_le_nhds (h3.isClosed.isOpen_compl.mem_nhds (x := s) (by simp)),
        self_mem_nhdsWithin] with r hr hrs hrQ using hr ⟨hrQ, hrs⟩
    exact hM.closure_eq ▸ mem_closure_of_frequently_of_tendsto (f := fun r : A => h r)
      ((hp.and_eventually h2).mono fun r hr => hM.mem_of_tendsto (H.tendsto hr.2) (h1 r hr.1 hr.2))
      ((H.continuous.comp continuous_subtype_val).continuousAt.mono_left nhdsWithin_le_nhds)
  have hr (r : A) (hr : (r : Y) ∉ Q) : ∀ᶠ a in l, ∃ t, ι a t = ψ a r :=
    (hside _ (hWy r hr).1 (hWy r hr).2).mono fun a ha => (ha r (by simp)).2 r.2
  -- the bare map
  have hv (s : A) : ∃ x ∈ K, w x = h s :=
    hfr (hK.image hw.continuous).isClosed (frequently_mem_interior s) fun r _ hrQ => by
      filter_upwards [hr r hrQ] with a ⟨t, ht⟩
      exact ⟨_, hu a t, by rw [← ht, hg]⟩
  choose v hvK hvw using hv
  have hvc : Continuous v := hw.continuous_iff.2 (by
    have h1 : w ∘ v = fun s : A => h s := funext hvw
    rw [h1]
    exact H.continuous.comp continuous_subtype_val)
  have hvL : MapsTo v ((𝓡∂ 2).boundary A) L := fun s hs => by
    obtain ⟨x, hx, hxs⟩ := hfr ((hK.inter_right hL).image hw.continuous).isClosed
      (frequently_mem_boundary hs) fun r hrb hrQ => by
        filter_upwards [hr r hrQ, H.eventually_embedding _ (hWy r hrQ).1 (hWy r hrQ).2]
          with a ⟨t, ht⟩ ⟨O, _, hO, _, hO'⟩
        have h2 := (hO' r (hO (by simp))).2
        rw [(hAh.mem_boundary_iff r).1 hrb, ← ht] at h2
        exact ⟨_, ⟨hu a t, (u a).mapsTo_boundary (((hι a).mem_boundary_iff t).2 h2.symm)⟩,
          by rw [← ht, hg]⟩
    rw [← hw.injective (hxs.trans (hvw s).symm)]
    exact hx.2
  have hvb (p : A) : ∃ q ∈ connectedComponent p, v q ≠ v p := by
    obtain ⟨q, hq, hqp⟩ := exists_ne_of_half hσ hA hAσ hAσ' H.apply_apply hY p
    exact ⟨q, hq, fun h1 => hqp (by rw [← hvw, ← hvw, h1])⟩
  -- the parts of its domain in the domains of the given maps
  have hφ (a : α) (s : A) : ∃ t, ψ a s ∈ range (ι a) → ι a t = ψ a s := by
    by_cases h1 : ψ a s ∈ range (ι a)
    · exact ⟨h1.choose, fun _ => h1.choose_spec⟩
    · exact ⟨(((hι a).mem_or_mem (ψ a s)).resolve_left h1).choose, fun h => absurd h h1⟩
  choose φ hφ using hφ
  refine ⟨⟨A, v, hvc, hvL, hvb⟩, Q.subtype (· ∈ A), φ, tendsto_iInf.2 fun W => tendsto_iInf.2
    fun hW => tendsto_iInf.2 fun U => tendsto_iInf.2 fun hU => tendsto_principal.2 ?_, hvK⟩
  obtain ⟨hWo, hWQ⟩ : IsOpen (W : Set A) ∧ ((Q.subtype (· ∈ A) : Finset A) : Set A) ⊆ W := hW
  obtain ⟨hUo, hUv⟩ : IsOpen (U : Set (A × X)) ∧ ∀ p : A, (p, v p) ∈ U := hU
  -- the neighbourhood of the graph
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ p : A, ∀ x ∈ K, ‖w x - h p‖ ≤ δ → (p, x) ∈ U := by
    have h1 : IsCompact ((univ ×ˢ K) ∩ Uᶜ : Set (A × X)) :=
      (isCompact_univ.prod hK).inter_right hUo.isClosed_compl
    have h2 : Continuous fun q : A × X => ‖w q.2 - h q.1‖ :=
      ((hw.continuous.comp continuous_snd).sub
        (H.continuous.comp (continuous_subtype_val.comp continuous_fst))).norm
    obtain ⟨δ, hδ, h3⟩ := h1.exists_forall_le' h2.continuousOn (a := 0) fun q hq => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h3 => hq.2 ?_)
      have h4 : q.2 = v q.1 := hw.injective (h3.trans (hvw _).symm)
      exact (Prod.ext rfl h4 : q = (q.1, v q.1)) ▸ hUv q.1
    refine ⟨δ / 2, half_pos hδ, fun p x hx hpx => by_contra fun h4 => ?_⟩
    linarith [h3 (p, x) ⟨⟨mem_univ _, hx⟩, h4⟩]
  -- the neighbourhood of the finite set, in the double
  obtain ⟨W₁, hW₁, hW₁W⟩ := isOpen_induced_iff.1 hWo
  have hW₂ : IsOpen (W₁ ∪ Aᶜ) := hW₁.union hA.isOpen_compl
  set W' : Set Y := (W₁ ∪ Aᶜ) ∩ σ ⁻¹' (W₁ ∪ Aᶜ) with hW'
  have hW'o : IsOpen W' := hW₂.inter (hW₂.preimage hσ)
  have hW'W (s : A) : (s : Y) ∈ W' ↔ s ∈ W := by
    rw [← hW₁W]
    refine ⟨fun h1 => h1.1.resolve_right fun h2 => h2 s.2, fun h1 => ⟨Or.inl h1, ?_⟩⟩
    by_cases h2 : σ s ∈ A
    · exact Or.inl ((hAσ' s s.2 h2).symm ▸ h1)
    · exact Or.inr h2
  have hW'σ (y : Y) (hy : y ∈ W') : σ y ∈ W' := ⟨hy.2, by rw [mem_preimage, hσσ]; exact hy.1⟩
  have hW'Q : (Q : Set Y) ⊆ W' := by
    have h1 (y : Y) (hy : y ∈ Q) : y ∈ W₁ ∪ Aᶜ := by
      by_cases h2 : y ∈ A
      · have h3 : (⟨y, h2⟩ : A) ∈ W := hWQ (by simpa using hy)
        rw [← hW₁W] at h3
        exact Or.inl h3
      · exact Or.inr h2
    exact fun y hy => ⟨h1 y hy, h1 _ ((H.mem_iff y).2 hy)⟩
  -- a smaller one
  obtain ⟨W₃, hW₃, hQW₃, hW₃W⟩ := normal_exists_closure_subset Q.finite_toSet.isClosed hW'o hW'Q
  set W'' : Set Y := W₃ ∩ σ ⁻¹' W₃ with hW''
  have hW''o : IsOpen W'' := hW₃.inter (hW₃.preimage hσ)
  have hW''Q : (Q : Set Y) ⊆ W'' := fun y hy => ⟨hQW₃ hy, hQW₃ ((H.mem_iff y).2 hy)⟩
  have hW''W : closure W'' ⊆ W' := (closure_mono inter_subset_left).trans hW₃W
  filter_upwards [hside _ hW''o hW''Q, H.eventually_embedding _ hW''o hW''Q,
    H.eventually_norm_le _ hW'o hW'Q δ hδ] with a h1 ⟨O, _, hWO, hOi, hOψ⟩ h4
  have h5 (s : A) (hs : (s : Y) ∉ W'') : ι a (φ a s) = ψ a s := hφ a s ((h1 s hs).2 s.2)
  have h6 (y : Y) (hy : y ∉ W') : y ∉ W'' := fun h7 => hy (hW''W (subset_closure h7))
  refine ⟨?_, fun (p : A) hp => ?_, fun q hq => ?_⟩
  · have h7 : (closure W'')ᶜ ⊆ W''ᶜ := compl_subset_compl.2 subset_closure
    refine ⟨⟨(Subtype.val : A → Y) ⁻¹' (closure W'')ᶜ,
      isClosed_closure.isOpen_compl.preimage continuous_subtype_val⟩,
      fun s hs h8 => hs ((hW'W s).1 (hW''W h8)), ?_⟩
    refine (hι a).isOpenEmbedding_and_isHolomorphic hAh isClosed_closure.isOpen_compl
      (fun y hy h8 => hy ?_) (hOi.mono (h7.trans hWO)) (fun y hy => hOψ y (hWO (h7 hy)))
      (fun y hy => by rw [h1 y (h7 hy), Subtype.range_coe]) (fun s hs => h5 s (h7 hs))
      fun s => Iff.rfl
    have h9 := map_mem_closure hσ h8 (t := W'') fun x hx => ⟨hx.2, by
      rw [mem_preimage, hσσ]; exact hx.1⟩
    rwa [hσσ] at h9
  · have h7 : (p : Y) ∉ W' := fun h7 => hp ((hW'W p).1 h7)
    refine hδU p _ (hu a _) ?_
    rw [← hg, h5 p (h6 p h7)]
    exact h4.1 p h7
  · obtain ⟨y, hy, hyq⟩ := h4.2 (ι a q) fun ⟨y, hy, hyq⟩ => by
      have h7 : y ∈ A := (h1 y (h6 y hy)).1 ⟨q, hyq.symm⟩
      refine hq ⟨(⟨y, h7⟩ : A), fun h8 => hy ((hW'W ⟨y, h7⟩).2 h8), ?_⟩
      exact (hι a).isClosedEmbedding.injective ((h5 ⟨y, h7⟩ (h6 y hy)).trans hyq)
    rw [hg] at hyq
    rcases hAσ y with h7 | h7
    · exact ⟨(⟨y, h7⟩ : A), (hW'W ⟨y, h7⟩).1 hy, hδU ⟨y, h7⟩ _ (hu a q) hyq⟩
    · exact ⟨(⟨σ y, h7⟩ : A), (hW'W ⟨σ y, h7⟩).1 (hW'σ y hy), hδU ⟨σ y, h7⟩ _ (hu a q)
        ((H.apply_apply y).symm ▸ hyq)⟩

end BareCurves
