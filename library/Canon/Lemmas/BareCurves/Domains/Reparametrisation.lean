/-
Almost holomorphic embeddings become holomorphic after a small change of the parameter.
-/
import Canon.Lemmas.BareCurves.Domains.Doubles
import Canon.Lemmas.BareCurves.Domains.Lifts
import Canon.Lemmas.BareCurves.HalfMaps
import Canon.Lemmas.TopManifold.Boundary

/-!
# Almost holomorphic embeddings after a change of the parameter

Off small neighbourhoods of finitely many points an almost holomorphic embedding of a compact
surface with boundary is holomorphic after a small change of the parameter.

## Main results

* `BareCurves.exists_holomorphic_reparametrisation`
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter MeasurableRiemann Set Topology
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- Open embeddings of parts of surfaces preserve the interior. -/
theorem apply_mem_interior_iff_of_isOpenEmbedding {ψ : S → T} {O : Opens S}
    (h : IsOpenEmbedding fun p : O => ψ p) {p : S} (hp : p ∈ O) :
    ψ p ∈ (𝓡∂ 2).interior T ↔ p ∈ (𝓡∂ 2).interior S := by
  rw [← (𝓡∂ 2).compl_boundary, ← (𝓡∂ 2).compl_boundary, ← TopManifold.boundary_eq_modelBoundary,
    ← TopManifold.boundary_eq_modelBoundary]
  exact not_congr ((TopManifold.mem_boundary_iff_of_isOpenEmbedding h ⟨p, hp⟩).trans
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding O.isOpen.isOpenEmbedding_subtypeVal
      ⟨p, hp⟩).symm)

variable [BorderedRiemannSurface S]

/-- The first copy is a closed half. -/
theorem Double.isHalfIn_range_upper :
    IsHalfIn (Double.swap : Double S → Double S) (range Double.upper) univ where
  isOpen_diff := by
    rw [← compl_eq_univ_sdiff]
    exact Double.isClosedEmbedding_upper.isClosed_range.isOpen_compl
  apply_mem _ _ := trivial
  mem_or_mem x _ := Double.isHalf_upper.mem_or_mem x
  apply_eq := by
    rintro _ - ⟨s, rfl⟩ h
    exact Double.isHalf_upper.apply_eq s h

/-- The map of the surface under an embedding of the double that keeps the first copy. -/
theorem isOpenEmbedding_fold {c : CoordinateChange (Double S)} {U : Set (Double S)} (hU : IsOpen U)
    {Φ : Double S → Double S}
    (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => c.toSurface (Φ x)) U) (hi : InjOn Φ U)
    (hB : ∀ x ∈ U, Φ x ∈ range Double.upper ↔ x ∈ range Double.upper) {V : Opens S}
    (hV : ∀ p ∈ V, Double.upper p ∈ U) :
    IsOpenEmbedding fun p : V => Double.fold (Φ (Double.upper (p : S))) := by
  have hρ {p : S} (hp : p ∈ V) : Double.upper (Double.fold (Φ (Double.upper p))) =
      Φ (Double.upper p) := by
    obtain ⟨s, hs⟩ := (hB _ (hV p hp)).2 (mem_range_self p)
    rw [← hs]
    rfl
  have hΦc : ContinuousOn Φ U := by
    have h := c.toSurface.symm.continuous.comp_continuousOn hΦ.continuousOn
    exact h
  refine .of_continuous_injective_isOpenMap ?_ (fun p q hpq => ?_) fun G hG => ?_
  · exact Double.continuous_fold.comp (hΦc.comp_continuous
      (Double.isClosedEmbedding_upper.continuous.comp continuous_subtype_val) fun p => hV p p.2)
  · have h := congrArg Double.upper hpq
    rw [hρ p.2, hρ q.2] at h
    exact Subtype.ext (Double.isClosedEmbedding_upper.injective (hi (hV p p.2) (hV q q.2) h))
  · obtain ⟨G₁, hG₁, rfl⟩ := isOpen_induced_iff.1 hG
    set M : Set (Double S) := U ∩ Double.fold ⁻¹' (V ∩ G₁)
    have hM : IsOpen M := hU.inter ((V.isOpen.inter hG₁).preimage Double.continuous_fold)
    have h1 : IsOpen ((fun x => c.toSurface (Φ x)) '' M) :=
      RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hM
        (hΦ.mono inter_subset_left) fun x hx y hy h =>
          hi hx.1 hy.1 (c.toSurface.injective h)
    have h2 : (fun p : V => Double.fold (Φ (Double.upper (p : S)))) '' (Subtype.val ⁻¹' G₁) =
        Double.upper ⁻¹' (c.toSurface ⁻¹' ((fun x => c.toSurface (Φ x)) '' M)) := by
      ext t
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Double.upper p, ⟨hV p p.2, p.2, hp⟩, congrArg c.toSurface (hρ p.2).symm⟩
      · rintro ⟨x, hx, h⟩
        have h3 : Φ x = Double.upper t := c.toSurface.injective h
        obtain ⟨p, rfl⟩ := (hB x hx.1).1 ⟨t, h3.symm⟩
        exact ⟨⟨p, hx.2.1⟩, hx.2.2, congrArg Double.fold h3⟩
    rw [h2]
    exact (h1.preimage c.toSurface.continuous).preimage Double.isClosedEmbedding_upper.continuous

/-- A map that is holomorphic for the changed coordinates is holomorphic after the embedding. -/
theorem isHolomorphic_comp_fold [BorderedRiemannSurface T] {c : CoordinateChange (Double S)}
    {U : Set (Double S)} (hU : IsOpen U) {Φ : Double S → Double S}
    (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => c.toSurface (Φ x)) U) (hi : InjOn Φ U)
    (hB : ∀ x ∈ U, Φ x ∈ range Double.upper ↔ x ∈ range Double.upper) {ψ : S → T} {O V : Opens S}
    (hψ : IsOpenEmbedding fun p : O => ψ p)
    (hc : ∀ s ∈ O, s ∈ (𝓡∂ 2).interior S → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y : c.Surface => Double.upper (ψ (Double.fold (c.toSurface.symm y))))
        (c.toSurface (Double.upper s)))
    (hV : ∀ p ∈ V, Double.upper p ∈ U) (hVO : ∀ p ∈ V, Double.fold (Φ (Double.upper p)) ∈ O) :
    IsOpenEmbedding (fun p : V => ψ (Double.fold (Φ (Double.upper (p : S))))) ∧
      IsHolomorphic fun p : V => ψ (Double.fold (Φ (Double.upper (p : S)))) := by
  set ρ : S → S := fun p => Double.fold (Φ (Double.upper p))
  have hρ := isOpenEmbedding_fold hU hΦ hi hB hV
  have hρO : IsOpenEmbedding fun p : V => (⟨ρ p, hVO p p.2⟩ : O) :=
    .of_comp _ O.isOpen.isOpenEmbedding_subtypeVal hρ
  have hψρ : IsOpenEmbedding fun p : V => ψ (ρ p) := hψ.comp hρO
  refine ⟨hψρ, hψρ.continuous, fun e he e' he' => isHolomorphicInside_of_eventuallyEq
    fun z hz hze => ?_⟩
  have hne : Nonempty V := ⟨e.symm (ofComplex z)⟩
  obtain ⟨x, rfl⟩ := Opens.chart_eq hne he
  set d := chartAt (EuclideanHalfSpace 2) (x : S)
  have hd : d ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ _
  set e := d.subtypeRestr hne
  have h3 (w : ℂ) (hw : ofComplex w ∈ e.target) :
      ((insideParam e w : V) : S) = insideParam d w := d.subtypeRestr_symm_apply hne hw
  have h4 : z ∈ insideTarget d := ⟨hz, d.subtypeRestr_target_subset hne hze.1⟩
  set p := insideParam d z with hp
  have hpV : p ∈ V := by
    rw [hp, ← h3 z hze.1]
    exact (insideParam e z).2
  have hpi : p ∈ (𝓡∂ 2).interior S := insideParam_mem_interior hd h4
  have hρi : ρ p ∈ (𝓡∂ 2).interior S :=
    (apply_mem_interior_iff_of_isOpenEmbedding (ψ := ρ) hρ hpV).2 hpi
  refine ⟨_, Double.isHalf_upper.differentiableAt_toComplex he'
    (f := fun w => ψ (ρ (insideParam e w : V))) ?_ hze.2 ?_ ?_, .of_forall fun _ => rfl⟩
  · exact ContinuousAt.comp (f := insideParam e) hψρ.continuous.continuousAt
      (continuousAt_insideParam hze.1)
  · rw [h3 z hze.1]
    exact (apply_mem_interior_iff_of_isOpenEmbedding hψ (hVO p hpV)).2 hρi
  · have h5 : Double.upper (ρ p) = Φ (Double.upper p) := by
      obtain ⟨s, hs⟩ := (hB _ (hV p hpV)).2 (mem_range_self p)
      show Double.upper (Double.fold (Φ (Double.upper p))) = _
      rw [← hs]
      rfl
    have h6 := ((hΦ _ (hV p hpV)).mdifferentiableAt (hU.mem_nhds (hV p hpV))).comp z
      (Double.isHalf_upper.mdifferentiableAt_insideParam hd h4)
    refine (MDifferentiableAt.comp_of_eq z (hc (ρ p) (hVO p hpV) hρi) h6
      (congrArg c.toSurface h5.symm)).congr_of_eventuallyEq ?_
    filter_upwards [(e.open_target.preimage continuous_ofComplex).mem_nhds hze.1] with w hw
    rw [h3 w hw]
    rfl

/-- **Almost holomorphic embeddings** are holomorphic after a small change of the parameter, off
small neighbourhoods of a finite set that avoids a given one. -/
theorem exists_holomorphic_reparametrisation [CompactSpace S] (A : Finset S) :
    ∃ Q : Finset S, Disjoint Q A ∧ ∀ W, IsOpen W → ↑Q ⊆ W → ∀ N : Set (S × S), IsOpen N →
      (∀ p, (p, p) ∈ N) → ∃ δ > 0, ∀ (T : Type) [TopologicalSpace T]
        [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace T]
        (ψ : S → T) (O : Opens S), IsOpenEmbedding (fun p : O => ψ p) →
        SkeinCount.IsHolomorphicUpTo δ (fun p : O => ψ p) →
        ∃ (ρ : S → S) (U : Opens S), Wᶜ ⊆ U ∧ ContinuousOn ρ U ∧ (∀ p ∈ U, (p, ρ p) ∈ N) ∧
          Wᶜ ⊆ ρ '' U ∧ ∀ V : Opens S, V ≤ U → (∀ p ∈ V, ρ p ∈ O) →
            IsOpenEmbedding (fun p : V => ψ (ρ p)) ∧ IsHolomorphic fun p : V => ψ (ρ p) := by
  classical
  obtain ⟨Q, hQA, hQτ, hQ⟩ := (Double.isRealStructure_swap (S := S)).exists_embedding
    Double.isHalfIn_range_upper (A.image Double.upper ∪ A.image Double.lower)
  refine ⟨Q.image Double.fold, Finset.disjoint_left.2 fun p hp hpA => ?_, fun W hW hQW N hN hNd =>
    ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    refine Finset.disjoint_left.1 hQA hx (Finset.mem_union.2 ?_)
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := Double.upper_or_lower x
    exacts [Or.inl (Finset.mem_image_of_mem _ hpA), Or.inr (Finset.mem_image_of_mem _ hpA)]
  · have hK : IsClosed (Double.fold ⁻¹' Wᶜ : Set (Double S)) :=
      hW.isClosed_compl.preimage Double.continuous_fold
    obtain ⟨k, hk, h⟩ := CoordinateChange.eventually_small_iff.1 (hQ _ hK.isCompact
      (Set.disjoint_left.2 fun x hx hxQ => hx (hQW (Finset.mem_coe.2 (Finset.mem_image_of_mem _
        hxQ)))) {x | (Double.fold x.1, Double.fold x.2) ∈ N} (hN.preimage
          (Double.continuous_fold.prodMap Double.continuous_fold)) fun x => hNd _)
    refine ⟨min k (1 / 2), lt_min hk (by norm_num), fun T _ _ _ _ ψ O hψ hδ => ?_⟩
    obtain ⟨c, hc, hcτ, hcψ⟩ := Double.exists_coordinateChange (lt_min hk (by norm_num)).le
      ((min_le_right _ _).trans_lt (by norm_num)) hψ hδ
    obtain ⟨U, Φ, hU, hKU, hΦ, hi, hΦN, hKΦ⟩ := h c (fun x => (hc x).mono (min_le_left _ _)) hcτ
    refine ⟨fun p => Double.fold (Φ (Double.upper p)), ⟨Double.upper ⁻¹' U, hU.preimage
      Double.isClosedEmbedding_upper.continuous⟩, fun p hp => hKU hp,
      continuousOn_iff_continuous_domRestrict.2 (isOpenEmbedding_fold hU hΦ hi
        (fun x hx => (hΦN x hx).2) fun p hp => hp).continuous, fun p hp => (hΦN _ hp).1,
      fun p hp => ?_, fun V hVU hVO => isHolomorphic_comp_fold hU hΦ hi (fun x hx => (hΦN x hx).2)
        hψ hcψ (fun p hp => hVU hp) hVO⟩
    obtain ⟨x, hx, h⟩ := hKΦ (show Double.upper p ∈ Double.fold ⁻¹' Wᶜ from hp)
    obtain ⟨s, rfl⟩ := (hΦN x hx).2.1 ⟨p, h.symm⟩
    exact ⟨s, hx, congrArg Double.fold h⟩

end BareCurves

end
