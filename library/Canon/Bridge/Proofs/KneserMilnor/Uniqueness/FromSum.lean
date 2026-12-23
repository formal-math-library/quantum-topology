/-
Decompositions by spheres from connected sums.
-/
import Canon.Bridge.Proofs.KneserMilnor.Existence
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.CircleSphere

/-!
# The decomposition of a connected sum

Decompositions of two oriented manifolds, moved off small balls at the centres of a connected sum,
give with the neck sphere a decomposition of the sum, and both invariants add.  So a sum of
irreducible manifolds and copies of the product of the circle and the sphere has a decomposition
with as many extra spheres as copies of the product and, for each oriented manifold other than
the sphere, as many pieces capped by it as there are irreducible summands homeomorphic to it.

* `KneserMilnor.IsSumBy.exists_small`: a connected sum in coordinates near any centres.
* `KneserMilnor.IsSumBy.exists_decomposition`: decompositions of summands give one of the sum.
* `KneserMilnor.exists_decomposition_of_isIterated`
-/

open Set Metric Filter Topology Function TopManifold

noncomputable section

namespace KneserMilnor

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A point of space outside the ball of radius two. -/
private def outerPoint : E3 := EuclideanSpace.single 0 3

private theorem norm_outerPoint : ‖outerPoint‖ = 3 := by simp [outerPoint]

variable {A B P : OrientedManifold.{u} 3} {i₁ : E3 → A.carrier} {i₂ : E3 → B.carrier}
  {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier}

private theorem exists_pos_maps_ball {X : Type*} [TopologicalSpace X] {i : E3 → X}
    (hi : Continuous i) {U : Set X} (hU : IsOpen U) (h0 : i 0 ∈ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E3, ‖x‖ < 2 → i (c • x) ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hU.preimage hi) 0 h0
  refine ⟨δ / 2, by positivity, fun x hx => hsub (mem_ball_zero_iff.2 ?_)⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc δ / 2 * ‖x‖ < δ / 2 * 2 := mul_lt_mul_of_pos_left hx (by positivity)
    _ = δ := by ring

/-- Coordinates of a connected sum inside given neighbourhoods of the two centres. -/
theorem IsSumBy.exists_small (h : IsSumBy i₁ i₂ j₁ j₂) {U : Set A.carrier} (hU : IsOpen U)
    (hU0 : i₁ 0 ∈ U) {V : Set B.carrier} (hV : IsOpen V) (hV0 : i₂ 0 ∈ V) :
    ∃ (i₁' : E3 → A.carrier) (i₂' : E3 → B.carrier) (j₁' : A.carrier → P.carrier)
      (j₂' : B.carrier → P.carrier),
      IsSumBy i₁' i₂' j₁' j₂' ∧ range i₁' ⊆ U ∧ range i₂' ⊆ V := by
  -- first the left coordinates, then the right ones
  obtain ⟨c, hc, hcU⟩ := exists_pos_maps_ball h.chart₁.continuous hU hU0
  obtain ⟨k₁, k₂, hk⟩ := (h.scale hc).exists_shrink
  have hkU : ∀ x, i₁ (c • shrinkBall x) ∈ U := fun x => hcU _ (norm_shrinkBall_lt x)
  obtain ⟨d, hd, hdV⟩ := exists_pos_maps_ball hk.chart₂.continuous hV (by
    simpa [shrinkBall_zero] using hV0)
  obtain ⟨l₁, l₂, hl⟩ := (hk.swap.scale hd).exists_shrink
  refine ⟨_, _, l₂, l₁, hl.swap, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hkU _
  · rintro _ ⟨x, rfl⟩
    exact hdV _ (norm_shrinkBall_lt x)

/-- A piece which contains the coordinates or misses them gives, less their unit ball, a piece of
the sum with the same cappings. -/
theorem IsSumBy.transport (h : IsSumBy i₁ i₂ j₁ j₂) {U : Set A.carrier} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUn : U.Nonempty) (hi : range i₁ ⊆ U ∨ Disjoint (range i₁) U) :
    IsOpen (j₁ '' (U \ i₁ '' closedBall 0 1)) ∧
      IsPreconnected (j₁ '' (U \ i₁ '' closedBall 0 1)) ∧
      (j₁ '' (U \ i₁ '' closedBall 0 1)).Nonempty ∧
      (IsTrivialPiece U → IsTrivialPiece (j₁ '' (U \ i₁ '' closedBall 0 1))) ∧
      ∀ Y : OrientedManifold.{u} 3, CapsTo U Y →
        CapsTo (j₁ '' (U \ i₁ '' closedBall 0 1)) Y := by
  classical
  have hA := A.isTopologicalManifold
  have hP := P.isTopologicalManifold
  have := hA.t2Space
  have := hP.t2Space
  set W : Set A.carrier := U \ i₁ '' closedBall 0 1 with hWdef
  set p : A.carrier := i₁ 0
  have hball : ∀ r, IsClosed (i₁ '' closedBall 0 r) := fun r =>
    ((isCompact_closedBall _ r).image h.chart₁.continuous).isClosed
  have hWo : IsOpen W := hU.sdiff (hball 1)
  have hWp : W ⊆ ({p}ᶜ : Set A.carrier) := fun x hx e =>
    hx.2 ⟨0, mem_closedBall_self zero_le_one, (mem_singleton_iff.1 e).symm⟩
  -- the collapse of the ball to its centre
  obtain ⟨K, hKs, hKt, hKfix⟩ := exists_collapse h.chart₁
  have hKU : K.IsImage U U := by
    intro x hx
    have hsub : range i₁ ⊆ U → ∀ y ∉ U, y ∉ i₁ '' closedBall 0 2 :=
      fun hr y hy hy' => hy (hr (image_subset_range _ _ hy'))
    constructor
    · intro hKx
      by_contra hxU
      rcases hi with hr | hd
      · rw [hKfix x (hsub hr x hxU)] at hKx
        exact hxU hKx
      · have hK2 : K x ∉ i₁ '' closedBall 0 2 := fun hy =>
          disjoint_left.1 hd (image_subset_range _ _ hy) hKx
        have hKs' : K x ∈ K.source := by
          rw [hKs]
          exact fun hy => hK2 (image_mono (closedBall_subset_closedBall one_le_two) hy)
        exact hxU (K.injOn hKs' hx (hKfix _ hK2) ▸ hKx)
    · intro hxU
      rcases hi with hr | hd
      · by_contra hKx
        have hK2 := hsub hr _ hKx
        have hKs' : K x ∈ K.source := by
          rw [hKs]
          exact fun hy => hK2 (image_mono (closedBall_subset_closedBall one_le_two) hy)
        exact hKx ((K.injOn hKs' hx (hKfix _ hK2)).symm ▸ hxU)
      · rw [hKfix x fun hy => disjoint_left.1 hd (image_subset_range _ _ hy) hxU]
        exact hxU
  have hWs : W ⊆ K.source := fun x hx => hKs ▸ hx.2
  have hKW : K '' W = U \ {p} := by
    rw [hWdef, sdiff_eq, ← hKs, inter_comm, hKU.image_eq, hKt, inter_comm, ← sdiff_eq]
  have hKemb : IsOpenEmbedding (W.domRestrict K) :=
    isOpenEmbedding_domRestrict_mono K.open_source K.isOpenEmbedding_restrict hWo hWs
  have hWc : IsPreconnected W := by
    have : K.symm '' (U \ {p}) = W := by
      rw [← hKW]
      exact K.leftInvOn.image_image' hWs
    rw [← this]
    exact (isPreconnected_diff_finite hA hU hUc (finite_singleton p)).image _
      (K.continuousOn_symm.mono fun x hx => hKt ▸ hx.2)
  have hWn : (W \ i₁ '' closedBall 0 2).Nonempty := by
    rcases hi with hr | hd
    · refine ⟨i₁ outerPoint, ⟨hr ⟨_, rfl⟩, ?_⟩, ?_⟩ <;> rintro ⟨x, hx, e⟩ <;>
        rw [h.chart₁.injective e, mem_closedBall_zero_iff, norm_outerPoint] at hx <;> norm_num at hx
    · obtain ⟨x, hx⟩ := hUn
      exact ⟨x, ⟨hx, fun hy => disjoint_left.1 hd (image_subset_range _ _ hy) hx⟩,
        fun hy => disjoint_left.1 hd (image_subset_range _ _ hy) hx⟩
  -- the piece of the sum
  have hjW : IsOpenEmbedding (W.domRestrict j₁) :=
    isOpenEmbedding_domRestrict_mono isOpen_compl_singleton h.piece₁ hWo hWp
  have hRo : IsOpen (j₁ '' W) := range_domRestrict j₁ W ▸ hjW.isOpen_range
  have hRc : IsPreconnected (j₁ '' W) :=
    hWc.image _ (continuousOn_iff_continuous_domRestrict.2 hjW.continuous)
  have hRn : (j₁ '' W).Nonempty := (hWn.mono sdiff_subset).image _
  have : Nonempty A.carrier := ⟨p⟩
  obtain ⟨k, hk, hke, hki⟩ := exists_leftInverse hWo hjW
  have key : ∀ {Y : Type u} [TopologicalSpace Y] {e : A.carrier → Y}, IsPuncturing U e →
      IsPuncturing (j₁ '' W) (e ∘ K ∘ k) := by
    intro Y _ e he
    have hm : ∀ z : j₁ '' W, k z ∈ W := fun z => hki.subset ⟨z, z.2, rfl⟩
    have hKm : ∀ x : W, K x ∈ U := fun x => (hKW.subset ⟨x, x.2, rfl⟩).1
    constructor
    · have h1 : IsOpenEmbedding fun z : j₁ '' W => (⟨k z, hm z⟩ : W) :=
        IsOpenEmbedding.of_comp _ hWo.isOpenEmbedding_subtypeVal hke
      have h2 : IsOpenEmbedding fun x : W => (⟨K x, hKm x⟩ : U) :=
        IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal hKemb
      exact (he.1.comp (h2.comp h1) :)
    · rw [image_comp e, image_comp K, hki, hKW]
      refine (he.2.union (finite_singleton (e p))).subset fun y hy => ?_
      by_cases hyU : y ∈ e '' U
      · obtain ⟨x, hx, rfl⟩ := hyU
        exact .inr (by_contra fun hne => hy ⟨x, ⟨hx, fun e' => hne (by
          rw [mem_singleton_iff.1 e']; rfl)⟩, rfl⟩)
      · exact .inl hyU
  refine ⟨hRo, hRc, hRn, fun ⟨e, he⟩ => ?_, fun Y hY => ?_⟩
  · have he' : IsPuncturing U (ULift.up.{u} ∘ e) :=
      ⟨(Homeomorph.ulift.symm.isOpenEmbedding.comp he.1 :), by
        rw [image_comp, ← image_compl_eq ULift.up_bijective]
        exact he.2.image _⟩
    obtain ⟨h1, h2⟩ := key he'
    refine ⟨e ∘ K ∘ k, (Homeomorph.ulift.isOpenEmbedding.comp h1 :), ?_⟩
    rw [show e ∘ K ∘ k = ULift.down ∘ (ULift.up.{u} ∘ e) ∘ K ∘ k from rfl, image_comp,
      ← image_compl_eq ULift.down_bijective]
    exact h2.image _
  · obtain ⟨hYc, e, he, ho⟩ := hY
    refine ⟨hYc, e ∘ K ∘ k, key he, ?_⟩
    set V : Set A.carrier := W \ i₁ '' closedBall 0 2
    have hVo : IsOpen V := hWo.sdiff (hball 2)
    have hVW : V ⊆ W := sdiff_subset
    have hjV : IsOpenEmbedding (V.domRestrict j₁) :=
      isOpenEmbedding_domRestrict_mono hWo hjW hVo hVW
    have hp : A.orientation.PreservesOn P.orientation j₁ V :=
      preservesOn_mono hA h.preserves₁ isOpen_compl_singleton hVo (hVW.trans hWp)
    have hk' : P.orientation.PreservesOn A.orientation k (j₁ '' V) :=
      preservesOn_leftInverse hVo hjV hp fun x hx => hk x (hVW hx)
    refine preservesOn_of_isPreconnected hP Y.isTopologicalManifold hRo hRc (key he).1
      (range_domRestrict j₁ V ▸ hjV.isOpen_range) (hWn.image _) (image_mono hVW) ?_
    refine preservesOn_congr (f := e ∘ k) (preservesOn_comp hA hU hk' ho ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩ -
      rw [hk x (hVW hx)]
      exact (hVW hx).1
    · rintro _ ⟨x, hx, rfl⟩
      simp only [comp_apply, hk x (hVW hx), hKfix x hx.2]

/-- A piece with good capping keeps it. -/
theorem IsSumBy.transport_capped (h : IsSumBy i₁ i₂ j₁ j₂) {U : Set A.carrier} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUn : U.Nonempty) (hi : range i₁ ⊆ U ∨ Disjoint (range i₁) U)
    (hg : IsGoodPiece U) :
    IsGoodPiece (j₁ '' (U \ i₁ '' closedBall 0 1)) ∧
      ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
        (CapsTo (j₁ '' (U \ i₁ '' closedBall 0 1)) Y ↔ CapsTo U Y) := by
  obtain ⟨ho, hc, hn, htriv, hcap⟩ := h.transport hU hUc hUn hi
  refine ⟨hg.imp htriv fun ⟨Y, hY, hirr⟩ => ⟨Y, hcap Y hY, hirr⟩, fun Y hY =>
    ⟨fun hR => ?_, hcap Y⟩⟩
  rcases hg with ht | ⟨Y₀, hY₀, -⟩
  · exact absurd (hR.nonempty_homeomorph_of_trivial (htriv ht)) hY
  · exact hY₀.of_homeomorphic ((hcap Y₀ hY₀).unique ho hc hn hR)

variable {F : Set (Set A.carrier)}

private theorem cutComponent_contains_or_disjoint {U : Set A.carrier}
    (hU : U ∈ cutComponents F) {C : Set A.carrier} (hC : IsPreconnected C) (hsub : C ⊆ cut F) :
    C ⊆ U ∨ Disjoint C U := by
  by_cases hne : (C ∩ U).Nonempty
  · exact .inl (subset_of_mem_cutComponents hU hC hsub hne)
  · exact .inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne))

/-- The spheres and the pieces of a decomposition of the first summand in the sum. -/
theorem IsSumBy.side (h : IsSumBy i₁ i₂ j₁ j₂) [ConnectedSpace A.carrier]
    (hF : IsDecomposition F) (hi : range i₁ ⊆ cut F) :
    (∀ S ∈ F, IsBicollared (j₁ '' S) ∧ j₁ '' S ⊆ j₁ '' (i₁ '' closedBall 0 1)ᶜ) ∧
      InjOn (j₁ '' ·) F ∧ F.PairwiseDisjoint (j₁ '' ·) ∧
      (∀ U ∈ cutComponents F, IsOpen (j₁ '' (U \ i₁ '' closedBall 0 1)) ∧
        IsPreconnected (j₁ '' (U \ i₁ '' closedBall 0 1)) ∧
        (j₁ '' (U \ i₁ '' closedBall 0 1)).Nonempty ∧
        IsGoodPiece (j₁ '' (U \ i₁ '' closedBall 0 1)) ∧
        ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
          (CapsTo (j₁ '' (U \ i₁ '' closedBall 0 1)) Y ↔ CapsTo U Y)) ∧
      (cutComponents F).PairwiseDisjoint (fun U => j₁ '' (U \ i₁ '' closedBall 0 1)) ∧
      (⋃ U ∈ cutComponents F, j₁ '' (U \ i₁ '' closedBall 0 1)) =
        j₁ '' (i₁ '' closedBall 0 1)ᶜ \ ⋃₀ ((j₁ '' ·) '' F) := by
  have := A.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.locallyPathConnectedSpace
  have hBc : IsOpen (i₁ '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall _ _).image h.chart₁.continuous).isClosed.isOpen_compl
  have hsub : (i₁ '' closedBall 0 1)ᶜ ⊆ ({i₁ 0}ᶜ : Set A.carrier) := fun x hx e =>
    hx ⟨0, mem_closedBall_self zero_le_one, (mem_singleton_iff.1 e).symm⟩
  have hS : ∀ S ∈ F, S ⊆ (i₁ '' closedBall 0 1)ᶜ := fun S hS x hx hy =>
    hi (image_subset_range _ _ hy) ⟨S, hS, hx⟩
  have hinj : InjOn j₁ (i₁ '' closedBall 0 1)ᶜ := h.injOn₁.mono hsub
  have hdis : ∀ {s t : Set A.carrier}, s ⊆ (i₁ '' closedBall 0 1)ᶜ →
      t ⊆ (i₁ '' closedBall 0 1)ᶜ → Disjoint s t → Disjoint (j₁ '' s) (j₁ '' t) :=
    fun hs ht hd => hd.image hinj hs ht
  have hcon : IsPreconnected (range i₁) := isPreconnected_range h.chart₁.continuous
  refine ⟨fun S hSF => ⟨?_, image_mono (hS S hSF)⟩,
    fun S hSF T hTF e => (hinj.image_eq_image_iff (hS S hSF) (hS T hTF)).1 e,
    fun S hSF T hTF hne =>
      hdis (hS S hSF) (hS T hTF) (hF.isSphereFamily.pairwiseDisjoint hSF hTF hne),
    fun U hU => ?_, fun U hU V hV hne => hdis (sdiff_subset_compl _ _) (sdiff_subset_compl _ _)
      ((pairwiseDisjoint_cutComponents hU hV hne).mono sdiff_subset sdiff_subset), ?_⟩
  · obtain ⟨c, hc, hcS, hcU⟩ :=
      (hF.isSphereFamily.isBicollared S hSF).exists_collar_subset hBc (hS S hSF)
    refine ⟨j₁ ∘ c, ?_, ?_⟩
    · exact (h.piece₁.comp (IsOpenEmbedding.of_comp
        (fun q => (⟨c q, hsub (hcU ⟨q, rfl⟩)⟩ : ↥({i₁ 0}ᶜ : Set A.carrier)))
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal hc) :)
    · rw [← hcS, ← range_comp]
      rfl
  · have hUo := hF.isSphereFamily.isOpen_of_mem hU
    obtain ⟨hUc, hUn, -⟩ := cutComponents_spec hU
    have hor := cutComponent_contains_or_disjoint hU hcon hi
    obtain ⟨ho, hc, hn, -, -⟩ := h.transport hUo hUc hUn hor
    exact ⟨ho, hc, hn, h.transport_capped hUo hUc hUn hor (hF.isGoodPiece U hU)⟩
  · have hsU : ⋃₀ cutComponents F = cut F := sUnion_cutComponents
    ext y
    simp only [mem_iUnion, Set.mem_sdiff, exists_prop, sUnion_image]
    constructor
    · rintro ⟨U, hU, x, hx, rfl⟩
      refine ⟨⟨x, hx.2, rfl⟩, fun ⟨S, hSF, z, hz, e⟩ => (cutComponents_spec hU).2.2 hx.1 ?_⟩
      exact ⟨S, hSF, hinj (hS S hSF hz) hx.2 e ▸ hz⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨U, hU, hxU⟩ := hsU.superset fun ⟨S, hSF, hxS⟩ => hy ⟨S, hSF, x, hxS, rfl⟩
      exact ⟨U, hU, x, ⟨hxU, hx⟩, rfl⟩

/-- The neck of a connected sum, and the parts outside the two balls. -/
theorem IsSumBy.neck (h : IsSumBy i₁ i₂ j₁ j₂) :
    IsBicollared (j₁ '' (i₁ '' sphere 0 1)) ∧
      Disjoint (j₁ '' (i₁ '' closedBall 0 1)ᶜ) (j₂ '' (i₂ '' closedBall 0 1)ᶜ) ∧
      j₁ '' (i₁ '' closedBall 0 1)ᶜ ∪ j₂ '' (i₂ '' closedBall 0 1)ᶜ =
        (j₁ '' (i₁ '' sphere 0 1))ᶜ := by
  have := A.isTopologicalManifold.t2Space
  have hne : ∀ {X : Type u} [TopologicalSpace X] (i : E3 → X) {x : X},
      x ∈ (i '' closedBall 0 1)ᶜ → x ≠ i 0 :=
    fun i x hx e => hx ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  have hone : ∀ {y : E3}, ‖y‖ = 1 → EuclideanGeometry.inversion 0 1 y = y := fun {y} hy => by
    simp [inversion_eq_smul, hy]
  obtain ⟨r, hr, hrf, hrr⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  refine ⟨⟨j₁ ∘ i₁ ∘ r, ?_, ?_⟩, disjoint_left.2 ?_, ?_⟩
  · refine (h.piece₁.comp (IsOpenEmbedding.of_comp
      (fun q => (⟨i₁ (r q), fun e => ?_⟩ : ↥({i₁ 0}ᶜ : Set A.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (h.chart₁.comp hr)) :)
    exact hrr.subset ⟨q, rfl⟩ (h.chart₁.injective e)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨(x : E3), x.2, rfl⟩, by simp [hrf]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, by simp [hrf]⟩
  · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    obtain ⟨y, hy, hay, hby⟩ := h.exists_of_eq (hne i₁ ha) (hne i₂ hb) e.symm
    have h1 : 1 < ‖y‖ := not_le.1 fun hle => ha ⟨y, mem_closedBall_zero_iff.2 hle, hay.symm⟩
    have h2 : 1 < ‖EuclideanGeometry.inversion 0 1 y‖ := not_le.1 fun hle =>
      hb ⟨_, mem_closedBall_zero_iff.2 hle, hby.symm⟩
    rw [norm_inversion, lt_div_iff₀ (by linarith)] at h2
    linarith
  · ext z
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) ⟨_, ⟨y, hy, rfl⟩, e⟩
      · have hy0 : i₁ y ≠ i₁ 0 := fun e' => by simp [h.chart₁.injective e'] at hy
        exact ha ⟨y, sphere_subset_closedBall hy, h.injOn₁ hy0 (hne i₁ ha) e⟩
      · have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
        have hy0 : y ≠ 0 := fun e' => by simp [e'] at hy1
        rw [h.glue y hy0, hone hy1] at e
        exact hb ⟨y, sphere_subset_closedBall hy, h.injOn₂
          (fun e' => hy0 (h.chart₂.injective e')) (hne i₂ hb) e⟩
    · intro hz
      rcases h.cover.superset (mem_univ z) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · by_cases hab : a ∈ i₁ '' closedBall 0 1
        · obtain ⟨y, hy, rfl⟩ := hab
          have hy0 : y ≠ 0 := fun e' => ha (by rw [e']; rfl)
          have hy1 : ‖y‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun e' =>
            hz ⟨_, ⟨y, mem_sphere_zero_iff_norm.2 e', rfl⟩, rfl⟩
          refine .inr ⟨_, fun ⟨x, hx, e'⟩ => ?_, (h.glue y hy0).symm⟩
          rw [h.chart₂.injective e', mem_closedBall_zero_iff, norm_inversion,
            div_le_iff₀ (norm_pos_iff.2 hy0)] at hx
          linarith
        · exact .inl ⟨a, hab, rfl⟩
      · by_cases hbb : b ∈ i₂ '' closedBall 0 1
        · obtain ⟨y, hy, rfl⟩ := hbb
          have hy0 : y ≠ 0 := fun e' => hb (by rw [e']; rfl)
          have hy1 : ‖y‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun e' =>
            hz ⟨_, ⟨y, mem_sphere_zero_iff_norm.2 e', rfl⟩,
              (h.glue y hy0).trans (by rw [hone e'])⟩
          refine .inl ⟨_, fun ⟨x, hx, e'⟩ => ?_, (h.swap.glue y hy0).symm⟩
          rw [h.chart₁.injective e', mem_closedBall_zero_iff, norm_inversion,
            div_le_iff₀ (norm_pos_iff.2 hy0)] at hx
          linarith
        · exact .inr ⟨b, hbb, rfl⟩

private theorem ncard_union_capped {α β γ : Type*} {C : Set α} {D : Set β} (hC : C.Finite)
    (hD : D.Finite) {f : α → γ} {g : β → γ} (hf : InjOn f C) (hg : InjOn g D)
    (hd : Disjoint (f '' C) (g '' D)) (p : γ → Prop) :
    {r ∈ f '' C ∪ g '' D | p r}.ncard =
      {a ∈ C | p (f a)}.ncard + {b ∈ D | p (g b)}.ncard := by
  have h1 : {r ∈ f '' C ∪ g '' D | p r} = f '' {a ∈ C | p (f a)} ∪ g '' {b ∈ D | p (g b)} := by
    ext r; aesop
  rw [h1, ncard_union_eq (hd.mono (image_mono fun a ha => ha.1) (image_mono fun b hb => hb.1))
    ((hC.subset fun a ha => ha.1).image _) ((hD.subset fun b hb => hb.1).image _),
    (hf.mono fun a ha => ha.1).ncard_image, (hg.mono fun b hb => hb.1).ncard_image]

/-- Decompositions of the summands off the coordinates give one of the sum. -/
theorem IsSumBy.exists_decomposition (h : IsSumBy i₁ i₂ j₁ j₂) [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (hF : IsDecomposition F) {G : Set (Set B.carrier)}
    (hG : IsDecomposition G) (hiF : range i₁ ⊆ cut F) (hiG : range i₂ ⊆ cut G) :
    ∃ D : Set (Set P.carrier), IsDecomposition D ∧ excess D = excess F + excess G ∧
      ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
        capCount D Y = capCount F Y + capCount G Y := by
  classical
  have := A.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.locallyPathConnectedSpace
  have := B.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.locallyPathConnectedSpace
  have := P.isTopologicalManifold.t2Space
  obtain ⟨hSF, hinjF, hdF, hpF, hdpF, hcovF⟩ := h.side hF hiF
  obtain ⟨hSG, hinjG, hdG, hpG, hdpG, hcovG⟩ := h.swap.side hG hiG
  obtain ⟨hS, hAB, hcov⟩ := h.neck
  set S : Set P.carrier := j₁ '' (i₁ '' sphere 0 1)
  set R₁ : Set P.carrier := j₁ '' (i₁ '' closedBall 0 1)ᶜ
  set R₂ : Set P.carrier := j₂ '' (i₂ '' closedBall 0 1)ᶜ
  set F' : Set (Set P.carrier) := (j₁ '' ·) '' F
  set G' : Set (Set P.carrier) := (j₂ '' ·) '' G
  let f : Set A.carrier → Set P.carrier := fun U => j₁ '' (U \ i₁ '' closedBall 0 1)
  let g : Set B.carrier → Set P.carrier := fun U => j₂ '' (U \ i₂ '' closedBall 0 1)
  have hF' : ⋃₀ F' ⊆ R₁ := sUnion_subset (forall_mem_image.2 fun T hT => (hSF T hT).2)
  have hG' : ⋃₀ G' ⊆ R₂ := sUnion_subset (forall_mem_image.2 fun T hT => (hSG T hT).2)
  have hSR₁ : Disjoint S R₁ := disjoint_right.2 fun z hz => hcov.subset (.inl hz)
  have hSR₂ : Disjoint S R₂ := disjoint_right.2 fun z hz => hcov.subset (.inr hz)
  have hcross : ∀ T ∈ F', ∀ T' ∈ G', Disjoint T T' := fun T hT T' hT' =>
    hAB.mono ((subset_sUnion_of_mem hT).trans hF') ((subset_sUnion_of_mem hT').trans hG')
  have hfam : IsSphereFamily (insert S (F' ∪ G')) := by
    refine ⟨((hF.isSphereFamily.finite.image _).union (hG.isSphereFamily.finite.image _)).insert S,
      PairwiseDisjoint.insert ?_ fun T hT _ => ?_, forall_mem_insert.2 ⟨hS, ?_⟩⟩
    · rintro _ (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩) _ (⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩) hne
      · exact hdF hT hT' fun e => hne (by rw [e])
      · exact hcross _ (mem_image_of_mem _ hT) _ (mem_image_of_mem _ hT')
      · exact (hcross _ (mem_image_of_mem _ hT') _ (mem_image_of_mem _ hT)).symm
      · exact hdG hT hT' fun e => hne (by rw [e])
    · rcases hT with hT | hT
      · exact hSR₁.mono_right ((subset_sUnion_of_mem hT).trans hF')
      · exact hSR₂.mono_right ((subset_sUnion_of_mem hT).trans hG')
    · rintro _ (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
      exacts [(hSF T hT).1, (hSG T hT).1]
  have hfR : ∀ U ∈ cutComponents F, f U ⊆ R₁ := fun U _ => image_mono (sdiff_subset_compl _ _)
  have hgR : ∀ U ∈ cutComponents G, g U ⊆ R₂ := fun U _ => image_mono (sdiff_subset_compl _ _)
  have hfg : Disjoint (f '' cutComponents F) (g '' cutComponents G) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨U, hU, rfl⟩ ⟨V, hV, e⟩
    exact (hpF U hU).2.2.1.ne_empty (disjoint_self.1
      (hAB.mono (hfR U hU) ((le_of_eq e.symm).trans (hgR V hV))))
  have hfi : InjOn f (cutComponents F) := fun U hU V hV e => by
    by_contra hne
    exact (hpF U hU).2.2.1.ne_empty (disjoint_self.1
      ((hdpF hU hV hne).mono_right (le_of_eq e)))
  have hgi : InjOn g (cutComponents G) := fun U hU V hV e => by
    by_contra hne
    exact (hpG U hU).2.2.1.ne_empty (disjoint_self.1
      ((hdpG hU hV hne).mono_right (le_of_eq e)))
  have hcomp : cutComponents (insert S (F' ∪ G')) =
      f '' cutComponents F ∪ g '' cutComponents G := by
    refine cutComponents_eq_of_partition ?_ ?_ ?_ ?_ ?_
    · rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
      exacts [(hpF U hU).1, (hpG U hU).1]
    · rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
      exacts [(hpF U hU).2.1, (hpG U hU).2.1]
    · rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
      exacts [(hpF U hU).2.2.1, (hpG U hU).2.2.1]
    · rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) _ (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩) hne
      · exact hdpF hU hV fun e => hne (by rw [e])
      · exact hAB.mono (hfR U hU) (hgR V hV)
      · exact (hAB.mono (hfR V hV) (hgR U hU)).symm
      · exact hdpG hU hV fun e => hne (by rw [e])
    · rw [sUnion_union, sUnion_image, sUnion_image, hcovF, hcovG, cut, sUnion_insert, compl_union,
        ← hcov, sUnion_union]
      ext z
      constructor
      · rintro (⟨hz, hz'⟩ | ⟨hz, hz'⟩)
        · exact ⟨.inl hz, fun h => h.elim hz' fun h => disjoint_left.1 hAB hz (hG' h)⟩
        · exact ⟨.inr hz, fun h => h.elim (fun h => disjoint_left.1 hAB (hF' h) hz) hz'⟩
      · rintro ⟨hz | hz, hz'⟩
        · exact .inl ⟨hz, fun h => hz' (.inl h)⟩
        · exact .inr ⟨hz, fun h => hz' (.inr h)⟩
  refine ⟨insert S (F' ∪ G'), ⟨hfam, ?_⟩, ?_, fun Y hY => ?_⟩
  · rw [hcomp]
    rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
    exacts [(hpF U hU).2.2.2.1, (hpG U hU).2.2.2.1]
  · have hFGd : Disjoint F' G' := by
      refine disjoint_left.2 fun T hT hT' => ?_
      obtain ⟨U, hU, rfl⟩ := hT
      exact ((hF.isSphereFamily.isBicollared U hU).isConnected.nonempty.image j₁).ne_empty
        (disjoint_self.1 (hcross _ (mem_image_of_mem _ hU) _ hT'))
    have hSn : S ∉ F' ∪ G' := by
      rintro (hT | hT)
      · exact hS.isConnected.nonempty.ne_empty
          (disjoint_self.1 (hSR₁.mono_right ((subset_sUnion_of_mem hT).trans hF')))
      · exact hS.isConnected.nonempty.ne_empty
          (disjoint_self.1 (hSR₂.mono_right ((subset_sUnion_of_mem hT).trans hG')))
    have hFf := hF.isSphereFamily.finite.image (j₁ '' ·)
    have hGf := hG.isSphereFamily.finite.image (j₂ '' ·)
    simp only [excess]
    rw [hcomp, ncard_insert_of_notMem hSn (hFf.union hGf), ncard_union_eq hFGd hFf hGf,
      ncard_union_eq hfg (hF.isSphereFamily.finite_cutComponents.image f)
        (hG.isSphereFamily.finite_cutComponents.image g),
      hinjF.ncard_image, hinjG.ncard_image, hfi.ncard_image, hgi.ncard_image]
    push_cast
    ring
  · simp only [capCount]
    rw [hcomp, ncard_union_capped hF.isSphereFamily.finite_cutComponents
      hG.isSphereFamily.finite_cutComponents hfi hgi hfg]
    congr 2 <;> ext U <;>
      simp only [mem_ofPred_eq, and_congr_right_iff]
    exacts [fun hU => (hpF U hU).2.2.2.2 Y hY, fun hU => (hpG U hU).2.2.2.2 Y hY]

/-- Near each coordinate centre an interior point lies off a finite family of spheres. -/
theorem IsSphereFamily.exists_mem_cut {X : OrientedManifold.{u} 3} {D : Set (Set X.carrier)}
    (hD : IsSphereFamily D) {i : E3 → X.carrier} (hi : IsOpenEmbedding i) :
    ∃ q ∈ manifoldInterior 3 X.carrier, q ∈ cut D := by
  have := X.isTopologicalManifold.t2Space
  by_cases h0 : i 0 ∈ cut D
  · exact ⟨i 0, mem_manifoldInterior_of_chart hi 0, h0⟩
  obtain ⟨T, hT, hxT⟩ := not_not.1 h0
  obtain ⟨c, hc, hcT, hcD⟩ := hD.exists_collar hT
  obtain ⟨x, hx⟩ := hcT.superset hxT
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c (x, t) ∈ range i :=
    nhdsWithin_le_nhds (((hc.continuous.comp (by fun_prop : Continuous fun t : ℝ => (x, t)))
      ).continuousAt.preimage_mem_nhds (hi.isOpen_range.mem_nhds ⟨0, hx.symm⟩))
  obtain ⟨t, ⟨y, hy⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨c (x, t), hy ▸ mem_manifoldInterior_of_chart hi y, ?_⟩
  exact collar_mem_cut hc hcT hcD x ht

/-- Decompositions of two summands give one of their connected sum. -/
theorem exists_decomposition_of_isConnectedSum (h : TopManifold.IsConnectedSum A B P)
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] (hF : IsDecomposition F)
    {G : Set (Set B.carrier)} (hG : IsDecomposition G) :
    ∃ D : Set (Set P.carrier), IsDecomposition D ∧ excess D = excess F + excess G ∧
      ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
        capCount D Y = capCount F Y + capCount G Y := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  obtain ⟨k₁, k₂, l₁, l₂, hs⟩ := exists_isSumBy h
  obtain ⟨q, hqi, hq⟩ := hF.isSphereFamily.exists_mem_cut hs.chart₁
  obtain ⟨r, hri, hr⟩ := hG.isSphereFamily.exists_mem_cut hs.chart₂
  obtain ⟨k₁', l₁', hs', rfl⟩ := hs.moveTo hqi
  obtain ⟨k₂', l₂', hs'', rfl⟩ := hs'.swap.moveTo hri
  obtain ⟨m₁, m₂, n₁, n₂, hm, hm₁, hm₂⟩ :=
    hs''.swap.exists_small hF.isSphereFamily.isOpen_cut hq hG.isSphereFamily.isOpen_cut hr
  exact hm.exists_decomposition hF hG hm₁ hm₂

open scoped Classical in
/-- The decomposition of a single irreducible manifold or product of circle and sphere. -/
private theorem exists_decomposition_single {N : OrientedManifold.{u} 3} [CompactSpace N.carrier]
    [ConnectedSpace N.carrier] (hP : Manifold3.IsIrreducible N.carrier ∨
      Nonempty (N.carrier ≃ₜ Circle × S2)) :
    ∃ F : Set (Set N.carrier), IsDecomposition F ∧
      excess F = (if Manifold3.IsIrreducible N.carrier then 0 else 1) ∧
      ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) → capCount F Y =
        if Manifold3.IsIrreducible N.carrier ∧ N.Homeomorphic Y then 1 else 0 := by
  by_cases hirr : Manifold3.IsIrreducible N.carrier
  · have hN := N.isTopologicalManifold
    have hcomp : cutComponents (∅ : Set (Set N.carrier)) = {univ} :=
      cutComponents_eq_of_partition (by rintro _ rfl; exact isOpen_univ)
        (by rintro _ rfl; exact isPreconnected_univ) (by rintro _ rfl; exact univ_nonempty)
        (pairwise_singleton _ _) (by simp [cut])
    have hcap : CapsTo (univ : Set N.carrier) N :=
      ⟨‹_›, id, ⟨isOpen_univ.isOpenEmbedding_subtypeVal, by simp⟩,
        preservesOn_id hN _ isOpen_univ⟩
    refine ⟨∅, ⟨⟨finite_empty, pairwiseDisjoint_empty, by simp⟩, ?_⟩, ?_, fun Y _ => ?_⟩
    · rw [hcomp]
      rintro _ rfl
      exact .inr ⟨N, hcap, hirr⟩
    · simp [excess, hcomp, hirr]
    · by_cases hY : N.Homeomorphic Y
      · rw [if_pos ⟨hirr, hY⟩, capCount, hcomp, ncard_eq_one]
        exact ⟨univ, by ext U; simpa using fun e => e ▸ hcap.of_homeomorphic hY⟩
      · rw [if_neg fun e => hY e.2, capCount, hcomp]
        refine (ncard_eq_zero ((finite_singleton _).subset fun U hU => hU.1)).2
          (eq_empty_of_forall_notMem ?_)
        rintro _ ⟨rfl, hc⟩
        exact hY (hcap.unique isOpen_univ isPreconnected_univ univ_nonempty hc)
  · obtain ⟨Φ⟩ := hP.resolve_left hirr
    obtain ⟨F, hF, he, hcount⟩ := exists_decomposition_of_circle_prod_sphere Φ
    exact ⟨F, hF, by rw [he, if_neg hirr], fun Y hY => by
      rw [hcount Y hY, if_neg fun e => hirr e.1]⟩

open scoped Classical in
/-- A sum of irreducible manifolds and products of circle and sphere has a decomposition which
counts the products by its excess and the irreducible summands by their cappings. -/
theorem exists_decomposition_of_isIterated : ∀ (L : List (OrientedManifold.{u} 3))
    (M : OrientedManifold.{u} 3) [CompactSpace M.carrier] [ConnectedSpace M.carrier], L ≠ [] →
    (∀ P ∈ L, Manifold3.IsIrreducible P.carrier ∨ Nonempty (P.carrier ≃ₜ Circle × S2)) →
    IsIteratedConnectedSum L M →
    ∃ F : Set (Set M.carrier), IsDecomposition F ∧
      excess F = L.countP (fun P => ¬ Manifold3.IsIrreducible P.carrier) ∧
      ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) → capCount F Y =
        L.countP fun P => Manifold3.IsIrreducible P.carrier ∧ P.Homeomorphic Y
  | [], _, _, _, h, _, _ => absurd rfl h
  | [N], M, _, _, _, hP, ⟨e, he⟩ => by
    have := e.symm.compactSpace
    have := e.symm.surjective.connectedSpace e.symm.continuous
    obtain ⟨F, hF, hex, hcount⟩ := exists_decomposition_single (hP N (List.mem_singleton.2 rfl))
    obtain ⟨hF', hex', hcount'⟩ := hF.image e he
    refine ⟨_, hF', ?_, fun Y hY => ?_⟩
    · rw [hex', hex, List.countP_singleton]
      by_cases hN : Manifold3.IsIrreducible N.carrier <;> simp [hN]
    · rw [hcount' Y, hcount Y hY, List.countP_singleton]
      simp only [decide_eq_true_eq]
  | N :: N' :: L, M, _, _, _, hP, ⟨K, hK, hsum⟩ => by
    obtain ⟨⟨hNc, hNcc⟩, hKc, hKcc⟩ := compactSpace_connectedSpace_summands hsum
    obtain ⟨F, hF, hex, hcount⟩ := exists_decomposition_single (hP N (List.mem_cons_self ..))
    obtain ⟨G, hG, hexG, hcountG⟩ := exists_decomposition_of_isIterated (N' :: L) K
      (List.cons_ne_nil _ _) (fun P hP' => hP P (List.mem_cons_of_mem _ hP')) hK
    obtain ⟨D, hD, hexD, hcountD⟩ := exists_decomposition_of_isConnectedSum hsum hF hG
    refine ⟨D, hD, ?_, fun Y hY => ?_⟩
    · rw [hexD, hex, hexG, List.countP_cons (a := N)]
      simp only [decide_eq_true_eq]
      push_cast
      split_ifs <;> first | contradiction | ring
    · rw [hcountD Y hY, hcount Y hY, hcountG Y hY, List.countP_cons (a := N)]
      simp only [decide_eq_true_eq]
      omega

end KneserMilnor
