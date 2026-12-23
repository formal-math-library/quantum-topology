/-
Finite generation of the homology of an infinite cyclic covering of a finite covering of a
complement.
-/
import Canon.Lemmas.CyclicCover.FiniteChart
import Mathlib.Topology.Homotopy.Lifting

/-!
# Infinite cyclic coverings of finite coverings of complements

Let `Z` be a subset of a compact Hausdorff space `M`, locally cut out in charts by finitely many
convex sets, the charts having values in a convex subset of a normed space (a half-space, at the
boundary of a manifold).  Let `r : Y' → Zᶜ` be a covering with finite fibres and `p : E → Y'` a
quotient covering for an action of the integers.  Then the homology of `E` is shift finitely
generated: over a contractible open set the finite covering is a finite disjoint union of
contractible open sets, so the Mayer–Vietoris induction of
`Canon.Lemmas.CyclicCover.FiniteInduction` applies.

## Main results

* `CassonGordon.exists_isSimpleOpen_sections`: a finite covering over a contractible open set.
* `CassonGordon.isShiftFiniteNear_of_chart`: finite generation near a compact subset of a chart.
-/

open CategoryTheory AlgebraicTopology CyclicCovering Set Topology

namespace CassonGordon

variable {E Y Y' : Type} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace Y']
  [LocallyPathConnectedSpace Y] {r : Y' → Y}

omit [TopologicalSpace E] in
/-- Over a contractible open set, a covering with finite fibres is the disjoint union of finitely
many contractible open sets. -/
theorem exists_isSimpleOpen_sections (hr : IsCoveringMap r) (hfin : ∀ y, (r ⁻¹' {y}).Finite)
    {W : Set Y} (hW : IsSimpleOpen W) :
    ∃ s : Finset (Set Y'), (∀ G ∈ s, IsSimpleOpen G) ∧
      (∀ G ∈ s, ∀ G' ∈ s, G ≠ G' → G ∩ G' = ∅) ∧ r ⁻¹' W = ⋃₀ (s : Set (Set Y')) := by
  classical
  have := hW.2
  have := hW.1.locallyPathConnectedSpace
  obtain ⟨w₀⟩ : Nonempty ↥W := inferInstance
  -- the section through each point of the fibre
  have hσ : ∀ y : ↥(r ⁻¹' {(w₀ : Y)}), ∃! F : C(↥W, Y'),
      F w₀ = y ∧ r ∘ F = (Subtype.val : ↥W → Y) := fun y =>
    hr.existsUnique_continuousMap_lifts ⟨Subtype.val, continuous_subtype_val⟩ w₀ y.1 y.2
  choose σ hσ using fun y => (hσ y).exists
  have hopen : ∀ y, IsOpenEmbedding (σ y) := fun y =>
    hr.isLocalHomeomorph.isOpenEmbedding_of_comp
      ((hσ y).2.symm ▸ hW.1.isOpenEmbedding_subtypeVal) (σ y).continuous
  have hsame : ∀ y y' w, σ y w = σ y' w → σ y = σ y' := fun y y' w h =>
    DFunLike.coe_injective
      (hr.eq_of_comp_eq (σ y).continuous (σ y').continuous ((hσ y).2.trans (hσ y').2.symm) w h)
  have hmem : ∀ y w, r (σ y w) = w := fun y w => congrFun (hσ y).2 w
  have := (hfin (w₀ : Y)).fintype
  refine ⟨Finset.univ.image fun y => range (σ y), fun G hG => ?_, ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨(hopen y).isOpen_range, (hopen y).isEmbedding.toHomeomorph.symm.contractibleSpace⟩
  · intro G hG G' hG' hne
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hG'
    refine eq_empty_of_forall_notMem fun z hz => hne ?_
    obtain ⟨⟨w, rfl⟩, w', hw'⟩ := hz
    obtain rfl : w' = w := Subtype.ext ((hmem y' w').symm.trans
      ((congrArg r hw').trans (hmem y w)))
    rw [hsame y y' w' hw'.symm]
  · ext z
    simp only [mem_preimage, Finset.coe_image, Finset.coe_univ, image_univ, sUnion_range,
      mem_iUnion, mem_range]
    refine ⟨fun hz => ?_, fun ⟨y, w, h⟩ => h ▸ (hmem y w).symm ▸ w.2⟩
    -- the section through `z` is one of them
    obtain ⟨F, ⟨hF, hF'⟩, -⟩ := hr.existsUnique_continuousMap_lifts
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, Y)) ⟨r z, hz⟩ z rfl
    let y : ↥(r ⁻¹' {(w₀ : Y)}) := ⟨F w₀, congrFun hF' w₀⟩
    have h : σ y = F := DFunLike.coe_injective
      (hr.eq_of_comp_eq (σ y).continuous F.continuous ((hσ y).2.trans hF'.symm) w₀ (hσ y).1)
    exact ⟨y, ⟨r z, hz⟩, by rw [h, hF]⟩

variable [AddAction ℤ E] {p : E → Y'}

/-- The part of an infinite cyclic covering over the preimage, in a finite covering, of a
contractible open set has shift finitely generated homology. -/
theorem isShiftFinite_preimage_of_isSimpleOpen (hp : IsAddQuotientCoveringMap p ℤ)
    (hr : IsCoveringMap r) (hfin : ∀ y, (r ⁻¹' {y}).Finite) {W : Set Y} (hW : IsSimpleOpen W) :
    IsShiftFinite hp (r ⁻¹' W) := by
  classical
  obtain ⟨s, hs, hdisj, e⟩ := exists_isSimpleOpen_sections hr hfin hW
  rw [e]
  refine isShiftFinite_sUnion hp (𝒢 := insert ∅ (s : Set (Set Y'))) ?_ ?_ s (subset_insert _ _)
  · rintro G (rfl | hG)
    · exact ⟨isOpen_empty, isShiftFinite_empty hp⟩
    · exact ⟨(hs G hG).1, isShiftFinite_of_isSimpleOpen hp (hs G hG)⟩
  · rintro G (rfl | hG) G' hG'
    · exact Or.inl (empty_inter G')
    · rcases hG' with rfl | hG'
      · exact Or.inl (inter_empty G)
      · rcases eq_or_ne G G' with rfl | hne
        · exact Or.inr (by rwa [inter_self])
        · exact Or.inl (hdisj G hG G' hG' hne)

end CassonGordon

namespace CassonGordon

variable {E Y' M : Type} [TopologicalSpace E] [TopologicalSpace Y'] [TopologicalSpace M]
  [AddAction ℤ E] {Z : Set M} [LocallyPathConnectedSpace ↥Zᶜ] {r : Y' → ↥Zᶜ} {p : E → Y'}
  {H : Type*} [TopologicalSpace H] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Finite generation near a compact subset of the domain of a chart** with values in a convex
subset of a normed space, in which `Z` is cut out by finitely many convex open sets. -/
theorem isShiftFiniteNear_of_chart (hp : IsAddQuotientCoveringMap p ℤ) (hr : IsCoveringMap r)
    (hfin : ∀ y, (r ⁻¹' {y}).Finite) (Φ : OpenPartialHomeomorph M H) {ι : H → F}
    (hι : IsEmbedding ι) (hconv : Convex ℝ (range ι)) (𝒪 : Finset (Set F))
    (h𝒪 : ∀ O ∈ 𝒪, IsOpen O ∧ Convex ℝ O)
    (hΦ : Φ '' (Φ.source ∩ Z) = Φ.target \ ι ⁻¹' ⋃₀ (𝒪 : Set (Set F))) {L : Set M}
    (hL : IsCompact L) (hLs : L ⊆ Φ.source) :
    IsShiftFiniteNear hp (fun y => ((r y : ↥Zᶜ) : M)) L := by
  classical
  refine isShiftFiniteNear_of_forall_exists_isShiftFinite hp _ fun N hN hLN => ?_
  have hT : IsOpen (Φ.target ∩ Φ.symm ⁻¹' N) := Φ.isOpen_inter_preimage_symm hN
  obtain ⟨O', hO', hOT⟩ := hι.isInducing.isOpen_iff.1 hT
  have hLT : ι '' (Φ '' L) ⊆ O' := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change Φ x ∈ ι ⁻¹' O'
    rw [hOT]
    exact ⟨Φ.map_source (hLs hx), by rw [mem_preimage, Φ.left_inv (hLs hx)]; exact hLN hx⟩
  have hball : ∀ c ∈ ι '' (Φ '' L), ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball c ρ ⊆ O' :=
    fun c hc => Metric.isOpen_iff.1 hO' c (hLT hc)
  choose! ρ hρ hρO using hball
  obtain ⟨t, htL, ht⟩ := ((hL.image_of_continuousOn (Φ.continuousOn.mono hLs)).image
    hι.continuous).elim_nhds_subcover (fun c => Metric.ball c (ρ c))
      fun c hc => Metric.ball_mem_nhds c (hρ c hc)
  have hball : ∀ c ∈ t, ∀ h : H, ι h ∈ Metric.ball c (ρ c) → h ∈ Φ.target ∧ Φ.symm h ∈ N :=
    fun c hc h hh => (Set.ext_iff.1 hOT h).1 (hρO c (htL c hc) hh)
  let B : Set F → Set ↥Zᶜ := fun C => Subtype.val ⁻¹' (Φ.source ∩ Φ ⁻¹' (ι ⁻¹' C))
  refine ⟨Φ.source ∩ Φ ⁻¹' (ι ⁻¹' ⋃ c ∈ t, Metric.ball c (ρ c)), Φ.isOpen_inter_preimage
    ((isOpen_biUnion fun c _ => Metric.isOpen_ball).preimage hι.continuous),
    fun x hx => ⟨hLs hx, ht (mem_image_of_mem ι (mem_image_of_mem Φ hx))⟩, ?_, ?_⟩
  · rintro x ⟨hxs, hx⟩
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    simpa only [Φ.left_inv hxs] using (hball c hc _ hxc).2
  -- the class of the preimages of the convex sets that miss the image of `Z`
  let 𝒢 : Set (Set Y') := {G | ∃ C : Set F, Convex ℝ C ∧ IsOpen (ι ⁻¹' C) ∧ C ⊆ range ι ∧
    ι ⁻¹' C ⊆ Φ.target ∧ Disjoint (ι ⁻¹' C) (Φ '' (Φ.source ∩ Z)) ∧ G = r ⁻¹' B C}
  have h𝒢 : ∀ G ∈ 𝒢, IsOpen G ∧ IsShiftFinite hp G := by
    rintro _ ⟨C, hC, hCo, hCr, hCt, hCZ, rfl⟩
    have hBo : IsOpen (B C) :=
      (Φ.isOpen_inter_preimage hCo).preimage continuous_subtype_val
    refine ⟨hBo.preimage hr.continuous, ?_⟩
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp only [B, preimage_empty, inter_empty]
      exact isShiftFinite_empty hp
    refine isShiftFinite_preimage_of_isSimpleOpen hp hr hfin ⟨hBo, ?_⟩
    -- `B C` is homeomorphic to the convex set `C`
    have := hC.contractibleSpace hne
    have hmem : ∀ h : ↥(ι ⁻¹' C), Φ.symm (h : H) ∈ Zᶜ := fun h hz =>
      Set.disjoint_left.1 hCZ h.2 ⟨_, ⟨Φ.map_target (hCt h.2), hz⟩, Φ.right_inv (hCt h.2)⟩
    let e₁ : ↥(B C) ≃ₜ ↥(ι ⁻¹' C) :=
      { toFun := fun y => ⟨Φ ((y : ↥Zᶜ) : M), y.2.2⟩
        invFun := fun h => ⟨⟨Φ.symm (h : H), hmem h⟩, Φ.map_target (hCt h.2), by
          rw [mem_preimage, Φ.right_inv (hCt h.2)]
          exact h.2⟩
        left_inv := fun y => Subtype.ext (Subtype.ext (Φ.left_inv y.2.1))
        right_inv := fun h => Subtype.ext (Φ.right_inv (hCt h.2))
        continuous_toFun := (Φ.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2.1).subtype_mk _
        continuous_invFun := ((Φ.continuousOn_symm.comp_continuous continuous_subtype_val
          fun h => hCt h.2).subtype_mk _).subtype_mk _ }
    have e₂ : ι '' (ι ⁻¹' C) = C := image_preimage_eq_of_subset hCr
    exact ((e₁.trans (hι.homeomorphImage (ι ⁻¹' C))).trans
      (Homeomorph.setCongr e₂)).contractibleSpace
  have hinter : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∩ G' ∈ 𝒢 := by
    rintro _ ⟨C, hC, hCo, hCr, hCt, hCZ, rfl⟩ _ ⟨C', hC', hCo', -, -, -, rfl⟩
    refine ⟨C ∩ C', hC.inter hC', hCo.inter hCo', inter_subset_left.trans hCr,
      inter_subset_left.trans hCt, hCZ.mono_left inter_subset_left, ?_⟩
    ext y
    simp only [B, mem_inter_iff, mem_preimage]
    tauto
  let s : Finset (Set Y') := (t ×ˢ 𝒪).image fun cO =>
    r ⁻¹' B (Metric.ball cO.1 (ρ cO.1) ∩ cO.2 ∩ range ι)
  have hs : (s : Set (Set Y')) ⊆ 𝒢 := by
    intro G hG
    obtain ⟨⟨c, O⟩, hcO, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hG)
    obtain ⟨hc, hO⟩ := Finset.mem_product.1 hcO
    refine ⟨Metric.ball c (ρ c) ∩ O ∩ range ι,
      ((convex_ball c (ρ c)).inter (h𝒪 O hO).2).inter hconv, ?_, inter_subset_right,
      fun h hh => (hball c hc h hh.1.1).1, ?_, rfl⟩
    · simp only [preimage_inter, preimage_range, inter_univ]
      exact (Metric.isOpen_ball.preimage hι.continuous).inter
        ((h𝒪 O hO).1.preimage hι.continuous)
    · rw [hΦ, Set.disjoint_left]
      rintro h ⟨⟨-, hhO⟩, -⟩ ⟨-, hh⟩
      exact hh (mem_sUnion.2 ⟨O, Finset.mem_coe.2 hO, hhO⟩)
  have e : (fun y => ((r y : ↥Zᶜ) : M)) ⁻¹'
      (Φ.source ∩ Φ ⁻¹' (ι ⁻¹' ⋃ c ∈ t, Metric.ball c (ρ c))) = ⋃₀ (s : Set (Set Y')) := by
    ext y
    constructor
    · rintro ⟨hys, hy⟩
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
      have hyO : ι (Φ (r y : M)) ∈ ⋃₀ (𝒪 : Set (Set F)) := by
        by_contra hcon
        obtain ⟨z, ⟨hzs, hzZ⟩, hz⟩ : Φ (r y : M) ∈ Φ '' (Φ.source ∩ Z) := by
          rw [hΦ]
          exact ⟨Φ.map_source hys, hcon⟩
        have hzy : z = (r y : M) := Φ.injOn hzs hys hz
        exact (r y).2 (hzy ▸ hzZ)
      obtain ⟨O, hO, hyO⟩ := mem_sUnion.1 hyO
      exact mem_sUnion.2 ⟨r ⁻¹' B (Metric.ball c (ρ c) ∩ O ∩ range ι),
        Finset.mem_coe.2 (Finset.mem_image.2 ⟨(c, O),
          Finset.mem_product.2 ⟨hc, Finset.mem_coe.1 hO⟩, rfl⟩),
        hys, ⟨hyc, hyO⟩, mem_range_self _⟩
    · intro hy
      obtain ⟨G, hG, hyG⟩ := mem_sUnion.1 hy
      obtain ⟨⟨c, O⟩, hcO, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hG)
      exact ⟨hyG.1, mem_iUnion₂.2 ⟨c, (Finset.mem_product.1 hcO).1, hyG.2.1.1⟩⟩
  rw [e]
  exact isShiftFinite_sUnion hp h𝒢 hinter s hs

end CassonGordon
