/-
Collapsible pieces in the interior of a four-manifold with boundary go into balls.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.StoreySqueeze
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.Port.Manifold.Interior.Model

/-!
# Squeezing pieces in the interior

The interior of a manifold with boundary is the image of a manifold without boundary under an
open embedding which is a local diffeomorphism. Arc unions, squeezes and collapsible sets in the
image are pulled back along it, and a diffeomorphism with compact support is pushed forward. So
pieces in the interior whose loops die are carried into balls by a diffeomorphism of the whole
manifold.

## Main results

* `DiscEmbedding.IsArcUnion.preimage`, `DiscEmbedding.SqueezesOnto.preimage`,
  `DiscEmbedding.IsGraphCollapsible.preimage`: pullbacks along an open embedding which is a local
  diffeomorphism.
* `DiscEmbedding.exists_isotopy_mapsTo_balls_halfSpace`: the pieces go into the balls.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : X → M}

/-- An arc union in the image is the image of one. -/
theorem IsArcUnion.preimage (hι : IsLocalDiffeomorph I J ∞ ι) (he : IsOpenEmbedding ι) {A : Set M}
    (hA : IsArcUnion J A) (hAr : A ⊆ range ι) : IsArcUnion I (ι ⁻¹' A) := by
  classical
  obtain ⟨V, n, γ, hV, hγ, hreg, hend, hfin, rfl⟩ := hA
  have hmem : ∀ k s, γ k s ∈ range ι := fun k s => hAr (Or.inr (mem_iUnion.2 ⟨k, hend k s⟩))
  choose δ hδ using hmem
  have hδc : ∀ k, Continuous (δ k) := fun k =>
    he.isInducing.continuous_iff.2 (by simpa only [comp_def, hδ] using (hγ k).continuous)
  have hcomp : ∀ k, ι ∘ δ k = γ k := fun k => funext (hδ k)
  have hδs : ∀ k, ContMDiff 𝓘(ℝ) I ∞ (δ k) := fun k s =>
    (hι (δ k s)).contMDiffAt_of_comp_o' (hδc k).continuousAt (by rw [hcomp]; exact hγ k s)
  have himg : ∀ k, ι ⁻¹' (γ k '' Icc 0 1) = δ k '' Icc 0 1 := fun k => by
    ext x
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, hs, he.injective ((hδ k s).trans hx)⟩,
      fun ⟨s, hs, hx⟩ => ⟨s, hs, by rw [← hx, hδ]⟩⟩
  refine ⟨ι ⁻¹' V, n, δ, hV.preimage he.injective.injOn, hδs, fun k s hs => ?_,
    fun k s => himg k ▸ (show ι (δ k s) ∈ γ k '' Icc 0 1 from (hδ k s).symm ▸ hend k s), ?_, ?_⟩
  · have h := hreg k s hs
    rw [← hcomp k, mfderiv_comp s ((hι (δ k s)).contMDiffAt.mdifferentiableAt (by simp))
      ((hδs k s).mdifferentiableAt (by simp))] at h
    exact Injective.of_comp h
  · refine hfin.subset ?_
    rintro p ⟨hp, p', hp', hne, h⟩
    exact ⟨hp, p', hp', hne, by rw [← hδ, ← hδ, h]⟩
  · simp only [preimage_union, preimage_iUnion, himg]

/-- A squeeze inside the image is the image of one. -/
theorem SqueezesOnto.preimage (hι : IsLocalDiffeomorph I J ∞ ι) (he : IsOpenEmbedding ι)
    {K L : Set M} (hK : K ⊆ range ι) (hLK : L ⊆ K) (hsq : SqueezesOnto J K L) :
    SqueezesOnto I (ι ⁻¹' K) (ι ⁻¹' L) := by
  intro U hU hLU V hV hKV
  obtain ⟨ψ, hψ, h0, ⟨C, hC, hCV, hfix⟩, hmap⟩ := hsq (ι '' U) (he.isOpenMap U hU)
    (fun x hx => by
      obtain ⟨y, rfl⟩ := hK (hLK hx)
      exact mem_image_of_mem ι (hLU hx))
    (ι '' V) (he.isOpenMap V hV) fun x hx => by
      obtain ⟨y, rfl⟩ := hK hx.1
      exact mem_image_of_mem ι (hKV hx)
  have hCr : C ⊆ range ι := fun x hx => image_subset_range ι V (hCV hx).1
  have hfix' : ∀ t, ∀ x ∉ C, (ψ t).symm x = x := fun t x hx => by
    conv_lhs => rw [← hfix t x hx]
    exact (ψ t).symm_apply_apply x
  have hrange : ∀ t y, ∃ z, ι z = ψ t (ι y) := fun t y => by_contra fun hn =>
    hn ⟨y, ((ψ t).injective (hfix t _ fun h => hn (hCr h))).symm⟩
  have hrange' : ∀ t y, ∃ z, ι z = (ψ t).symm (ι y) := fun t y => by_contra fun hn =>
    hn ⟨y, ((ψ t).symm.injective (hfix' t _ fun h => hn (hCr h))).symm⟩
  choose f hf using hrange
  choose g hg using hrange'
  have hfs : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × X => f p.1 p.2 := by
    have hc : ContMDiff (𝓘(ℝ).prod I) J ∞ fun p : ℝ × X => ψ p.1 (ι p.2) :=
      hψ.comp (contMDiff_fst.prodMk (hι.contMDiff.comp contMDiff_snd))
    exact fun p => (hι _).contMDiffAt_of_comp_o'
      (he.isInducing.continuousAt_iff.2 (by simpa only [comp_def, hf] using hc.continuous.continuousAt))
      (by simpa only [comp_def, hf] using hc p)
  have hgs : ∀ t, ContMDiff I I ∞ (g t) := fun t => by
    have hc : ContMDiff I J ∞ fun y => (ψ t).symm (ι y) :=
      (ψ t).symm.contMDiff.comp hι.contMDiff
    exact fun p => (hι _).contMDiffAt_of_comp_o'
      (he.isInducing.continuousAt_iff.2 (by simpa only [comp_def, hg] using hc.continuous.continuousAt))
      (by simpa only [comp_def, hg] using hc p)
  let φ : ℝ → X ≃ₘ⟮I, I⟯ X := fun t =>
    { toFun := f t
      invFun := g t
      left_inv := fun y => he.injective (by rw [hg, hf, Diffeomorph.symm_apply_apply])
      right_inv := fun y => he.injective (by rw [hf, hg, Diffeomorph.apply_symm_apply])
      contMDiff_toFun := hfs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hgs t }
  refine ⟨φ, hfs, fun y => he.injective (show ι (f 0 y) = ι y by rw [hf, h0]),
    ⟨ι ⁻¹' C, he.isInducing.isCompact_preimage' hC hCr, fun y hy => ⟨?_, (hCV hy).2⟩,
      fun t y hy => he.injective (show ι (f t y) = ι y by rw [hf, hfix t _ hy])⟩, fun y hy => ?_⟩
  · obtain ⟨z, hz, hzy⟩ := (hCV hy).1
    exact he.injective hzy ▸ hz
  · obtain ⟨z, hz, hzy⟩ := hmap hy
    show f 1 y ∈ U
    exact (he.injective (hzy.trans (hf 1 y).symm) : z = f 1 y) ▸ hz

/-- A set of the image, collapsible from its free edges, is the image of one. -/
theorem IsGraphCollapsible.preimage (hι : IsLocalDiffeomorph I J ∞ ι) (he : IsOpenEmbedding ι)
    {K R : Set M} (hK : K ⊆ range ι) (hcol : IsGraphCollapsible J K R) :
    IsGraphCollapsible I (ι ⁻¹' K) (ι ⁻¹' R) := by
  intro F hF hFR
  obtain ⟨L, hL, hLK, hFL, hsq⟩ := hcol (ι '' F) (hF.image ι) (image_subset_iff.2 hFR)
  exact ⟨ι ⁻¹' L, hL.preimage hι he (hLK.trans hK), preimage_mono hLK,
    image_subset_iff.1 hFL, hsq.preimage hι he hK hLK⟩

variable [T2Space M]

/-- A diffeomorphism with compact support inside a set, carried forward. -/
private theorem exists_diffeomorph_image (hι : IsLocalDiffeomorph I J ∞ ι) (hinj : Injective ι)
    {U : Set X} {h : X → X} (hh : Canon.IsIsotopicToIdIn I U h) :
    ∃ g : M ≃ₘ⟮J, J⟯ M, (∃ L, IsCompact L ∧ L ⊆ ι '' U ∧ ∀ x ∉ L, g x = x) ∧
      ∀ y, g (ι y) = ι (h y) := by
  obtain ⟨Φ, -, -, -, rfl, C, hC, hCU, hfix⟩ := hh
  have hCc : IsCompact (ι '' C) := hC.image hι.contMDiff.continuous
  have hfix' : ∀ y ∉ C, (Φ 1).symm y = y := fun y hy => by
    conv_lhs => rw [← hfix 1 y hy]
    exact (Φ 1).symm_apply_apply y
  refine ⟨
    { toFun := Manifold.collarConj ι (Φ 1)
      invFun := Manifold.collarConj ι (Φ 1).symm
      left_inv := fun x => by
        rw [Manifold.collarConj_collarConj hinj]
        exact Manifold.collarConj_of_forall_eq hinj (Φ 1).symm_apply_apply x
      right_inv := fun x => by
        rw [Manifold.collarConj_collarConj hinj]
        exact Manifold.collarConj_of_forall_eq hinj (Φ 1).apply_symm_apply x
      contMDiff_toFun := Manifold.contMDiff_collarConj_of_isClosed hι hinj (Φ 1).contMDiff
        hCc.isClosed (hfix 1)
      contMDiff_invFun := Manifold.contMDiff_collarConj_of_isClosed hι hinj (Φ 1).symm.contMDiff
        hCc.isClosed hfix' },
    ⟨ι '' C, hCc, image_mono hCU, fun x hx => ?_⟩, Manifold.collarConj_apply hinj _⟩
  show Manifold.collarConj ι (Φ 1) x = x
  by_cases hx' : x ∈ range ι
  · obtain ⟨y, rfl⟩ := hx'
    exact Manifold.collarConj_apply_of_eq hinj (hfix 1 y fun h => hx ⟨y, h, rfl⟩)
  · exact Manifold.collarConj_of_notMem_range hx' _

/-- A homeomorphism pulls pieces with null loops back to such pieces. -/
private theorem LoopNullPiece.preimage_homeomorph {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (e : Y ≃ₜ Z) {S : Set Z} (hS : LoopNullPiece S) :
    LoopNullPiece (e ⁻¹' S) := by
  have h : e ⁻¹' S = e.symm '' S := (e.image_symm ▸ rfl : e.symm '' S = e ⁻¹' S).symm
  refine ⟨e.isCompact_preimage.2 hS.isCompact, h ▸ hS.isPathConnected.image e.symm.continuous,
    ?_, fun {x} γ hγ => ?_⟩
  · have := hS.locallyPathConnected
    have f : ↥(e ⁻¹' S) ≃ₜ ↥S := e.sets rfl
    exact f.isOpenEmbedding.locallyPathConnectedSpace
  · obtain ⟨G⟩ := hS.null (γ.map e.continuous) fun t => hγ t
    exact ⟨{ toFun := fun p => e.symm (G p)
             continuous_toFun := e.symm.continuous.comp G.continuous
             map_zero_left := fun t => by simp
             map_one_left := fun t => by simp
             prop' := fun t x hx => by
               have := G.eq_fst t hx
               simp_all }⟩

/-- **Pieces in the interior go into balls.**  In a second countable four-manifold with boundary,
finitely many disjoint collapsible pieces in an open set `W` of the interior whose loops die in
`W` are carried into given disjoint open sets by one diffeomorphism with compact support in `W`,
as soon as each is joined in `W` to its open set. -/
theorem exists_isotopy_mapsTo_balls_halfSpace {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    {W : Set M} (hW : IsOpen W) (hWint : W ⊆ (𝓡∂ 4).interior M) {κ : Type*} [Finite κ]
    {K R B : κ → Set M} (hKd : Pairwise (Disjoint on K)) (hKW : ∀ k, K k ⊆ W)
    (hpiece : ∀ k, LoopNullPiece (Subtype.val ⁻¹' K k : Set ↥W))
    (hcol : ∀ k, IsGraphCollapsible (𝓡∂ 4) (K k) (R k)) (hR : ∀ k, (R k).Nontrivial)
    (hB : ∀ k, IsOpen (B k)) (hBd : Pairwise (Disjoint on B))
    (hjoin : ∀ k, ∃ x ∈ K k, ∃ b ∈ B k, JoinedIn W x b) :
    ∃ h : M ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ M, (∃ L, IsCompact L ∧ L ⊆ W ∧ ∀ x ∉ L, h x = x) ∧
      ∀ k, MapsTo h (K k) (B k) := by
  obtain ⟨X, _, _, _, _, ι, hι, he, hr⟩ := Port.exists_interiorManifold (𝓡∂ 4) M
  have := he.toIsEmbedding.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 4) (M := X)
  have hWr : W ⊆ range ι := hr ▸ hWint
  have hKr : ∀ k, K k ⊆ range ι := fun k => (hKW k).trans hWr
  let e : ↥(ι ⁻¹' W) ≃ₜ ↥W :=
    (he.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [range_comp, Subtype.range_coe, image_preimage_eq_of_subset hWr]))
  have hRK : ∀ k, R k ⊆ K k := fun k x hx => by
    obtain ⟨L, -, hLK, hxL, -⟩ := hcol k {x} (finite_singleton x) (singleton_subset_iff.2 hx)
    exact hLK (singleton_subset_iff.1 hxL)
  obtain ⟨h, hh, hmap⟩ := exists_isotopy_mapsTo_balls_of_pieces (W := ι ⁻¹' W)
    (K := fun k => ι ⁻¹' K k) (B := fun k => ι ⁻¹' B k) (by simp)
    (hW.preimage he.continuous) (fun a b hab => (hKd hab).preimage ι)
    (fun k => preimage_mono (hKW k)) (fun k => (hpiece k).preimage_homeomorph e)
    (fun k => (hcol k).preimage hι he (hKr k))
    (fun k => by
      obtain ⟨a, ha, b, hb, hab⟩ := hR k
      obtain ⟨a', rfl⟩ := hKr k (hRK k ha)
      obtain ⟨b', rfl⟩ := hKr k (hRK k hb)
      exact ⟨a', ha, b', hb, fun h => hab (h ▸ rfl)⟩)
    (fun k => (hB k).preimage he.continuous) (fun a b hab => (hBd hab).preimage ι) fun k => by
      obtain ⟨x, hx, b, hb, hxb⟩ := hjoin k
      obtain ⟨x', rfl⟩ := hWr hxb.source_mem
      obtain ⟨b', rfl⟩ := hWr hxb.target_mem
      refine ⟨x', hx, b', hb, ?_⟩
      rw [← he.isInducing.joinedIn_image hxb.source_mem hxb.target_mem,
        image_preimage_eq_of_subset hWr]
      exact hxb
  obtain ⟨g, hg, hgι⟩ := exists_diffeomorph_image hι he.injective hh
  refine ⟨g, image_preimage_eq_of_subset hWr ▸ hg, fun k x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hKr k hx
  rw [hgι]
  exact hmap k hx

end DiscEmbedding
