/-
Compact parts of a compact oriented surface lie in closed surfaces.
-/
import Canon.Lemmas.Checks.StableReidemeister.Domain
import Canon.Lemmas.Checks.StableReidemeister.Draws
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation

/-!
# Closed surfaces around a compact set

A compact set in the interior of a compact oriented surface lies in a compact surface which embeds
both in the given surface and in a closed one, the double of a sublevel set.  The components of the
closed surface which miss the set are left out.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StableReidemeister

/-- A compact subset of a surface over the plane lies in the positive region of a function which is
regular at its zeros and whose nonnegative region is compact. -/
theorem exists_regularZero {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {K : Set X}
    (hK : IsCompact K) :
    ∃ f : X → ℝ, Manifold.RegularZero 2 f ∧ IsCompact {x | 0 ≤ f x} ∧ ∀ x ∈ K, 0 < f x := by
  obtain ⟨f, hf, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡 2) (F := X)
      fun x => BoundarylessManifold.isInteriorPoint' x
  obtain ⟨c₀, hc₀⟩ := (hK.image hf.continuous).bddAbove
  obtain ⟨c, hc, hregc⟩ := hreg c₀
  refine ⟨fun x => c - f x, ⟨contMDiff_const.sub hf, fun x hx h => ?_⟩, ?_, fun x hx =>
    sub_pos.2 ((hc₀ (mem_image_of_mem f hx)).trans_lt hc)⟩
  · refine hregc x (sub_eq_zero.1 hx).symm (ContinuousLinearMap.ext fun v => ?_)
    have h1 := mvfderiv_sub (I := 𝓡 2) (x := x) (mdifferentiableAt_const (c := c))
      ((hf x).mdifferentiableAt (by simp))
    have h2 := congrArg (fun A => A v) (h.symm.trans h1)
    rw [mvfderiv_const, zero_sub] at h2
    exact neg_eq_zero.1 h2.symm
  · convert hproper c using 1
    ext x
    simp

/-- **Closed surfaces around a compact set.**  Let `K` be a compact subset of the interior of a
compact oriented surface, and let every point of `K` be joined within `K` to a point of `A`.  Then
there are a compact oriented surface with embeddings in the given surface and in a closed oriented
surface, such that `K` lies in the image of the interior and every component of the closed surface
contains a point that comes from `A`. -/
theorem exists_closedHull (Z : CompactSurface) {K A : Set Z.carrier} (hK : IsCompact K)
    (hint : K ⊆ (𝓡∂ 2).interior Z.carrier)
    (hA : ∀ x ∈ K, ∃ a ∈ A, x ∈ connectedComponentIn K a) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (o : Manifold.Orientation (𝓡 2) S) (W : CompactSurface) (j : W.carrier → Z.carrier)
      (s : W.carrier → S), IsOrientedEmbedding W.orientation Z.orientation j ∧
        IsOrientedEmbedding W.orientation o s ∧ K ⊆ j '' (𝓡∂ 2).interior W.carrier ∧
        ∀ v : S, ∃ w, j w ∈ A ∧ s w ∈ connectedComponent v := by
  -- the interior, over the plane
  obtain ⟨X, _, _, _, _, ι, hι, hιb, hιo, hιr⟩ : ∃ (X : Type) (_ : TopologicalSpace X)
      (_ : T2Space X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (ι : X → Z.carrier), ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ι ∧
        (∀ x, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ι x)) ∧ IsEmbedding ι ∧
        range ι = (𝓡∂ 2).interior Z.carrier := by
    let U : TopologicalSpace.Opens Z.carrier :=
      ⟨(𝓡∂ 2).interior Z.carrier, (𝓡∂ 2).isOpen_interior one_ne_zero⟩
    have : BoundarylessManifold (𝓡∂ 2) U :=
      ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
    let Φ := (Manifold.OverEuclidean.diffeomorph 2 U ∞).symm
    have hU : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : U → Z.carrier) := contMDiff_subtype_val
    have hj := IsEmbedding.subtypeVal.comp Φ.toHomeomorph.isEmbedding
    refine ⟨Manifold.OverEuclidean 2 U, inferInstance, hj.t2Space, inferInstance, inferInstance,
      Subtype.val ∘ Φ, hU.comp Φ.contMDiff, fun x => ?_, hj, ?_⟩
    · rw [mfderiv_comp x (hU.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
      exact ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
    · rw [range_comp, show range Φ = univ from Φ.surjective.range_eq, image_univ,
        Subtype.range_val]
      rfl
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : SecondCountableTopology Z.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) Z.carrier
  have : SecondCountableTopology X := hιo.secondCountableTopology
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
  let oX := Z.orientation.comap ι (hι.of_le (by simp)) hιb
  have hιe : IsOrientedEmbedding oX Z.orientation ι :=
    ⟨hι, hιo.injective, Manifold.Orientation.preserves_comap _ _ _ _⟩
  have hKX : IsCompact (ι ⁻¹' K) := by
    rw [hιo.isInducing.isCompact_iff, image_preimage_eq_of_subset (hιr ▸ hint)]
    exact hK
  -- the double
  obtain ⟨f, h, hc, hpos⟩ := exists_regularZero hKX
  have := h.compactSpace hc
  obtain ⟨R, hR, -, -⟩ := h.exists_orientation oX
  have : LocallyConnectedSpace h.Double :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) h.Double
  -- the components which contain a point that comes from `A`
  let T : Set h.Double := {a | ι (h.proj a) ∈ A ∩ K ∧ 0 < h.height a}
  let V : TopologicalSpace.Opens h.Double :=
    ⟨⋃ a ∈ T, connectedComponent a, isOpen_biUnion fun a _ => isOpen_connectedComponent⟩
  have hVc : IsClosed (V : Set h.Double) := by
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy =>
      ⟨connectedComponent y, fun z hz hzV => hy ?_, isOpen_connectedComponent,
        mem_connectedComponent⟩)
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hzV
    refine mem_iUnion₂.2 ⟨a, ha, ?_⟩
    rw [connectedComponent_eq hza, ← connectedComponent_eq hz]
    exact mem_connectedComponent
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc.isCompact
  let ρ : h.posRegion → Z.carrier := fun p => ι p
  have hρ : IsInducing ρ := hιo.isInducing.comp .subtypeVal
  have hKρ : K ⊆ range ρ := fun x hx => by
    obtain ⟨p, rfl⟩ := (hιr ▸ hint) hx
    exact ⟨⟨p, hpos p hx⟩, rfl⟩
  have hKV : ∀ y, 0 < h.height y → ι (h.proj y) ∈ K → y ∈ V := fun y hy hyK => by
    obtain ⟨a, haA, hya⟩ := hA _ hyK
    have haK : a ∈ K := connectedComponentIn_nonempty_iff.1 ⟨_, hya⟩
    obtain ⟨p, rfl⟩ := hKρ haK
    have h1 : IsPreconnected (ρ ⁻¹' connectedComponentIn K (ρ p)) := hρ.isPreconnected_image.1 (by
      rw [image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans hKρ)]
      exact isPreconnected_connectedComponentIn)
    have h2 := h1.image h.sheet h.contMDiff_sheet.continuous.continuousOn
    exact mem_iUnion₂.2 ⟨h.sheet p, ⟨⟨haA, haK⟩, Real.sqrt_pos.2 p.2⟩,
      h2.subset_connectedComponent ⟨p, mem_connectedComponentIn haK, rfl⟩
        ⟨⟨h.proj y, h.proj_mem_posRegion hy.ne'⟩, hya, h.sheet_proj hy⟩⟩
  -- the part over the given surface, over the half-plane
  let N : TopologicalSpace.Opens V :=
    ⟨{v | 0 < h.height v}, isOpen_lt continuous_const
      (h.contMDiff_height.continuous.comp continuous_subtype_val)⟩
  let oV := R.restrictOpens V
  have hNV : IsOrientedEmbedding (oV.restrictOpens N) oV (Subtype.val : N → V) :=
    ⟨contMDiff_subtype_val, Subtype.val_injective, oV.restrictOpens_preserves N⟩
  have hNZ : IsOrientedEmbedding (oV.restrictOpens N) Z.orientation
      fun y : N => ι (h.proj y) := by
    have hV : IsOrientedEmbedding oV R (Subtype.val : V → h.Double) :=
      ⟨contMDiff_subtype_val, Subtype.val_injective, R.restrictOpens_preserves V⟩
    have hN := hV.comp hNV
    have hpN := h.contMDiff_proj.comp hN.contMDiff
    have hpo (y : N) : (oV.restrictOpens N).PreservesAt oX (h.proj ∘ Subtype.val ∘ Subtype.val) y :=
      .comp (f := Subtype.val ∘ Subtype.val) (hR _ y.2) (hN.preserves y)
        ((h.contMDiff_proj _).mdifferentiableAt (by simp)) (hN.mdifferentiableAt y)
    exact ⟨hι.comp hpN, fun y z hyz =>
      hN.injective (h.injOn_proj_upperSheet y.2 z.2 (hιo.injective hyz)), fun y =>
      (hιe.preserves _).comp (hpo y) (hιe.mdifferentiableAt _)
        ((hpN y).mdifferentiableAt (by simp))⟩
  have hcomp : IsCompact {y : N | ι (h.proj y) ∈ K} := by
    have h1 : IsCompact (ρ ⁻¹' K) := by
      rw [hρ.isCompact_iff, image_preimage_eq_of_subset hKρ]
      exact hK
    have h2 : IsInducing fun y : N => ((y : V) : h.Double) := .comp .subtypeVal .subtypeVal
    rw [h2.isCompact_iff]
    convert h1.image h.contMDiff_sheet.continuous using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨h.proj z, h.proj_mem_posRegion (ne_of_gt z.2)⟩, hz, h.sheet_proj z.2⟩
    · rintro ⟨p, hp, rfl⟩
      have h3 : 0 < h.height (h.sheet p) := Real.sqrt_pos.2 p.2
      exact ⟨⟨⟨_, hKV _ h3 hp⟩, h3⟩, hp, rfl⟩
  obtain ⟨M, _, _, _, oM, Φ, hΦ⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin (oV.restrictOpens N)
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : SecondCountableTopology h.Double :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) h.Double
  have : SecondCountableTopology M := Φ.toHomeomorph.symm.secondCountableTopology
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun y =>
    ((Φ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2
      (BoundarylessManifold.isInteriorPoint' _)⟩
  obtain ⟨W, j, hj, hWK⟩ := exists_isOrientedEmbedding_of_isCompact oM (hcomp.image Φ.continuous)
  have hΦj := (isOrientedEmbedding_diffeomorph hΦ.diffeomorph_symm).comp hj
  have hmem (y : N) (hy : ι (h.proj y) ∈ K) :
      ∃ w ∈ (𝓡∂ 2).interior W.carrier, (Φ.symm ∘ j) w = y := by
    obtain ⟨w, hw, hwy⟩ := hWK (mem_image_of_mem Φ hy)
    exact ⟨w, hw, (congrArg Φ.symm hwy).trans (Φ.symm_apply_apply y)⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oV, W, _, _,
    hNZ.comp hΦj, hNV.comp hΦj, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨p, rfl⟩ := hKρ hx
    have h3 : 0 < h.height (h.sheet p) := Real.sqrt_pos.2 p.2
    obtain ⟨w, hw, hwp⟩ := hmem ⟨⟨_, hKV _ h3 hx⟩, h3⟩ hx
    exact ⟨w, hw, congrArg (fun y : N => ι (h.proj y)) hwp⟩
  · obtain ⟨a, ha, hva⟩ := mem_iUnion₂.1 v.2
    obtain ⟨w, -, hw⟩ := hmem ⟨⟨a, hKV a ha.2 ha.1.2⟩, ha.2⟩ ha.1.2
    refine ⟨w, ?_, ?_⟩
    · show ι (h.proj ((Φ.symm ∘ j) w : N)) ∈ A
      rw [hw]
      exact ha.1.1
    · have h1 : (Subtype.val '' (Subtype.val ⁻¹' connectedComponent a : Set V)) =
          connectedComponent a :=
        image_preimage_eq_of_subset fun z hz => ⟨⟨z, mem_iUnion₂.2 ⟨a, ha, hz⟩⟩, rfl⟩
      have h2 : IsPreconnected (Subtype.val ⁻¹' connectedComponent a : Set V) :=
        IsInducing.subtypeVal.isPreconnected_image.1 (h1.symm ▸ isPreconnected_connectedComponent)
      refine h2.subset_connectedComponent hva ?_
      rw [comp_apply, hw]
      exact mem_connectedComponent

end Checks.StableReidemeister
