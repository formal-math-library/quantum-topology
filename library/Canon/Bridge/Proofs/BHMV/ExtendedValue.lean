/-
Values of the invariant of closed extended bordisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.PairExistence
import Canon.Bridge.Proofs.Bordism.EmptyEnds
import Canon.Bridge.Proofs.Bordism.LinkedGluing
import Canon.Bridge.Proofs.Skein.LinkRestrict
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.SurgeryTransport
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaExistence
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction.Proofs
import Canon.WRT.TQFT

/-!
# `θ_p` in the two parts of the library

A closed extended bordism with a framed link has exactly one value `θ_p`, and it is the value of
`θ_p` of every linked bordism of the other part of the library with the same weight onto which the manifold
maps diffeomorphically, orientations and framed points corresponding.  The components are moved
to manifolds charted over `ℝ³`, where the invariants of pairs agree.

## Main results

* `WRT.IsExtendedValue.isThetaValue`: a value here is a value there.
* `WRT.IsExtendedValue.isThetaValue_closedLinked`: of the closed linked bordism.
* `WRT.exists_isExtendedValue`: there is a value.
* `WRT.existsUnique_isExtendedValue`: there is exactly one.
-/

open scoped Manifold ContDiff
open Set Function Skein Skein.OtherBridge TopologicalSpace

noncomputable section

namespace WRT

open BordismB

variable {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface} {X : ExtendedBordismB E E'}

section Piece

variable {C : BordismB.ClosedOrientedManifold 3}
  (ψ : C.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)

/-- The part of the closed manifold over an open part of the bordism. -/
private def partOver (U : Opens X.toBordismB.carrier) : Opens C.carrier :=
  ⟨ψ ⁻¹' (U : Set X.toBordismB.carrier), U.isOpen.preimage ψ.continuous⟩

/-- The two parts are homeomorphic. -/
private def overHomeomorph (U : Opens X.toBordismB.carrier) : partOver ψ U ≃ₜ U :=
  ψ.toHomeomorph.subtype fun _ => Iff.rfl

private theorem contMDiff_overHomeomorph (U : Opens X.toBordismB.carrier) :
    ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ (overHomeomorph ψ U) :=
  Manifold.contMDiff_opens_iff.2 (ψ.contMDiff.comp contMDiff_subtype_val)

private theorem contMDiff_overHomeomorph_symm (U : Opens X.toBordismB.carrier) :
    ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (overHomeomorph ψ U).symm :=
  Manifold.contMDiff_opens_iff.2 (ψ.symm.contMDiff.comp contMDiff_subtype_val)

variable (hψ : C.orientation.Preserves X.toBordismB.orientation ψ)
include hψ

private theorem preserves_overHomeomorph (U : Opens X.toBordismB.carrier) :
    (C.orientation.restrictOpens (partOver ψ U)).Preserves
      (X.toBordismB.orientation.restrictOpens U) (overHomeomorph ψ U) :=
  Manifold.Orientation.preserves_restrictOpens_of_eq (ψ.contMDiff.of_le (by simp))
    (fun x => hψ x) fun _ => rfl

private theorem preserves_overHomeomorph_symm (U : Opens X.toBordismB.carrier) :
    (X.toBordismB.orientation.restrictOpens U).Preserves
      (C.orientation.restrictOpens (partOver ψ U)) (overHomeomorph ψ U).symm :=
  Manifold.Orientation.preserves_restrictOpens_of_eq (ψ.symm.contMDiff.of_le (by simp))
    (fun x => (X.toBordismB.orientation.preserves_toOther_iff C.orientation ψ.symm).1
      ((C.orientation.preserves_toOther_iff X.toBordismB.orientation ψ).2 hψ).symm_diffeomorph x)
    fun _ => rfl

end Piece

variable [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]

/-- The closed manifold charted over `ℝ³` behind a bordism without ends. -/
private theorem exists_closedModel (X : ExtendedBordismB E E') :
    ∃ (C : BordismB.ClosedOrientedManifold 3)
      (ψ : C.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier),
      C.orientation.Preserves X.toBordismB.orientation ψ := by
  have : IsEmpty E.surface.toOther.carrier := inferInstanceAs (IsEmpty E.surface.carrier)
  have : IsEmpty E'.surface.toOther.carrier := inferInstanceAs (IsEmpty E'.surface.carrier)
  obtain ⟨C, κ, hκ⟩ := X.toBordismB.toOther.exists_closedOrientedManifold_diffeomorph
  refine ⟨.ofOther C, κ.trans X.toBordismB.toOtherDiffeomorph.symm, fun x => ?_⟩
  exact (Manifold.ModelChange.preserves_equiv_symm _ _ X.toBordismB.orientation (κ x)).comp
    (((Manifold.Orientation.ofOther C.orientation).preserves_toOther_iff
      (OverCollarModel.orientation X.toBordismB.carrier X.toBordismB.orientation) κ).1 hκ x)
    (X.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
    (κ.mdifferentiable (by simp) _)

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
private theorem isClosed_of_partition {n : ℕ} {U : Fin n → Opens X.toBordismB.carrier}
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hu : (⋃ i, (U i : Set X.toBordismB.carrier)) = univ) (i : Fin n) :
    IsClosed (U i : Set X.toBordismB.carrier) := by
  rw [← compl_compl (U i : Set X.toBordismB.carrier)]
  refine IsOpen.isClosed_compl ?_
  rw [show (U i : Set X.toBordismB.carrier)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set _) from ?_]
  · exact isOpen_biUnion fun j _ => (U j).isOpen
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hu.ge (mem_univ x))
    exact mem_biUnion (show j ≠ i from fun h => hx (h ▸ hj)) hj
  · rintro hx hi
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    exact disjoint_left.1 (Opens.coe_disjoint.2 (hd j i hj)) hxj hi

/-- A value of `θ_p` here is a value of `θ_p` of every linked bordism of the other part of the library with
the same weight, manifold and framed points. -/
theorem IsExtendedValue.isThetaValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (hz : IsExtendedValue p A X K z)
    {W : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty}
    (hw : W.weight = X.weight)
    (φ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.bordism.carrier)
    (hφ : Canon.IsOrientationPreserving X.toBordismB.orientation.toOther W.bordism.orientation φ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → X.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    (hK : (K : Set X.toBordismB.carrier) = bandSet b)
    (hsupp : W.link.support =
      tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) φ '' (bandLink hb.isBandGerm).support) :
    W.IsThetaValue p A z := by
  obtain ⟨C, ψ, hψ⟩ := exists_closedModel X
  obtain ⟨-, -, N, U, v, hconn, hd, hu, hU, rfl⟩ := hz
  have hKc : linkClass (bandLink hb.isBandGerm) =
      Quotient.mk (FramedLink.isotopySetoid _ _) K :=
    (linkClass_eq_germClass (isGermOf_bandLink _)).trans (germClass_eq_of_isBandFamily hb K hK)
  let V : Fin N → Opens C.carrier := fun i => partOver ψ (U i)
  have hV : ∀ i, IsClosed (V i : Set C.carrier) := fun i =>
    (isClosed_of_partition hd hu i).preimage ψ.continuous
  let g : ∀ i, V i → X.toBordismB.carrier := fun i x => ψ x.1
  have hgl : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (g i) := fun i x =>
    ((V i).isLocalDiffeomorph_val x).comp _ _ (ψ.isLocalDiffeomorph _)
  have hgi : ∀ i, Injective (g i) := fun i => ψ.injective.comp Subtype.val_injective
  have hgr : ∀ i, range (g i) = U i := fun i => by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2,
      fun hx => ⟨⟨ψ.symm x, by show ψ (ψ.symm x) ∈ U i; rwa [ψ.apply_symm_apply]⟩,
        ψ.apply_symm_apply x⟩⟩
  have hgc : ∀ i, IsClosed (range (g i)) := fun i => by
    rw [hgr]; exact isClosed_of_partition hd hu i
  -- the link in the closed model
  let L₀ := (bandLink hb.isBandGerm).mapAt (f := ψ.symm) ψ.symm.injective
    fun _ _ => ψ.symm.isLocalDiffeomorph _
  have hψψ : tangentMap (𝓡 3) (𝓡∂ (2 + 1)) ψ '' L₀.support = (bandLink hb.isBandGerm).support := by
    rw [Canon.FramedLink.support_mapAt, image_image]
    refine (image_congr fun q _ => ?_).trans (image_id _)
    rw [← tangentMap_comp_at q (ψ.mdifferentiable (by simp) _)
      (ψ.symm.mdifferentiable (by simp) _), show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply,
      tangentMap_id]
  choose L hL using fun i => L₀.exists_support_eq_preimage (hV i)
  have hgs : ∀ i, tangentMap (𝓡 3) (𝓡∂ (2 + 1)) (g i) '' (L i).support =
      (bandLink hb.isBandGerm).support ∩ Bundle.TotalSpace.proj ⁻¹' range (g i) := fun i => by
    refine (Canon.image_image_tangentMap (f := Subtype.val) (g := ψ)
      (fun _ _ => (V i).isLocalDiffeomorph_val.mdifferentiable (n := ∞) (by simp) _)
      (fun _ _ => ψ.mdifferentiable (by simp) _)).symm.trans ?_
    rw [hL i, hgr, ← hψψ]
    exact image_inter_preimage _ _ ((Bundle.TotalSpace.proj) ⁻¹' (U i : Set X.toBordismB.carrier))
  choose K' hK' using fun i => exists_framedLink_preimage (hgl i) (hgi i) (hgc i) K
  refine ⟨N, fun i => (C.restrictOpens (V i) (hV i)).toOther, fun i x => φ (g i x), L, v,
    fun i => ⟨?_, φ.injective.comp (hgi i), fun x => (hgl i x).comp _ _ (φ.isLocalDiffeomorph _),
      ?_⟩, fun i j hij => ?_, ?_, ?_, fun i => ?_, ?_⟩
  · have := isConnected_iff_connectedSpace.1 (hconn i)
    exact (overHomeomorph ψ (U i)).symm.surjective.connectedSpace
      (overHomeomorph ψ (U i)).symm.continuous
  · refine hφ.comp (((C.orientation.restrictOpens (V i)).preserves_toOther_iff
      X.toBordismB.orientation (g i)).2 fun x => ?_) (φ.mdifferentiable (by simp))
      ((hgl i).mdifferentiable (by simp))
    exact (hψ x.1).comp (C.orientation.restrictOpens_preserves (V i) x)
      (ψ.mdifferentiable (by simp) _) ((V i).isLocalDiffeomorph_val.mdifferentiable (n := ∞)
        (by simp) _)
  · show Disjoint (range (φ ∘ g i)) (range (φ ∘ g j))
    rw [range_comp, range_comp, hgr, hgr]
    exact (disjoint_image_iff φ.injective).2 (Opens.coe_disjoint.2 (hd i j hij))
  · show ⋃ i, range (φ ∘ g i) = univ
    simp only [range_comp, hgr, ← image_iUnion, hu, image_univ]
    exact φ.surjective.range_eq
  · rw [hsupp]
    have : ∀ i, tangentMap (𝓡 3) (Canon.collarModel 2) (φ ∘ g i) '' (L i).support =
        tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) φ ''
          ((bandLink hb.isBandGerm).support ∩ Bundle.TotalSpace.proj ⁻¹' (U i : Set _)) :=
      fun i => by
        rw [← Canon.image_image_tangentMap (fun _ _ => (hgl i).mdifferentiable (by simp) _)
          (fun _ _ => φ.mdifferentiable (by simp) _), hgs i, hgr]
    refine (iUnion_congr this).trans ?_
    rw [← image_iUnion, ← inter_iUnion, ← preimage_iUnion, hu, preimage_univ, inter_univ]
  · obtain ⟨oU, Λ, hoU, hΛ, hv⟩ := hU i
    obtain rfl := Manifold.Orientation.eq_restrictOpens_of_preserves hoU
    have : ConnectedSpace (C.restrictOpens (V i) (hV i)).carrier :=
      have := isConnected_iff_connectedSpace.1 (hconn i)
      (overHomeomorph ψ (U i)).symm.surjective.connectedSpace
        (overHomeomorph ψ (U i)).symm.continuous
    refine isPairValue_toOther (M := (C.restrictOpens (V i) (hV i)).toOther) hp hA
      (linkClass_preimage (hgl i) (hgi i) (hgc i) (isGermOf_bandLink _).isInterior (hgs i) hKc
        (hK' i)) (hv.of_homeomorph (overHomeomorph ψ (U i)).symm
      (contMDiff_overHomeomorph_symm ψ (U i)) (preserves_overHomeomorph_symm ψ hψ (U i)) ?_)
    refine (hK' i).trans ?_
    rw [hΛ]
    ext x
    exact ⟨fun hx => ⟨overHomeomorph ψ (U i) x, hx,
      (overHomeomorph ψ (U i)).symm_apply_apply x⟩, by
      rintro ⟨y, hy, rfl⟩
      show ψ (ψ.symm y.1) ∈ (K : Set X.toBordismB.carrier)
      rwa [ψ.apply_symm_apply]⟩
  · rw [hw, kappa_eq_bhmvKappa]

/-- A closed extended bordism with a framed link has a value `θ_p`. -/
theorem exists_isExtendedValue (p : ℕ) (A : ℂˣ)
    (X : ExtendedBordismB E E') (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
    ∃ z, IsExtendedValue p A X K z := by
  classical
  obtain ⟨C, ψ, hψ⟩ := exists_closedModel X
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
  obtain ⟨ι, hι, U, hcov, hdis, hUc⟩ := Canon.exists_connected_opens X.toBordismB.carrier
  have := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hcl : ∀ i, IsClosed (U i : Set X.toBordismB.carrier) := fun i =>
    have := (hUc i).1
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have hval : ∀ i, ∃ (v : ℂ) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (U i)),
      (Λ : Set (U i)) = Subtype.val ⁻¹' (K : Set X.toBordismB.carrier) ∧
      IsPairValue p A (U i) (X.toBordismB.orientation.restrictOpens (U i)) Λ v := fun i => by
    have hV : IsClosed (partOver ψ (U i) : Set C.carrier) := (hcl i).preimage ψ.continuous
    obtain ⟨Λ, hΛ⟩ := exists_framedLink_preimage (U i).isLocalDiffeomorph_val
      Subtype.val_injective (by rw [Subtype.range_coe]; exact hcl i) K
    obtain ⟨Λ', hΛ'⟩ := exists_framedLink_preimage
      (f := fun x : partOver ψ (U i) => ψ x.1)
      (fun x => ((partOver ψ (U i)).isLocalDiffeomorph_val x).comp _ _ (ψ.isLocalDiffeomorph _))
      (ψ.injective.comp Subtype.val_injective) (by
        show IsClosed (range (ψ ∘ Subtype.val))
        rw [range_comp, Subtype.range_coe]
        exact (ψ.toHomeomorph.isClosed_image).2 hV) K
    have : ConnectedSpace (C.restrictOpens (partOver ψ (U i)) hV).carrier :=
      have := (hUc i).2
      (overHomeomorph ψ (U i)).symm.surjective.connectedSpace
        (overHomeomorph ψ (U i)).symm.continuous
    obtain ⟨v, hv⟩ := exists_isPairValue (C.restrictOpens (partOver ψ (U i)) hV).toOther p A Λ'
    refine ⟨v, Λ, hΛ, hv.of_homeomorph (overHomeomorph ψ (U i))
      (contMDiff_overHomeomorph ψ (U i)) (preserves_overHomeomorph ψ hψ (U i)) ?_⟩
    refine hΛ.trans (Eq.trans ?_ (congrArg (overHomeomorph ψ (U i) '' ·) hΛ').symm)
    ext x
    exact ⟨fun hx => ⟨(overHomeomorph ψ (U i)).symm x, by
      show ψ (ψ.symm x.1) ∈ (K : Set X.toBordismB.carrier)
      rwa [ψ.apply_symm_apply], (overHomeomorph ψ (U i)).apply_symm_apply x⟩, by
      rintro ⟨y, hy, rfl⟩
      exact hy⟩
  choose v Λ hΛ hv using hval
  refine ⟨_, inferInstance, inferInstance, _, fun k => U (e k), fun k => v (e k),
    fun k => isConnected_iff_connectedSpace.2 (hUc _).2,
    fun k l hkl => Opens.coe_disjoint.1 (hdis (e.injective.ne hkl)), ?_,
    fun k => ⟨_, Λ (e k), X.toBordismB.orientation.restrictOpens_preserves _, hΛ _, hv _⟩, rfl⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := hcov x
  exact mem_iUnion.2 ⟨e.symm i, show x ∈ U (e (e.symm i)) by rwa [e.apply_symm_apply]⟩

/-- The closed linked bordism of a closed extended bordism with a framed link. -/
def closedLinked (X : ExtendedBordismB E E')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
    Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty :=
  (X.toLinked K).withEmptySource.withEmptyTarget

/-- A value of `θ_p` here is one of the closed linked bordism there. -/
theorem IsExtendedValue.isThetaValue_closedLinked (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (hz : IsExtendedValue p A X K z) : (closedLinked X K).IsThetaValue p A z := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  refine Canon.LinkedBordism.IsThetaValue.of_isEquivalent ?_
    (X.toLinkedBands_isEquivalent hb hK).withEmptySource.withEmptyTarget
  refine hz.isThetaValue hp hA rfl X.toBordismB.toOtherDiffeomorph ?_ hb hK
    (X.support_toLinkedBands hb)
  exact (X.toBordismB.orientation.preserves_toOther_iff
    (OverCollarModel.orientation X.toBordismB.carrier X.toBordismB.orientation) _).2
    (Manifold.ModelChange.preserves_equiv _ _ _)

/-- A closed extended bordism with a framed link has exactly one value `θ_p`. -/
theorem existsUnique_isExtendedValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (X : ExtendedBordismB E E') (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
    ∃! z, IsExtendedValue p A X K z :=
  let ⟨z, hz⟩ := exists_isExtendedValue p A X K
  ⟨z, hz, fun _ hy => ((Canon.exists_bhmv_tqft_proved p hp A hA).1 _).unique
    (hy.isThetaValue_closedLinked hp hA) (hz.isThetaValue_closedLinked hp hA)⟩

end WRT
