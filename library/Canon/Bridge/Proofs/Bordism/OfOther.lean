/-
Surface bordisms of the other part of the library in this library.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel

/-!
# Bordisms of the other part of the library in this library

A bordism between two surfaces charted over `ℝ² × [0, ∞)`, with the surface the first factor of
its collars, is charted over the half-space of dimension three, with the half line first.

## Main definitions

* `BordismB.ofOther`: a bordism of the other part of the library as one of this library, on the same space.
* `BordismB.ofOtherDiffeomorph`: the identity, as a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {S T : ClosedOrientedManifold 2}

/-- Exchanging the factors of a collar preserves the orientations, in the other direction. -/
theorem preserves_swap_collar_symm (S : ClosedOrientedManifold 2) :
    (halfLine.prod S.orientation).Preserves (S.orientation.prod halfLine) Prod.swap :=
  halfLine.preserves_prod_swap_of_even S.orientation (by simp)

/-- A collar with the half line last, read with the half line first: it is a local diffeomorphism
and keeps the behaviour on orientations. -/
theorem preserves_swap_comp {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (Canon.collarModel 2) 1 W] {o : Manifold.Orientation (Canon.collarModel 2) W}
    (S : ClosedOrientedManifold 2) {c : S.carrier × EuclideanHalfSpace 1 → W}
    (hc : IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞ c)
    (ho : (S.orientation.prod halfLine).Preserves o c) :
    (halfLine.prod S.orientation).Preserves o (c ∘ Prod.swap) := fun x =>
  (ho _).comp (preserves_swap_collar_symm S x) (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (EuclideanHalfSpace 1) S.carrier ∞).mdifferentiable
      (by simp) _)

/-- The orientation of the manifold of a bordism of the other part of the library over the half-space. -/
abbrev ofOtherOrientation {X Y : Canon.ClosedOrientedManifold 2} (W : Canon.Bordism X Y) :
    Manifold.Orientation (𝓡∂ (2 + 1))
      (Manifold.EuclideanProdOverHalfSpace collarCoords collarCoords_inr_zero W.carrier) :=
  Manifold.ModelChange.orientation
    (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
    (Manifold.Orientation.ofOther W.orientation)

/-- A bordism of the other part of the library, over the model and with the collars of this library. -/
@[reducible]
def ofOther (W : Canon.Bordism S.toOther T.toOther) : BordismB S T where
  carrier := Manifold.EuclideanProdOverHalfSpace collarCoords collarCoords_inr_zero W.carrier
  orientation := ofOtherOrientation W
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (EuclideanHalfSpace 1) S.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph collarCoords collarCoords_inr_zero
          W.carrier ∞).isLocalDiffeomorph _)
  injective_inCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_inCollar.injective.comp Prod.swap_injective)
  preserves_inCollar := by
    have h : (S.orientation.prod halfLine).Preserves (Manifold.Orientation.ofOther W.orientation)
        W.inCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationPreserving_inCollar
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (EuclideanHalfSpace 1) S.carrier
          ∞).mdifferentiable (by simp)))).2
      (preserves_swap_comp S W.isLocalDiffeomorph_inCollar h)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (EuclideanHalfSpace 1) T.carrier ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((Manifold.EuclideanProdOverHalfSpace.diffeomorph collarCoords collarCoords_inr_zero
          W.carrier ∞).isLocalDiffeomorph _)
  injective_outCollar := (Equiv.injective _).comp
    (W.isOpenEmbedding_outCollar.injective.comp Prod.swap_injective)
  reverses_outCollar := by
    have h : (T.orientation.prod halfLine).Preserves
        (-Manifold.Orientation.ofOther W.orientation) W.outCollar := by
      rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine]
      exact W.isOrientationReversing_outCollar
    exact (Manifold.ModelChange.reverses_equiv_comp_iff _ _
      ((W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)).comp
        ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 2) (EuclideanHalfSpace 1) T.carrier
          ∞).mdifferentiable (by simp)))).2
      (preserves_swap_comp T W.isLocalDiffeomorph_outCollar h)
  disjoint_range := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_collars
  boundary_eq := by
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq, W.boundary_eq, image_union]
    simp only [image_comp]
    have h : ∀ X : Type, (Prod.swap '' {p : EuclideanHalfSpace 1 × X | p.1.1 0 = 0}) =
        {p : X × EuclideanHalfSpace 1 | p.2 = 0} := fun X => by
      rw [image_swap_eq_preimage_swap]
      ext ⟨x, t⟩
      exact ⟨fun ht => Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; exact ht),
        fun ht => by rw [mem_preimage, show t = 0 from ht]; rfl⟩
    simp only [h]

/-- The identity from a bordism of the other part of the library to the same bordism of this library. -/
def ofOtherDiffeomorph (W : Canon.Bordism S.toOther T.toOther) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel 2, 𝓡∂ (2 + 1)⟯ (ofOther W).carrier :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph collarCoords collarCoords_inr_zero W.carrier ∞

/-- The identity from a bordism of the other part of the library through this library and back. -/
def roundTrip (W : Canon.Bordism S.toOther T.toOther) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ (ofOther W).toOther.carrier :=
  (ofOtherDiffeomorph W).trans (ofOther W).toOtherDiffeomorph

/-- The round trip preserves the orientation. -/
theorem isOrientationPreserving_roundTrip (W : Canon.Bordism S.toOther T.toOther) :
    Canon.IsOrientationPreserving W.orientation (ofOther W).toOther.orientation (roundTrip W) := by
  rw [← Manifold.Orientation.toOther_ofOther W.orientation]
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun x => ?_
  exact ((Manifold.ModelChange.preserves_equiv (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) (ofOtherOrientation W)) _).comp
    ((Manifold.ModelChange.preserves_equiv
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      (Manifold.Orientation.ofOther W.orientation)) x)
    ((ofOther W).toOtherDiffeomorph.mdifferentiable (by simp) _)
    ((ofOtherDiffeomorph W).mdifferentiable (by simp) _)

/-- The round trip fixes the incoming collar. -/
theorem roundTrip_inCollar (W : Canon.Bordism S.toOther T.toOther)
    (p : S.carrier × EuclideanHalfSpace 1) :
    roundTrip W (W.inCollar p) = (ofOther W).toOther.inCollar p :=
  rfl

/-- The round trip fixes the outgoing collar. -/
theorem roundTrip_outCollar (W : Canon.Bordism S.toOther T.toOther)
    (p : T.carrier × EuclideanHalfSpace 1) :
    roundTrip W (W.outCollar p) = (ofOther W).toOther.outCollar p :=
  rfl

/-- A bordism of the other part of the library is equivalent to itself read through this library. -/
theorem isEquivalent_toOther_ofOther (W : Canon.Bordism S.toOther T.toOther) :
    W.IsEquivalent (ofOther W).toOther :=
  ⟨roundTrip W, isOrientationPreserving_roundTrip W, fun _ => .rfl, fun _ => .rfl⟩

end BordismB
