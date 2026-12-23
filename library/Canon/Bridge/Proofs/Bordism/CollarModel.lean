/-
Surface bordisms in the two parts of the library: the change between the two models with boundary.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Bordism.Collar
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Bordisms of surfaces in the two parts of the library

A bordism of surfaces of this library is charted over the half-space of dimension three and its
collars have the half line as the first factor; in the other part of the library the model is `ℝ² × [0, ∞)`
and the surface is the first factor.  The cyclic change of coordinates turns one into the other and
keeps the orientations, the product of an even and an odd dimension being even.

## Main definitions

* `BordismB.toOther`: a bordism of this library as one of the other part of the library, on the same space.
* `BordismB.toOtherDiffeomorph`: the identity, as a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

/-- The distribution of the coordinates of `ℝ² × [0, ∞)` in the half-space of dimension three,
the coordinate of the half line first. -/
def collarCoords : Fin 2 ⊕ Fin 1 ≃ Fin (2 + 1) :=
  (Equiv.sumComm (Fin 2) (Fin 1)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 2)))

/-- The half line is the coordinate `0`. -/
theorem collarCoords_inr_zero : collarCoords (Sum.inr 0) = 0 := rfl

/-- The model `ℝ² × [0, ∞)` of collared 3-manifolds as the half-space of dimension three. -/
abbrev collarHomeomorph :
    ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace (2 + 1) :=
  Manifold.euclideanProdHalfSpace collarCoords collarCoords_inr_zero

/-- The half-space of dimension three, changed into `ℝ² × [0, ∞)`, is smooth. -/
theorem contMDiffOn_collarHomeomorph_symm (n : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (2 + 1)) (Canon.collarModel 2) n
      collarHomeomorph.symm.toOpenPartialHomeomorph
      collarHomeomorph.symm.toOpenPartialHomeomorph.source :=
  Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero n _

/-- The model `ℝ² × [0, ∞)`, changed into the half-space of dimension three, is smooth. -/
theorem contMDiffOn_collarHomeomorph_symm_symm (n : WithTop ℕ∞) :
    ContMDiffOn (Canon.collarModel 2) (𝓡∂ (2 + 1)) n
      collarHomeomorph.symm.toOpenPartialHomeomorph.symm
      collarHomeomorph.symm.toOpenPartialHomeomorph.target :=
  Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero n _

section Space

variable (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (2 + 1)) P]

/-- The change of model is defined everywhere. -/
theorem chartAt_mem_collarHomeomorph_source (x : P) :
    chartAt (EuclideanHalfSpace (2 + 1)) x x ∈
      collarHomeomorph.symm.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A 3-manifold with boundary over the half-space, charted over `ℝ² × [0, ∞)` instead. -/
abbrev OverCollarModel : Type :=
  Manifold.ModelChange collarHomeomorph.symm.toOpenPartialHomeomorph P
    (chartAt_mem_collarHomeomorph_source P)

instance OverCollarModel.instIsManifold [IsManifold (𝓡∂ (2 + 1)) ∞ P] :
    IsManifold (Canon.collarModel 2) ∞ (OverCollarModel P) :=
  Manifold.ModelChange.isManifold (𝓡∂ (2 + 1)) (Canon.collarModel 2)
    (contMDiffOn_collarHomeomorph_symm ∞) (contMDiffOn_collarHomeomorph_symm_symm ∞) P _

/-- The identity onto the manifold over `ℝ² × [0, ∞)`. -/
def OverCollarModel.diffeomorph [IsManifold (𝓡∂ (2 + 1)) ∞ P] :
    P ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ OverCollarModel P :=
  Manifold.ModelChange.diffeomorph (𝓡∂ (2 + 1)) (Canon.collarModel 2)
    (contMDiffOn_collarHomeomorph_symm ∞) (contMDiffOn_collarHomeomorph_symm_symm ∞) P _

/-- The orientation of the manifold over `ℝ² × [0, ∞)`. -/
abbrev OverCollarModel.orientation [IsManifold (𝓡∂ (2 + 1)) ∞ P]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) P) :
    Manifold.Orientation (Canon.collarModel 2) (OverCollarModel P) :=
  Manifold.ModelChange.orientation (contMDiffOn_collarHomeomorph_symm 1)
    (contMDiffOn_collarHomeomorph_symm_symm 1) o

end Space

variable {S T : ClosedOrientedManifold 2}

/-- The half line is oriented in the same way in both parts of the library. -/
theorem toOther_halfLine : halfLine.toOther = Canon.ManifoldOrientation.halfSpace 1 := by
  refine Eq.trans ?_ (Manifold.Orientation.toOther_ofModel_halfSpace 1)
  rw [halfLine, Canon.euclideanOrientation]

/-- The exchange of the factors of a collar preserves the orientations. -/
theorem preserves_swap_collar (S : ClosedOrientedManifold 2) :
    (S.orientation.prod halfLine).Preserves (halfLine.prod S.orientation) Prod.swap :=
  S.orientation.preserves_prod_swap_of_even halfLine (by simp)

/-- A collar with the factors exchanged is differentiable. -/
theorem mdifferentiable_comp_swap {S : ClosedOrientedManifold 2} {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) P] {c : EuclideanHalfSpace 1 × S.carrier → P}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) :
    MDifferentiable ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ (2 + 1)) (c ∘ Prod.swap) :=
  (hc.mdifferentiable (by simp)).comp
    ((Diffeomorph.prodComm (𝓡 2) (𝓡∂ 1) S.carrier (EuclideanHalfSpace 1) ∞).mdifferentiable
      (by simp))

/-- A collar with the factors exchanged preserves the orientations as the collar does. -/
theorem preserves_comp_swap (S : ClosedOrientedManifold 2) {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) P] [IsManifold (𝓡∂ (2 + 1)) 1 P]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) P} {c : EuclideanHalfSpace 1 × S.carrier → P}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (ho : (halfLine.prod S.orientation).Preserves o c) :
    (S.orientation.prod halfLine).Preserves o (c ∘ Prod.swap) := fun x =>
  (ho _).comp (preserves_swap_collar S x) (hc.mdifferentiable (by simp) _)
    ((Diffeomorph.prodComm (𝓡 2) (𝓡∂ 1) S.carrier (EuclideanHalfSpace 1) ∞).mdifferentiable
      (by simp) _)

/-- The collar orientation of the other part of the library is the product with the surface first. -/
theorem toOther_prod_halfLine (S : ClosedOrientedManifold 2) :
    (S.orientation.prod halfLine).toOther = S.toOther.collarOrientation := by
  rw [Manifold.Orientation.toOther_prod, toOther_halfLine]
  rfl

/-- A bordism of surfaces, over the model and with the collars of the other part of the library. -/
@[reducible]
def toOther (W : BordismB S T) : Canon.Bordism S.toOther T.toOther where
  carrier := OverCollarModel W.carrier
  orientation := (OverCollarModel.orientation W.carrier W.orientation).toOther
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isOpenEmbedding_inCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_inCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isOpenEmbedding_outCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_outCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 2) (𝓡∂ 1) S.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 2) (𝓡∂ 1) T.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  isOrientationPreserving_inCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.preserves_toOther_iff]
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _ (mdifferentiable_comp_swap
      W.isLocalDiffeomorph_inCollar)).2 (preserves_comp_swap S W.isLocalDiffeomorph_inCollar
        W.preserves_inCollar)
  isOrientationReversing_outCollar := by
    rw [← toOther_prod_halfLine, Manifold.Orientation.reverses_toOther_iff]
    exact (Manifold.ModelChange.reverses_equiv_comp_iff _ _ (mdifferentiable_comp_swap
      W.isLocalDiffeomorph_outCollar)).2 (preserves_comp_swap T W.isLocalDiffeomorph_outCollar
        W.reverses_outCollar)
  disjoint_collars := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_range
  boundary_eq := by
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) one_ne_zero W.carrier _, W.boundary_eq,
      image_union]
    simp only [image_comp]
    have h : ∀ X : Type, (Prod.swap '' {p : X × EuclideanHalfSpace 1 | p.2 = 0}) =
        {p : EuclideanHalfSpace 1 × X | p.1.1 0 = 0} := fun X => by
      rw [image_swap_eq_preimage_swap]
      ext ⟨t, x⟩
      exact ⟨fun ht => by rw [show t = 0 from ht]; rfl, fun ht => Subtype.ext (by
        ext i; rw [Fin.fin_one_eq_zero i]; exact ht)⟩
    simp only [h]

/-- The identity from a bordism to the same bordism in the other part of the library. -/
def toOtherDiffeomorph (W : BordismB S T) :
    W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.toOther.carrier :=
  OverCollarModel.diffeomorph W.carrier

end BordismB
