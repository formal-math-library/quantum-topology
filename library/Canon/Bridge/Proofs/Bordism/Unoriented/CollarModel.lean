/-
Unoriented bordisms in the two parts of the library: the change of the model with boundary.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Other.Proofs.TQFT.UnorientedBordism

/-!
# Unoriented bordisms in the two parts of the library

A bordism of this library is charted over the half-space of dimension `m + 1` and its collars have
the half line as the first factor; in the other part of the library the model is `ℝᵐ × [0, ∞)` and the closed
manifold is the first factor.  Distributing the coordinates turns one into the other, on the same
points.

## Main definitions

* `Unoriented.BordismB.ClosedManifold.toOther`, `Unoriented.BordismB.ClosedManifold.ofOther`: a
  closed manifold of one library as a closed manifold of the other.
* `Unoriented.BordismB.toOther`, `Unoriented.BordismB.ofOther`: the same for bordisms.
* `Unoriented.BordismB.toOtherDiffeomorph`, `Unoriented.BordismB.ofOtherDiffeomorph`: the identity,
  as a diffeomorphism.

## Main results

* `Unoriented.BordismB.isEquivalent_toOther_ofOther`: the round trip gives back the same bordism.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- The distribution of the coordinates of `ℝᵐ × [0, ∞)` in the half-space of dimension `m + 1`,
the coordinate of the half line first. -/
def collarCoords (m : ℕ) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) :=
  (Equiv.sumComm (Fin m) (Fin 1)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))

/-- The half line is the coordinate `0`. -/
theorem collarCoords_inr_zero (m : ℕ) : collarCoords m (Sum.inr 0) = 0 :=
  Fin.ext rfl

/-- The model `ℝᵐ × [0, ∞)` of collared manifolds as the half-space of dimension `m + 1`. -/
abbrev collarHomeomorph (m : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace (m + 1) :=
  Manifold.euclideanProdHalfSpace (collarCoords m) (collarCoords_inr_zero m)

/-- The half-space of dimension `m + 1`, changed into `ℝᵐ × [0, ∞)`, is smooth. -/
theorem contMDiffOn_collarHomeomorph_symm (m : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (m + 1)) (Canon.collarModel m) n
      (collarHomeomorph m).symm.toOpenPartialHomeomorph
      (collarHomeomorph m).symm.toOpenPartialHomeomorph.source :=
  Manifold.contMDiffOn_euclideanProdHalfSpace_symm (collarCoords m) (collarCoords_inr_zero m) n _

/-- The model `ℝᵐ × [0, ∞)`, changed into the half-space of dimension `m + 1`, is smooth. -/
theorem contMDiffOn_collarHomeomorph_symm_symm (m : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn (Canon.collarModel m) (𝓡∂ (m + 1)) n
      (collarHomeomorph m).symm.toOpenPartialHomeomorph.symm
      (collarHomeomorph m).symm.toOpenPartialHomeomorph.target :=
  Manifold.contMDiffOn_euclideanProdHalfSpace (collarCoords m) (collarCoords_inr_zero m) n _

section Space

variable (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (m + 1)) P]

/-- The change of model is defined everywhere. -/
theorem chartAt_mem_collarHomeomorph_source (x : P) :
    chartAt (EuclideanHalfSpace (m + 1)) x x ∈
      (collarHomeomorph m).symm.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A manifold with boundary over the half-space, charted over `ℝᵐ × [0, ∞)` instead. -/
abbrev OverCollarModel : Type :=
  Manifold.ModelChange (collarHomeomorph m).symm.toOpenPartialHomeomorph P
    (chartAt_mem_collarHomeomorph_source (m := m) P)

instance OverCollarModel.instIsManifold [IsManifold (𝓡∂ (m + 1)) ∞ P] :
    IsManifold (Canon.collarModel m) ∞ (OverCollarModel (m := m) P) :=
  Manifold.ModelChange.isManifold (𝓡∂ (m + 1)) (Canon.collarModel m)
    (contMDiffOn_collarHomeomorph_symm m ∞) (contMDiffOn_collarHomeomorph_symm_symm m ∞) P _

/-- The identity onto the manifold over `ℝᵐ × [0, ∞)`. -/
def OverCollarModel.diffeomorph [IsManifold (𝓡∂ (m + 1)) ∞ P] :
    P ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ OverCollarModel (m := m) P :=
  Manifold.ModelChange.diffeomorph (𝓡∂ (m + 1)) (Canon.collarModel m)
    (contMDiffOn_collarHomeomorph_symm m ∞) (contMDiffOn_collarHomeomorph_symm_symm m ∞) P _

end Space

/-- A closed manifold of this library as one of the other part of the library, on the same space. -/
@[reducible]
def ClosedManifold.toOther (M : ClosedManifold m) : Canon.ClosedManifold m where
  carrier := M.carrier

/-- A closed manifold of the other part of the library as one of this library, on the same space. -/
@[reducible]
def ClosedManifold.ofOther (X : Canon.ClosedManifold m) : ClosedManifold m where
  carrier := X.carrier

/-- The round trip of a closed manifold through this library gives it back. -/
theorem ClosedManifold.toOther_ofOther (X : Canon.ClosedManifold m) :
    (ClosedManifold.ofOther X).toOther = X :=
  rfl

variable {M N : ClosedManifold m}

/-- The points of the collar of an end with coordinate `0`, with the factors exchanged. -/
theorem image_swap_zero (X : Type) :
    Prod.swap '' {p : X × EuclideanHalfSpace 1 | p.2 = 0} =
      {p : EuclideanHalfSpace 1 × X | p.1.1 0 = 0} := by
  rw [image_swap_eq_preimage_swap]
  ext ⟨t, x⟩
  exact ⟨fun ht => by rw [show t = 0 from ht]; rfl, fun ht => Subtype.ext (by
    ext i; rw [Fin.fin_one_eq_zero i]; exact ht)⟩

/-- A bordism, over the model and with the collars of the other part of the library. -/
@[reducible]
def toOther (W : BordismB M N) : Canon.UnorientedBordism M.toOther N.toOther where
  carrier := OverCollarModel (m := m) W.carrier
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isOpenEmbedding_inCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_inCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isOpenEmbedding_outCollar :=
    (Manifold.ModelChange.homeomorph _ W.carrier _).isOpenEmbedding.comp
      (W.isOpenEmbedding_outCollar.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  isLocalDiffeomorph_inCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) M.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  isLocalDiffeomorph_outCollar := fun p =>
    (((Diffeomorph.prodComm (𝓡 m) (𝓡∂ 1) N.carrier (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
        ((OverCollarModel.diffeomorph W.carrier).isLocalDiffeomorph _)
  disjoint_collars := by
    simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
    exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
      W.disjoint_range
  boundary_eq := by
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_collarHomeomorph_symm m 1)
      (contMDiffOn_collarHomeomorph_symm_symm m 1) one_ne_zero W.carrier _, W.boundary_eq,
      image_union]
    simp only [image_comp, image_swap_zero]

/-- The identity from a bordism to the same bordism in the other part of the library. -/
def toOtherDiffeomorph (W : BordismB M N) :
    W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ W.toOther.carrier :=
  OverCollarModel.diffeomorph W.carrier

/-- A point of a bordism as a point of the same bordism in the other part of the library. -/
def toOtherPoint (W : BordismB M N) : W.carrier ≃ W.toOther.carrier :=
  W.toOtherDiffeomorph.toEquiv

/-- The incoming collar in the other part of the library is that of the bordism. -/
theorem toOtherPoint_inCollar (W : BordismB M N) (p : EuclideanHalfSpace 1 × M.carrier) :
    W.toOtherPoint (W.inCollar p) = W.toOther.inCollar p.swap :=
  rfl

/-- The outgoing collar in the other part of the library is that of the bordism. -/
theorem toOtherPoint_outCollar (W : BordismB M N) (p : EuclideanHalfSpace 1 × N.carrier) :
    W.toOtherPoint (W.outCollar p) = W.toOther.outCollar p.swap :=
  rfl

/-- A bordism of the other part of the library, over the model and with the collars of this library. -/
@[reducible]
def ofOther (W : Canon.UnorientedBordism M.toOther N.toOther) : BordismB M N where
  carrier := Manifold.EuclideanProdOverHalfSpace (collarCoords m) (collarCoords_inr_zero m)
    W.carrier
  inCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.inCollar ∘ Prod.swap
  outCollar := Manifold.ModelChange.equiv _ W.carrier _ ∘ W.outCollar ∘ Prod.swap
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      (fun p =>
        (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) M.carrier ∞).isLocalDiffeomorph
          p).comp _ _ (W.isLocalDiffeomorph_inCollar _)).comp _ _
            ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m) (collarCoords_inr_zero m)
              W.carrier ∞).isLocalDiffeomorph _))
      (fun p =>
        (((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (EuclideanHalfSpace 1) N.carrier ∞).isLocalDiffeomorph
          p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
            ((Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m) (collarCoords_inr_zero m)
              W.carrier ∞).isLocalDiffeomorph _))
  injective_collar := Manifold.injective_elimCollar
      ((Equiv.injective _).comp
        (W.isOpenEmbedding_inCollar.injective.comp Prod.swap_injective))
      ((Equiv.injective _).comp
        (W.isOpenEmbedding_outCollar.injective.comp Prod.swap_injective))
      (by
        simp only [range_comp, Prod.swap_surjective.range_eq, image_univ]
        exact disjoint_image_of_injective (Manifold.ModelChange.equiv _ W.carrier _).injective
          W.disjoint_collars)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (by
        rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq, W.boundary_eq, image_union]
        simp only [image_comp, ← image_swap_zero, ← image_comp Prod.swap, Prod.swap_swap_eq, image_id])

/-- The identity from a bordism of the other part of the library to the same bordism of this library. -/
def ofOtherDiffeomorph (W : Canon.UnorientedBordism M.toOther N.toOther) :
    W.carrier ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯ (ofOther W).carrier :=
  Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords m) (collarCoords_inr_zero m)
    W.carrier ∞

/-- A bordism of the other part of the library is equivalent to itself read through this library. -/
theorem isEquivalent_toOther_ofOther (W : Canon.UnorientedBordism M.toOther N.toOther) :
    W.IsEquivalent (ofOther W).toOther :=
  ⟨(ofOtherDiffeomorph W).trans (ofOther W).toOtherDiffeomorph, fun _ => .rfl, fun _ => .rfl⟩

end BordismB

end

end Unoriented
