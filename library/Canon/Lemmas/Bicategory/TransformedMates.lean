/-
Mates of squares along a transformation.
-/
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.Bicategory.TransformedEnds
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares

/-!
# Mates of squares along a transformation

A transformation of homomorphisms of bicategories is compatible with adjunctions: its square at a
right adjoint is the mate of that at the left adjoint. So for a monoidal transformation the squares
of inverse associators correspond to one another.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.naturality_eq_mateSquare`,
  `CategoryTheory.Pseudofunctor.StrongTrans.mateOver_squareComm`: mates.
* `CategoryTheory.Bicategory.MonoidalTransformationData.ωInvSquareAt_squareComm`: inverse
  associators.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F G : A ⥤ᵖ D}
  (θ : StrongTrans F G) {P P' : A} {l : P ⟶ P'} {r : P' ⟶ P} {η : 𝟙 P ≅ l ≫ r} {ε : r ≫ l ≅ 𝟙 P'}
  (adj : Bicategory.Adjunction l r) (hu : adj.unit = η.hom) (hc : adj.counit = ε.hom)
include hu hc

/-- The square of a transformation at a right adjoint is the mate of that at the left adjoint. -/
theorem naturality_eq_mateSquare : θ.naturality r =
    mateSquare (G.mapUnitIso η) (F.mapCounitIso ε) (θ.naturality l) := by
  have h := (G.mapAdjunction adj).right_triangle
  refine symm_eq_mateSquare (Z := (θ.naturality r).symm) (N := (θ.naturality l).symm)
    (ε' := G.mapCounitIso ε) ?_ ?_
  · simpa [Pseudofunctor.mapUnitIso, Pseudofunctor.mapCounitIso, Pseudofunctor.mapAdjunction,
      hu, hc] using h
  · exact (SquareComm.inv _ _ (θ.naturality_symm_mapComp r l)).comp
      ((θ.naturality_symm_map₂ ε.hom).comp (θ.naturality_symm_mapId P'))

/-- Mates of squares along a transformation. -/
theorem mateOver_squareComm {p p' : D} {l₁ : p ⟶ p'} {r₁ : p' ⟶ p} {e : p ⟶ F.obj P}
    {e₁ : p' ⟶ F.obj P'} {e' : p ⟶ G.obj P} {e₁' : p' ⟶ G.obj P'} {c : e ≫ θ.app P ≅ e'}
    {c₁ : e₁ ≫ θ.app P' ≅ e₁'} (ε₁ : r₁ ≫ l₁ ≅ 𝟙 p') {n : l₁ ≫ e₁ ≅ e ≫ F.map l}
    {n' : l₁ ≫ e₁' ≅ e' ≫ G.map l}
    (h : SquareComm (pasteNat n (θ.naturality l)) n' c.hom c₁.hom) :
    SquareComm (pasteNat (F.mateOver η ε₁ n) (θ.naturality r)) (G.mateOver η ε₁ n') c₁.hom
      c.hom := by
  rw [θ.naturality_eq_mateSquare adj hu hc]
  refine SquareComm.pasteNat_mateSquare _ _ ?_ rfl _ h
  have h := (F.mapAdjunction adj).left_triangle
  simpa [Pseudofunctor.mapUnitIso, Pseudofunctor.mapCounitIso, Pseudofunctor.mapAdjunction,
    hu, hc] using h

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalTransformationData

open MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H H' : MonoidalHomomorphismData U U'} (θ : MonoidalTransformationData H H')
  {P Q R : M'} {A B C : M}

/-- Squares of inverse associators along a transformation. -/
theorem ωInvSquareAt_squareComm (hω : θ.AssocCube) {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B}
    {Z : R ⟶ H.obj C} {X' : P ⟶ H'.obj A} {Y' : Q ⟶ H'.obj B} {Z' : R ⟶ H'.obj C}
    (c : X ≫ θ.app A ≅ X') (d : Y ≫ θ.app B ≅ Y') (e : Z ≫ θ.app C ≅ Z') :
    SquareComm (pasteNat (ωInvSquareAt X Y Z) (θ.naturality (S.assocInvApp A B C)))
      (ωInvSquareAt X' Y' Z') (θ.tensorEndIso c (θ.tensorEndIso d e)).hom
      (θ.tensorEndIso (θ.tensorEndIso c d) e).hom :=
  θ.mateOver_squareComm (ε := S.assocCounitIso A B C) (S.assocAdjunction A B C) rfl rfl _
    (θ.ωSquareAt_squareComm hω c d e)

end CategoryTheory.Bicategory.MonoidalTransformationData
