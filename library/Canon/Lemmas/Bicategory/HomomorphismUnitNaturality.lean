/-
The two sides of the unit axiom of a monoidal homomorphism are natural.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares

/-!
# Naturality of the two sides of (HTA2)

For natural cells `ω`, `γ`, `δ` both sides of the axiom (HTA2) satisfy the modification law
between the same two squares.

## Main results

* `CategoryTheory.Bicategory.TensorComparison.hta2Left_squareComm`,
  `CategoryTheory.Bicategory.TensorComparison.hta2Right_squareComm`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}

namespace TensorUnit

/-- The unit of the right unitor satisfies the modification law. -/
theorem _root_.CategoryTheory.TensorUnit.rUnitIso_squareComm (U : TensorUnit S) {A A' : M}
    (f : A ⟶ A') :
    SquareComm (pasteNat (U.rNat f) (U.rInvNat f)) (idNat (S.tensorHom f (𝟙 U.unit)))
      (U.rUnitIso A).hom (U.rUnitIso A').hom :=
  U.rightUnitor.unit.inv.as.naturality f

/-- The counit of the right unitor satisfies the modification law. -/
theorem _root_.CategoryTheory.TensorUnit.rCounitIso_squareComm (U : TensorUnit S) {A A' : M}
    (f : A ⟶ A') :
    SquareComm (pasteNat (U.rInvNat f) (U.rNat f)) (idNat f) (U.rCounitIso A).hom
      (U.rCounitIso A').hom :=
  U.rightUnitor.counit.hom.as.naturality f

end TensorUnit

namespace TensorComparison

variable {F : M ⥤ᵖ M'} (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)
  (ι : U'.unit ⟶ F.obj U.unit) {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B')

variable (U) in
/-- The square of the path at which both sides of (HTA2) start. -/
def hta2SourceNat :=
  pasteNat (χNat χ f g)
    (pasteNat (F.mapSquare (S.tensorNat (U.rInvNat f) (idNat g)))
      (pasteNat (F.mapSquare (S.assocNat f (𝟙 U.unit) g))
        (F.mapSquare (S.tensorNat (idNat f) (U.lNat g)))))

/-- The right unit square read for the unitors `X ⟶ X ⊗ 1`. -/
theorem δFig_squareComm (δ : ∀ A, RightUnitCell χ ι A) (hδ : RightUnitCellNatural χ ι δ) :
    SquareComm (F.mapSquare (U.rInvNat f))
      (pasteNat (U'.rInvNat (F.map f))
        (pasteNat (S'.tensorNat (idNat (F.map f))
          (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm))
          (χNat χ f (𝟙 U.unit))))
      (δFig χ ι δ A).hom (δFig χ ι δ A').hom := by
  simp only [δFig, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | apply SquareComm.comp
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.leftUnitor_inv _
    | exact SquareComm.rightUnitor_hom _
    | exact SquareComm.inv _ _ (U'.rCounitIso_squareComm _)
    | exact SquareComm.inv _ _ (hδ _)
    | exact SquareComm.inv _ _ (SquareComm.mapComp_hom F _ _)
    | exact SquareComm.map F (U.rUnitIso_squareComm _)
    | exact SquareComm.mapId_hom F _
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight

variable {f g}

set_option maxHeartbeats 800000 in
/-- The side of (HTA2) through the middle 2-unitor of the target is natural. -/
theorem hta2Left_squareComm (ω : ∀ A B C, AssocCell χ A B C) (hω : AssocCellNatural χ ω)
    (γ : ∀ A, LeftUnitCell χ ι A) (hγ : LeftUnitCellNatural χ ι γ)
    (δ : ∀ A, RightUnitCell χ ι A) (hδ : RightUnitCellNatural χ ι δ) (ν' : TwoUnitors U') :
    SquareComm (hta2SourceNat U χ f g) (χNat χ f g) (hta2Left χ ι ω γ δ ν' A B)
      (hta2Left χ ι ω γ δ ν' A' B') := by
  simp only [hta2Left, hta2SourceNat, bicategoricalComp, ωFig, γFig, TwoUnitors.μFig,
    TensorAssociator.tensorIso13, TensorAssociator.tensorHomIso, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.prod_hom,
    Iso.prod_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
  repeat' first
    | exact δFig_squareComm χ ι _ δ hδ
    | apply SquareComm.comp
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.leftUnitor_hom _
    | exact SquareComm.leftUnitor_inv _
    | exact SquareComm.rightUnitor_hom _
    | exact SquareComm.rightUnitor_inv _
    | exact SquareComm.refl _
    | exact χNat_inv_squareComm χ _ _
    | exact SquareComm.mapId_hom _ _
    | exact SquareComm.inv _ _ (SquareComm.mapId_hom _ _)
    | exact hω _ _ _
    | exact SquareComm.inv _ _ (hγ _)
    | exact U'.rCounitIso_squareComm _
    | exact ν'.middle_naturality _ _
    | exact S'.tensorIdIso_squareComm
    | exact S'.tensorator_squareComm _ _ _ _
    | exact SquareComm.inv _ _ (S'.tensorator_squareComm _ _ _ _)
    | exact S'.assocNat_squareComm _ _ _
    | apply TensorAssociator.tensorNat_squareComm
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight

set_option maxHeartbeats 800000 in
/-- The side of (HTA2) through the middle 2-unitor of the source is natural. -/
theorem hta2Right_squareComm (ν : TwoUnitors U) :
    SquareComm (hta2SourceNat U χ f g) (χNat χ f g) (hta2Right χ ν A B)
      (hta2Right χ ν A' B') := by
  simp only [hta2Right, hta2SourceNat, bicategoricalComp, TwoUnitors.μFig,
    Pseudofunctor.mapComp₃, TensorAssociator.tensorHomIso, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.prod_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom]
  repeat' first
    | apply SquareComm.comp
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.leftUnitor_hom _
    | exact SquareComm.leftUnitor_inv _
    | exact SquareComm.rightUnitor_hom _
    | exact SquareComm.rightUnitor_inv _
    | exact SquareComm.refl _
    | exact SquareComm.mapId_hom F _
    | exact SquareComm.inv _ _ (SquareComm.mapComp_hom F _ _)
    | exact SquareComm.map F (ν.middle_naturality _ _)
    | exact S.tensorator_squareComm _ _ _ _
    | exact SquareComm.map F (S.tensorIdIso_squareComm)
    | apply SquareComm.map
    | exact U.rCounitIso_squareComm _
    | exact S.tensorIdIso_squareComm
    | exact ν.middle_naturality _ _
    | apply TensorAssociator.tensorNat_squareComm
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight

end TensorComparison

end CategoryTheory.Bicategory
