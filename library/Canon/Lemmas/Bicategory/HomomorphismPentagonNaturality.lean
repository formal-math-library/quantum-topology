/-
The two sides of the associativity axiom of a monoidal homomorphism are natural.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares

/-!
# Naturality of the two sides of (HTA1)

For natural associativity cells `ω` both sides of the axiom (HTA1) satisfy the modification law
between the same two squares.

## Main results

* `CategoryTheory.Bicategory.TensorComparison.hta1Left_squareComm`,
  `CategoryTheory.Bicategory.TensorComparison.hta1Right_squareComm`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)
  {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (i : D ⟶ D')

/-- The square of the path at which both sides of (HTA1) start. -/
def hta1SourceNat :=
  pasteNat (S'.tensorNat (S'.tensorNat (χNat χ f g) (idNat (F.map h))) (idNat (F.map i)))
    (pasteNat (S'.tensorNat (χNat χ (S.tensorHom f g) h) (idNat (F.map i)))
      (pasteNat (χNat χ (S.tensorHom (S.tensorHom f g) h) i)
        (pasteNat (F.mapSquare (S.tensorNat (S.assocNat f g h) (idNat i)))
          (pasteNat (F.mapSquare (S.assocNat f (S.tensorHom g h) i))
            (F.mapSquare (S.tensorNat (idNat f) (S.assocNat g h i)))))))

/-- The square of the path at which both sides of (HTA1) end. -/
def hta1TargetNat :=
  pasteNat (S'.assocNat (S'.tensorHom (F.map f) (F.map g)) (F.map h) (F.map i))
    (pasteNat (S'.assocNat (F.map f) (F.map g) (S'.tensorHom (F.map h) (F.map i)))
      (pasteNat (S'.tensorNat (idNat (F.map f)) (S'.tensorNat (idNat (F.map g)) (χNat χ h i)))
        (pasteNat (S'.tensorNat (idNat (F.map f)) (χNat χ g (S.tensorHom h i)))
          (χNat χ f (S.tensorHom g (S.tensorHom h i))))))

variable {f g h i}

set_option maxHeartbeats 800000 in
/-- The side of (HTA1) through the pentagonator of the target is natural. -/
theorem hta1Left_squareComm (ω : ∀ A B C, AssocCell χ A B C) (hω : AssocCellNatural χ ω)
    (π' : Pentagonator S') :
    SquareComm (hta1SourceNat χ f g h i) (hta1TargetNat χ f g h i)
      (hta1Left χ ω π' A B C D) (hta1Left χ ω π' A' B' C' D') := by
  simp only [hta1Left, hta1SourceNat, hta1TargetNat, bicategoricalComp, ωFig,
    TensorAssociator.tensorIso33, TensorAssociator.tensorHomIso, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.prod_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  repeat' first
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
    | exact hω _ _ _
    | exact S'.tensorator_squareComm _ _ _ _
    | exact SquareComm.inv _ _ (S'.tensorator_squareComm _ _ _ _)
    | exact S'.assocNat_squareComm _ _ _
    | exact π'.naturality _ _ _ _
    | apply TensorAssociator.tensorNat_squareComm
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight

set_option maxHeartbeats 800000 in
/-- The side of (HTA1) through the pentagonator of the source is natural. -/
theorem hta1Right_squareComm (ω : ∀ A B C, AssocCell χ A B C) (hω : AssocCellNatural χ ω)
    (π : Pentagonator S) :
    SquareComm (hta1SourceNat χ f g h i) (hta1TargetNat χ f g h i)
      (hta1Right χ ω π A B C D) (hta1Right χ ω π A' B' C' D') := by
  simp only [hta1Right, hta1SourceNat, hta1TargetNat, bicategoricalComp, ωFig,
    Pseudofunctor.mapComp₃, TensorAssociator.tensorHomIso, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.prod_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom]
  repeat' first
    | apply SquareComm.comp
    | exact SquareComm.associator_hom _ _ _
    | exact SquareComm.associator_inv _ _ _
    | exact SquareComm.leftUnitor_hom _
    | exact SquareComm.leftUnitor_inv _
    | exact SquareComm.rightUnitor_hom _
    | exact SquareComm.rightUnitor_inv _
    | exact SquareComm.refl _
    | exact SquareComm.inv _ _ (SquareComm.mapComp_hom F _ _)
    | exact SquareComm.mapComp_hom F _ _
    | exact SquareComm.map F (π.naturality _ _ _ _)
    | exact hω _ _ _
    | exact SquareComm.inv _ _ (hω _ _ _)
    | exact S'.assocNat_squareComm _ _ _
    | exact idNat_squareComm _
    | exact idNat_inv_squareComm _
    | exact S'.tensorIdIso_squareComm
    | exact S'.tensorIdIso_inv_squareComm
    | exact S'.tensorator_squareComm _ _ _ _
    | exact SquareComm.inv _ _ (S'.tensorator_squareComm _ _ _ _)
    | apply TensorAssociator.tensorNat_squareComm
    | apply SquareComm.whiskerLeft
    | apply SquareComm.whiskerRight

end CategoryTheory.Bicategory.TensorComparison
