/-
The cells of pants and cups at the head are natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.AssocNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CellNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupNatural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.InvertSidesNatural

/-!
# Cells at the head are natural

The left unit of the pants at the head and the exchanges which move a cup or pants to the second
place are natural in what follows.

## Main results

* `Push.Forest.cupSwap_natural`,
  `Push.Forest.pantsLeftUnit_natural`, `Push.Forest.pantsSwap_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  (i : unit ⟶ a) (F : X ⟶ Y)

/-- The exchange which moves a new cup to the second place is natural. -/
theorem cupSwap_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) F)) (swapHeadNat (𝟙 a) (𝟙 a) F))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i F))
      (cupSwap i X) (cupSwap i Y) := by
  dsimp only [cupSwap]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cupSlide_natural i F
      | exact swapHeadInvolution_natural _ _ _
      | exact isCompatible_paste_id _
      | exact (isCompatible_id_paste _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _

/-- The inverse left unitor of a product is natural. -/
theorem leftUnitorInvTensor_natural {b b' c c' : M} (f : b ⟶ b') (g : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (leftUnitorNat f).mate (BicatSquare.id g))
      (BicatSquare.paste (leftUnitorNat (tensorHom f g)).mate (associatorInvNat (𝟙 unit) f g))
      (leftUnitorInvTensor b c) (leftUnitorInvTensor b' c') :=
  isCompatible_isoInv (SymmetricMonoidalBicategory.isModification.leftUnit_natural f g)
    (isCompatible_mate_paste_tensorRight _ _)
    (isCompatible_comp_unit (isCompatible_paste_mate _).symm (isCompatible_paste_mate _).symm)

variable {i} {m : tensorObj a a ⟶ a} (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)

/-- A left unit cell commutes with the squares of identities. -/
theorem isCompatible_unit_pantsSquare :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.idSides i) (BicatSquare.id (𝟙 a)))
        (pantsSquare m))
      (leftUnitorNat (𝟙 a)) l l := by
  simp only [pantsSquare_eq, BicatSquare.id_id,
    SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id']
  simp only [BicatSquare.tensor_idSides, BicatSquare.paste_changeSides, BicatSquare.paste_idSides]
  exact BicatSquare.isCompatible_changeSides_idSides _

/-- The left unit of the pants at the head is natural in what follows them. -/
theorem pantsLeftUnit_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) F)) (pantsHeadNat m F))
      (BicatSquare.id (tensorHom (𝟙 a) F))
      (pantsLeftUnit l X) (pantsLeftUnit l Y) := by
  dsimp only [pantsLeftUnit, cupHeadNat, pantsHeadNat, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorRight _ _ _
      | exact isCompatible_associatorInvNatFirst (BicatSquare.idSides i) _ _
      | exact (leftUnitorInvTensor_natural _ _).symm
      | exact isCompatible_mate_paste_tensorRight _ _
      | exact (isCompatible_unit_pantsSquare l).tensor (isCompatible_id_paste _)
      | exact (isCompatible_unit_pantsSquare l).tensor (isCompatible_refl _)
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact isCompatible_paste_id _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

variable (m)

/-- The exchange which moves the pants to the second place is natural. -/
theorem pantsSwap_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) F))
        (Carries.shift (pantsHeadNat m F)))
      (BicatSquare.paste (pantsHeadNat m (tensorHom (𝟙 a) F)) (swapHeadNat (𝟙 a) (𝟙 a) F))
      (pantsSwap m X) (pantsSwap m Y) := by
  have hi : BicatSquare.IsCompatible
      (BicatSquare.paste (swapPairNat a F)
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) F))
          (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) F))))
      (BicatSquare.id (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) F))))
      (swapPairInverse (a := a) X).unit.symm (swapPairInverse (a := a) Y).unit.symm := by
    refine IsCompatible.symm ?_
    refine isCompatible_comp_unit (swapHeadInvolution_natural _ _ _).symm ?_
    exact (isCompatible_tensor_id _ _).symm.trans
      (((isCompatible_refl _).tensor (swapHeadInvolution_natural _ _ _).symm).trans
        (isCompatible_compTensorLeft _ _ _).symm)
  have h := ((pantsSlide_natural m F).symm.invertSides hi
    (ν' := swapHeadNat (𝟙 a) (𝟙 a) F)
    (j := ⟨(swapHeadInvolution a a X).symm, swapHeadInvolution a a X⟩)
    (J := ⟨(swapHeadInvolution a a Y).symm, swapHeadInvolution a a Y⟩)
    (by exact swapHeadInvolution_natural _ _ _))
  exact (isCompatible_paste_assoc _ _ _).symm.trans h.symm

end BordismPresentation.Push.Forest
