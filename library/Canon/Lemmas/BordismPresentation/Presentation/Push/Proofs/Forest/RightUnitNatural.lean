/-
The right unit of the pants at the head is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SquareNatural

/-!
# The right unit of pants is natural

The cell by which a new second factor multiplied into the first disappears is natural in what
follows.

## Main results

* `Push.Forest.pantsRightUnit_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory BicategoricalCoherence
  BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)
  (F : X ⟶ Y)

/-- A right unit cell commutes with the squares of identities. -/
theorem isCompatible_rightUnit_pantsSquare :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.idSides i))
        (pantsSquare m))
      (rightUnitorNat (𝟙 a)).mate r r := by
  simp only [pantsSquare_eq, BicatSquare.id_id,
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_id']
  simp only [BicatSquare.tensor_idSides, BicatSquare.mate_changeSides, BicatSquare.mate_idSides,
    BicatSquare.paste_changeSides, BicatSquare.paste_idSides]
  exact BicatSquare.isCompatible_changeSides_idSides _

/-- The right unit of the pants at the head is natural in what follows them. -/
theorem pantsRightUnit_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i F))
        (pantsHeadNat m F))
      (BicatSquare.id (tensorHom (𝟙 a) F))
      (pantsRightUnit r X) (pantsRightUnit r Y) := by
  dsimp only [pantsRightUnit, cupHeadNat, pantsHeadNat, elbowExchangeSquare, bicategoricalIsoComp,
    bicategoricalIso, WeakInverse.ofEquivalence, WeakInverse.tensorRight]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | exact isCompatible_compTensorRight _ _ _
      | exact (isCompatible_compTensorRight _ _ _).symm
      | exact tensorLeftUnitorInv_natural _ _
      | exact (isCompatible_associator_unit _ _ _).symm
      | exact (isCompatible_associatorNat_squares _ _ _).symm
      | exact (isCompatible_rightUnit_pantsSquare r).tensor (isCompatible_id_paste _)
      | exact (isCompatible_rightUnit_pantsSquare r).tensor (isCompatible_refl _)
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
      | exact isCompatible_paste_id _
      | exact (isCompatible_paste_id _).symm
    | exact isCompatible_paste_assoc _ _ _
    | exact ((isCompatible_tensor_id (𝟙 a) F).symm.trans
        (((isCompatible_paste_mate (rightUnitorNat (𝟙 a))).symm.tensor (isCompatible_refl _)).trans
          (isCompatible_compTensorRight _ _ _).symm)).symm
    | exact (isCompatible_paste_assoc _ _ _).symm

end BordismPresentation.Push.Forest
