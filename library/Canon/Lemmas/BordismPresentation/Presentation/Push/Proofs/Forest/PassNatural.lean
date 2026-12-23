/-
Passages of colours commute with natural squares, equal colours included.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CellNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.AssocNatural

/-!
# Passages commute with squares

The braiding of the pants at the head is natural in what follows them, so squares which commute
with the merge of a colour commute with its passage past itself.  A natural map of colours thus
commutes with the passage of any two colours which are equal as soon as their images are.

## Main results

* `Push.Forest.pantsBraid_natural`, `Push.Forest.isCompatible_passSelf`.
* `Push.Forest.ColourMap.IsNatural.isCompatible_pass`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} (β : m ≅ braiding a a ≫ m)

/-- A braiding cell commutes with the squares of identities. -/
theorem isCompatible_braid_pantsSquare :
    IsCompatible (pantsSquare m)
      (BicatSquare.paste (braidingNat (𝟙 a) (𝟙 a)) (pantsSquare m)) β β := by
  simp only [pantsSquare_eq, SymmetricMonoidalBicategory.isTransformation.braidingNat_id']
  simp only [BicatSquare.paste_changeSides, BicatSquare.paste_idSides]
  exact BicatSquare.isCompatible_changeSides_idSides _

variable {X Y : M} (F : X ⟶ Y)

/-- The braiding of the pants at the head is natural in what follows them. -/
theorem pantsBraid_natural :
    IsCompatible (pantsHeadNat m F)
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) F) (pantsHeadNat m F))
      (pantsBraid m β X) (pantsBraid m β Y) := by
  dsimp only [pantsBraid, pantsHeadNat, swapHeadNat, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_compTensorRight _ _ _).symm
      | exact (isCompatible_associator_unit _ _ _).symm
      | exact isCompatible_associator_unit _ _ _
      | exact (isCompatible_braid_pantsSquare β).tensor (isCompatible_refl _)
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  {q q' : ℕ}

/-- A square which commutes with a merge commutes with the passage of the colour by itself. -/
theorem isCompatible_passSelf {H : slots a q ⟶ slots a q'} {c : Fin q} {c' : Fin q'}
    (e : Carries (act m q c) (act m q' c') H)
    (he : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
      (BicatSquare.paste (pantsHeadNat m H) e) (merge m α q c) (merge m α q' c')) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
      (BicatSquare.paste e.shift e) (passSelf m α β q c) (passSelf m α β q' c') := by
  dsimp only [passSelf]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact he
      | exact he.symm
      | exact pantsBraid_natural β H
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

variable {α} {i : unit ⟶ a} {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}
  {F : ColourMap m q q'}

/-- A natural map commutes with the passage of two colours equal whenever their images are. -/
theorem ColourMap.IsNatural.isCompatible_pass (hF : F.IsNatural α l) (c d : Fin q)
    (h : F.toFun c = F.toFun d → c = d) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries d)) (F.carries c))
      (BicatSquare.paste (F.carries c).shift (F.carries d))
      (Forest.pass m α β q c d) (Forest.pass m α β q' (F.toFun c) (F.toFun d)) := by
  by_cases hcd : c = d
  · subst hcd
    simp only [Forest.pass, ↓reduceDIte]
    exact isCompatible_passSelf β α (F.carries c) (hF.merge c)
  · have hne : F.toFun c ≠ F.toFun d := fun e => hcd (h e)
    simp only [Forest.pass, hcd, hne, ↓reduceDIte]
    exact hF.pass c d hcd hne

end BordismPresentation.Push.Forest
