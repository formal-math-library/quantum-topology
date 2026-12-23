import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBraiding
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetElbows
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetTensor
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Model

/-!
# Framed bordisms over signed ones

Lying over is a shadow of the framed bordism bicategory in the signed one. Hence, where the
unitors lie over the unitors, the braiding of two standard circles lies over the braiding of the
oriented circle with itself.

## Main definitions

* `CobordismLow.FramedPoints.shadow`: lying over, as a shadow.

## Main results

* `CobordismLow.FramedModel.braid_circleTurn`: the braiding of two standard circles.
-/

open CategoryTheory Canon

noncomputable section

namespace CobordismLow

/-- Lying over, for framed bordisms and their classes over signed ones. -/
def FramedPoints.shadow : CellShadow FramedPoints (BordismPoints ℤˣ) where
  Hom := FramedBordism.Underlies
  Cell := FramedTwoCell.Underlies
  exists_cell hA hB η := FramedTwoCell.Underlies.exists_cell hA hB η
  unique := FramedTwoCell.Underlies.unique
  id h := .id h
  comp h h' := h.comp h'
  hom_comp h h' := h.comp h'
  whiskerLeft h η := FramedTwoCell.Underlies.whiskerLeft h η
  whiskerRight η h := FramedTwoCell.Underlies.whiskerRight η h
  associator := FramedTwoCell.Underlies.associator
  leftUnitor _ h := FramedTwoCell.Underlies.leftUnitor h
  rightUnitor h _ := FramedTwoCell.Underlies.rightUnitor h
  hom_id_unit := FramedBordism.Underlies.id
    (show BordismPoints.empty.sheet = FramedPoints.empty.sheet.orientation from
      FramedPoints.orientedPoints_empty ▸ FramedPoints.empty.orientation_sheet.symm)
  hom_tensor hf hg := hf.disjUnion hg
  tensor h h' := h.disjUnion h'
  tensorComp hf hg hh hk := FramedTwoCell.Underlies.inv
    (FramedTwoCell.Underlies.compDisjUnionIso hf hg hh hk)

open Canon.Bord2 SymmetricMonoidalBicategoryData in
/-- Where the unitors lie over the unitors, the braiding of two standard circles lies over the
braiding of the oriented circle with itself. -/
theorem FramedModel.braid_circleTurn (m n : ℤ)
    {R₁ : (unit : BordismPoints ℤˣ) ⟶ tensorObj unit unit}
    (hR₁ : (SymmetricMonoidalBicategoryData.rightUnitor
      (unit : FramedPoints)).hom.Underlies R₁)
    (k₁ : R₁ ≅ (SymmetricMonoidalBicategoryData.rightUnitor (unit : BordismPoints ℤˣ)).hom)
    {R : pairPoints (1 : ℤˣ) ⟶ tensorObj (pairPoints (1 : ℤˣ)) unit}
    (hR : (SymmetricMonoidalBicategoryData.rightUnitor FramedModel.pairEnd).hom.Underlies R)
    (k : R ≅ (SymmetricMonoidalBicategoryData.rightUnitor (pairPoints (1 : ℤˣ))).hom)
    {L : pairPoints (1 : ℤˣ) ⟶ tensorObj unit (pairPoints (1 : ℤˣ))}
    (hL : (SymmetricMonoidalBicategoryData.leftUnitor FramedModel.pairEnd).inv.Underlies L)
    (l : L ≅ (SymmetricMonoidalBicategoryData.leftUnitor (pairPoints (1 : ℤˣ))).inv) :
    FramedPoints.shadow.Cell
      (SymmetricMonoidalBicategory.endUnitBraiding
        (FramedModel.circleTurn m : (unit : FramedPoints) ⟶ unit)
        (FramedModel.circleTurn n)).hom
      (SymmetricMonoidalBicategory.endUnitBraiding (coevHom (1 : ℤˣ) ≫ evHom 1)
        (coevHom (1 : ℤˣ) ≫ evHom 1)).hom := by
  have hc := FramedModel.underlies_stateTurn
  have he := FramedModel.underlies_ev
  have hA := FramedPoints.shadow.hom_comp (a := (unit : FramedPoints)) (c := (unit : FramedPoints))
    (f := FramedModel.stateTurn m) (g := FramedModel.ev)
    (f' := coevHom (1 : ℤˣ)) (g' := evHom (1 : ℤˣ)) (hc m) he
  have hB := FramedPoints.shadow.hom_comp (a := (unit : FramedPoints)) (c := (unit : FramedPoints))
    (f := FramedModel.stateTurn n) (g := FramedModel.ev)
    (f' := coevHom (1 : ℤˣ)) (g' := evHom (1 : ℤˣ)) (hc n) he
  obtain ⟨θ, hθ⟩ := FramedPoints.shadow.exists_cell (FramedPoints.shadow.hom_comp hA hB)
    (FramedPoints.shadow.hom_comp hB hA)
    (SymmetricMonoidalBicategory.endUnitBraiding _ _).hom
  have := FramedPoints.shadow.eq_endUnitBraiding (hc m) he (hc n) he hR₁ k₁ hR k hL l
    (fun x ↦ @eq_id_of_isIso_coevaluation 1 x.hom x.isIso_hom)
    (fun x ↦ @eq_id_of_isIso_evaluation 1 x.hom x.isIso_hom)
    (fun x ↦ @eq_id_of_isIso_coevaluation 1 x.hom x.isIso_hom)
    (fun x ↦ @eq_id_of_isIso_evaluation 1 x.hom x.isIso_hom) hθ
  exact this ▸ hθ

end CobordismLow
