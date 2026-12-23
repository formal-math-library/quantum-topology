/-
Standard joins and splits after an exchange of components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Exchange
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Row
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Joins and splits after an exchange

When a square carrying the first-factor action is compatible with the left unitor and with the
slide of one torus, exchanging two components before joining them is joining them and pushing one
row past the other, and splitting a component and exchanging is pushing and splitting.

## Main results

* `BordismPresentation.JoinSwap.endUnitBraiding_standardJoin`.
* `BordismPresentation.JoinSwap.standardSplit_endUnitBraiding`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalBicategory (endUnitBraiding)
open BordismPresentation.MappingClass BordismPresentation.Planar BordismPresentation.ScalarSlide
open BordismPresentation.StandardHandle

noncomputable section

namespace BordismPresentation.JoinSwap

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N} (h : D.IsRibbon)
  {e : Push.Forest.Carries (pairAction D) D.mul D.mul}
  {s : (Canon.SymmetricMonoidalBicategoryData.leftUnitor (tensorObj D.obj D.obj)).hom ≅
    tensorHom D.unit (𝟙 (tensorObj D.obj D.obj)) ≫ pairAction D}
  (hs : IsCompatible (leftUnitorNat D.mul) (pull D.unit e) s D.leftUnit.symm)
  (he : ∃ z, IsCompatible (pull (torus D) e)
    (BicatSquare.paste e (u' := tensorHom (torus D) (𝟙 D.obj)) (v' := torus D) (h := D.mul)
      (iotaL h)) z (iotaL h).symm)
variable (D) in
/-- The multiplication after the unit, compared with the right unit constraint. -/
abbrev unitSquare : BicatSquare (rightAction D.obj) D.mul (tensorHom (𝟙 D.obj) D.unit) (𝟙 D.obj) :=
  D.rightUnit ≪≫ (ρ_ _).symm

/-- The rows exchanged inside one component. -/
abbrev rowExchange (a b : ℕ) : surface D (b + a) ⟶ surface D (a + b) :=
  D.unit ◁ ((towerAdd D a b).inv ≫ (pushTower h a b).hom ≫ (towerAdd D b a).hom) ▷ D.counit

include hs he in
/-- **Two components exchanged and joined are joined and their rows exchanged.** -/
theorem endUnitBraiding_standardJoin (a b : ℕ) :
    (endUnitBraiding (surface D a) (surface D b)).hom ≫ join D b a =
      join D a b ≫ rowExchange h a b := by
  have hB := biadjointLaw_of_isRibbon h
  let J : surface D b ≫ D.unit ⟶ D.unit ≫ tower D b :=
    𝟙 _ ⊗≫ (D.unit ≫ tower D b) ◁ D.mu ⊗≫ 𝟙 _
  obtain ⟨μ, hΩ⟩ := exists_absorb_unit (surface D b) (unitSquare D) D.leftUnit.symm
    (iotaPow h b).symm ((scalarSlide (surface D b) D.unit).hom ≫
      (scalarUnit (surface D b)).hom ▷ D.unit ≫ J)
  have k := endUnitBraiding_join (pushTower h a b) D.nu D.mu hB.2.1.2 _
    (absorb_tower h (surface D b) hs he b μ a) hΩ
  simp only [join, surfaceAdd, rowExchange]
  generalize (endUnitBraiding (surface D a) (surface D b)).hom = B at k ⊢
  calc
    _ = (B ≫ (𝟙 _ ⊗≫ (D.unit ≫ tower D b) ◁ D.mu ▷ (tower D a ≫ D.counit) ⊗≫
          𝟙 (D.unit ≫ (tower D b ≫ tower D a) ≫ D.counit))) ≫
        D.unit ◁ (towerAdd D b a).hom ▷ D.counit := by bicategory
    _ = (𝟙 _ ⊗≫ (D.unit ≫ tower D a) ◁ D.mu ▷ (tower D b ≫ D.counit) ⊗≫
          𝟙 (D.unit ≫ (tower D a ≫ tower D b) ≫ D.counit)) ≫
        D.unit ◁ (((towerAdd D a b).hom ≫ (towerAdd D a b).inv) ≫ (pushTower h a b).hom ≫
          (towerAdd D b a).hom) ▷ D.counit := by
      rw [k, Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

include hs he in
/-- **A component split and exchanged has its rows exchanged and is split.** -/
theorem standardSplit_endUnitBraiding (a b : ℕ) :
    split D a b ≫ (endUnitBraiding (surface D a) (surface D b)).hom =
      rowExchange h a b ≫ split D b a := by
  have hB := biadjointLaw_of_isRibbon h
  let J : D.unit ≫ tower D b ⟶ surface D b ≫ D.unit :=
    𝟙 _ ⊗≫ (D.unit ≫ tower D b) ◁ D.muDagger ⊗≫ 𝟙 _
  obtain ⟨μ, hΩ⟩ := exists_emit_unit (surface D b) (unitSquare D) D.leftUnit.symm
    (iotaPow h b).symm (J ≫ (scalarUnit (surface D b)).inv ▷ D.unit ≫
      (scalarSlide (surface D b) D.unit).inv)
  replace hΩ := congrArg (· ≫ (scalarSlide (surface D b) D.unit).hom ≫
    (scalarUnit (surface D b)).hom ▷ D.unit) hΩ
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight, Category.comp_id] at hΩ
  have k := split_endUnitBraiding (pushTower h a b) D.nuDagger D.muDagger hB.2.2.2.1 _
    (emit_tower h (surface D b) hs he b μ a) hΩ
  simp only [split, rowExchange]
  generalize (endUnitBraiding (surface D a) (surface D b)).hom = B at k ⊢
  calc
    _ = D.unit ◁ (towerAdd D a b).inv ▷ D.counit ≫
        ((𝟙 (D.unit ≫ (tower D a ≫ tower D b) ≫ D.counit) ⊗≫
          (D.unit ≫ tower D a) ◁ D.muDagger ▷ (tower D b ≫ D.counit) ⊗≫ 𝟙 _) ≫
        B) := by
      bicategory
    _ = D.unit ◁ ((towerAdd D a b).inv ≫ (pushTower h a b).hom ≫
          ((towerAdd D b a).hom ≫ (towerAdd D b a).inv)) ▷ D.counit ≫
        (𝟙 (D.unit ≫ (tower D b ≫ tower D a) ≫ D.counit) ⊗≫
          (D.unit ≫ tower D b) ◁ D.muDagger ▷ (tower D a ≫ D.counit) ⊗≫ 𝟙 _) := by
      rw [k, Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

end BordismPresentation.JoinSwap
