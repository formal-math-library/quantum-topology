/-
A unit torus at the first input.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopLift

/-!
# A unit torus at the first input

A torus after the cup, multiplied into the first input, is the torus, by the right Frobeniusator
and the left unit.  Through this isomorphism `ε` and `ε†` are `u ◁ ε` and `u ◁ ε†` tensored with
an identity.

## Main definitions

* `BordismPresentation.unitTorusIso`: the isomorphism.

## Main results

* `BordismPresentation.epsilon_eq_unitTorus`, `BordismPresentation.epsilonDagger_eq_unitTorus`.
-/

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar MappingClass

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X Y Y' : B}

/-- A cell to an identity tensored on the first input, after `k ⊗ 1`. -/
theorem whiskerLeft_tensor_close_left (k : Y ⟶ Y') {t : Y' ⟶ Y'} (x : t ⟶ 𝟙 Y') :
    S.tensorHom k (𝟙 X) ◁ (tensorMap₂ S.tensor x (𝟙 (𝟙 X)) ≫ (S.tensorIdIso Y' X).hom) ≫
        (ρ_ _).hom =
      (S.tensorCompRight k t X).inv ≫ tensorMap₂ S.tensor (k ◁ x ≫ (ρ_ k).hom) (𝟙 (𝟙 X)) := by
  rw [← Category.comp_id (𝟙 (𝟙 X)), tensorMap₂_comp, Category.comp_id,
    tensorMap₂_whiskerLeft_left, tensorMap₂_rightUnitor_left]
  simp

/-- A cell out of an identity tensored on the first input, after `k ⊗ 1`. -/
theorem whiskerLeft_tensor_open_left (k : Y ⟶ Y') {t : Y' ⟶ Y'} (x : 𝟙 Y' ⟶ t) :
    (ρ_ _).inv ≫
        S.tensorHom k (𝟙 X) ◁ ((S.tensorIdIso Y' X).inv ≫ tensorMap₂ S.tensor x (𝟙 (𝟙 X))) =
      tensorMap₂ S.tensor ((ρ_ k).inv ≫ k ◁ x) (𝟙 (𝟙 X)) ≫ (S.tensorCompRight k t X).hom := by
  rw [← Category.comp_id (𝟙 (𝟙 X)), tensorMap₂_comp, Category.comp_id,
    tensorMap₂_inv_left S (ρ_ k) (S.tensorCompRight k (𝟙 Y') X ≪≫
      whiskerLeftIso _ (S.tensorIdIso Y' X) ≪≫ ρ_ _) (tensorMap₂_rightUnitor_left S k),
    tensorMap₂_whiskerLeft_left]
  simp

end Tensor

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- An empty first input. -/
abbrev unitLetter : D.obj ⟶ N.monoidal.tensorObj N.monoidal.tensorUnit.unit D.obj :=
  N.monoidal.tensorUnit.leftUnitor.inv.app D.obj

/-- The unit on the first input. -/
abbrev unitPath' : D.obj ⟶ N.monoidal.tensorObj D.obj D.obj :=
  unitLetter D ≫ N.monoidal.tensorHom D.unit (𝟙 D.obj)

/-- The unit on the first input is a section of the multiplication, with plain ends. -/
abbrev unitSection' : unitPath' D ≫ D.mul ≅ 𝟙 D.obj :=
  unitIso' D

/-- A torus after the cup multiplied into the first input is the torus. -/
def unitTorusIso (h : D.RigidityLaw) :
    (unitLetter D ≫
      N.monoidal.tensorHom ((D.unit ≫ D.comul) ≫ D.mul) (𝟙 D.obj)) ≫ D.mul ≅ torus D :=
  whiskerRightIso (whiskerLeftIso _
      (N.monoidal.tensorHomIso (α_ _ _ _) (Iso.refl _) ≪≫
        N.monoidal.tensorCompRight D.unit (torus D) D.obj)) D.mul ≪⊗≫
    whiskerLeftIso (unitPath' D)
      (slide (frobeniusatorRightIso D h) D.assoc ≪≫
        whiskerRightIso (N.monoidal.tensorCompRight D.comul D.mul D.obj).symm D.mul).symm ≪⊗≫
    whiskerRightIso (unitSection' D) (torus D) ≪⊗≫ Iso.refl _

/-- **`ε†` is its value after the cup at the first input.** -/
theorem epsilonDagger_eq_unitTorus (hD : D.IsRibbon) (h : D.RigidityLaw) :
    D.epsilonDagger = (unitSection' D).inv ≫
      (unitLetter D ◁
        tensorMap₂ N.monoidal.tensor ((ρ_ D.unit).inv ≫ D.unit ◁ D.epsilonDagger ≫ (α_ _ _ _).inv)
          (𝟙 (𝟙 D.obj))) ▷ D.mul ≫ (unitTorusIso D h).hom := by
  have e := epsilonDagger_iotaL hD
  conv_lhs => rw [eq_section_whiskerLeft (unitSection' D) D.epsilonDagger]
  rw [show D.mul ◁ D.epsilonDagger = (ρ_ D.mul).hom ≫ (λ_ D.mul).inv ≫
      ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor D.epsilonDagger (𝟙 (𝟙 D.obj))) ▷ D.mul ≫ (iotaL hD).inv
    from ((Iso.inv_comp_eq (ρ_ D.mul)).1 ((Iso.eq_comp_inv (iotaL hD)).2
      ((Category.assoc _ _ _).trans e))).trans (by simp only [Category.assoc])]
  rw [show unitTorusIso D h = whiskerRightIso (whiskerLeftIso _
      (N.monoidal.tensorHomIso (α_ _ _ _) (Iso.refl _) ≪≫
        N.monoidal.tensorCompRight D.unit (torus D) D.obj)) D.mul ≪⊗≫
    whiskerLeftIso (unitPath' D) (iotaL hD).symm ≪⊗≫
    whiskerRightIso (unitSection' D) (torus D) ≪⊗≫ Iso.refl _ from rfl]
  have key : tensorMap₂ N.monoidal.tensor
        ((ρ_ D.unit).inv ≫ D.unit ◁ D.epsilonDagger ≫ (α_ _ _ _).inv) (𝟙 (𝟙 D.obj)) ≫
      ((N.monoidal.tensorHomIso (α_ _ _ _) (Iso.refl _)).hom ≫
        (N.monoidal.tensorCompRight D.unit (torus D) D.obj).hom) =
      (ρ_ _).inv ≫ N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁
        ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
          tensorMap₂ N.monoidal.tensor D.epsilonDagger (𝟙 (𝟙 D.obj))) := by
    rw [whiskerLeft_tensor_open_left, ← Category.assoc]
    congr 1
    simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom]
    rw [← Category.comp_id (𝟙 (𝟙 D.obj))]
    erw [← tensorMap₂_comp]
    simp
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  generalize N.monoidal.tensorHomIso (α_ D.unit D.comul D.mul) (Iso.refl (𝟙 D.obj)) = P at key ⊢
  generalize N.monoidal.tensorCompRight D.unit (torus D) D.obj = Q at key ⊢
  generalize (N.monoidal.tensorIdIso D.obj D.obj).inv ≫
    tensorMap₂ N.monoidal.tensor D.epsilonDagger (𝟙 (𝟙 D.obj)) = x at key ⊢
  generalize tensorMap₂ N.monoidal.tensor
    ((ρ_ D.unit).inv ≫ D.unit ◁ D.epsilonDagger ≫ (α_ _ _ _).inv) (𝟙 (𝟙 D.obj)) = y at key ⊢
  generalize (iotaL hD) = I
  calc _ = (unitSection' D).inv ⊗≫
        (unitLetter D ◁ ((ρ_ (N.monoidal.tensorHom D.unit (𝟙 D.obj))).inv ≫
          N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ x)) ▷ D.mul ⊗≫
        unitPath' D ◁ I.inv ⊗≫ (unitSection' D).hom ▷ torus D ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← key]; bicategory

/-- **`ε` is its value after the cup at the first input.** -/
theorem epsilon_eq_unitTorus (hD : D.IsRibbon) (h : D.RigidityLaw) :
    D.epsilon = (unitTorusIso D h).inv ≫
      (unitLetter D ◁
        tensorMap₂ N.monoidal.tensor ((α_ _ _ _).hom ≫ D.unit ◁ D.epsilon ≫ (ρ_ D.unit).hom)
          (𝟙 (𝟙 D.obj))) ▷ D.mul ≫ (unitSection' D).hom := by
  have e := iotaL_epsilon hD
  conv_lhs => rw [eq_section_whiskerLeft (unitSection' D) D.epsilon]
  rw [show D.mul ◁ D.epsilon = (iotaL hD).hom ≫
      (tensorMap₂ N.monoidal.tensor D.epsilon (𝟙 (𝟙 D.obj)) ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫ (λ_ D.mul).hom ≫ (ρ_ D.mul).inv from
    (Iso.eq_comp_inv (ρ_ D.mul)).2 e.symm |>.trans (by simp only [Category.assoc])]
  rw [show unitTorusIso D h = whiskerRightIso (whiskerLeftIso _
      (N.monoidal.tensorHomIso (α_ _ _ _) (Iso.refl _) ≪≫
        N.monoidal.tensorCompRight D.unit (torus D) D.obj)) D.mul ≪⊗≫
    whiskerLeftIso (unitPath' D) (iotaL hD).symm ≪⊗≫
    whiskerRightIso (unitSection' D) (torus D) ≪⊗≫ Iso.refl _ from rfl]
  have key : ((N.monoidal.tensorCompRight D.unit (torus D) D.obj).inv ≫
        (N.monoidal.tensorHomIso (α_ _ _ _) (Iso.refl _)).inv) ≫
      tensorMap₂ N.monoidal.tensor
        ((α_ _ _ _).hom ≫ D.unit ◁ D.epsilon ≫ (ρ_ D.unit).hom) (𝟙 (𝟙 D.obj)) =
      N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁
        (tensorMap₂ N.monoidal.tensor D.epsilon (𝟙 (𝟙 D.obj)) ≫
          (N.monoidal.tensorIdIso D.obj D.obj).hom) ≫ (ρ_ _).hom := by
    rw [whiskerLeft_tensor_close_left, Category.assoc]
    congr 1
    simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv]
    rw [← Category.comp_id (𝟙 (𝟙 D.obj))]
    erw [← tensorMap₂_comp]
    simp
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  generalize N.monoidal.tensorHomIso (α_ D.unit D.comul D.mul) (Iso.refl (𝟙 D.obj)) = P at key ⊢
  generalize N.monoidal.tensorCompRight D.unit (torus D) D.obj = Q at key ⊢
  generalize tensorMap₂ N.monoidal.tensor D.epsilon (𝟙 (𝟙 D.obj)) ≫
    (N.monoidal.tensorIdIso D.obj D.obj).hom = x at key ⊢
  generalize tensorMap₂ N.monoidal.tensor
    ((α_ _ _ _).hom ≫ D.unit ◁ D.epsilon ≫ (ρ_ D.unit).hom) (𝟙 (𝟙 D.obj)) = y at key ⊢
  generalize (iotaL hD) = I
  calc _ = 𝟙 _ ⊗≫ (unitSection' D).inv ▷ torus D ⊗≫ unitPath' D ◁ I.hom ⊗≫
        (unitLetter D ◁ (N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ x ≫ (ρ_ _).hom)) ▷ D.mul ⊗≫
          (unitSection' D).hom := by bicategory
    _ = _ := by rw [← key]; bicategory

end BordismPresentation
