/-
The unit and counit of the copants and pants from their values after the cup.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Unit
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Module
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SlideLoop

/-!
# `ε` and `ε†` lifted from the loop at the cup

The torus is a map of modules.  Opening a unit on the second input and sliding the torus to it by
`iotaR` shows that `ε` and `ε†` are their values `u ◁ ε`, `u ◁ ε†` after the cup, tensored with
an identity and pasted with structure cells, the right unit and `iotaR`.

## Main definitions

* `BordismPresentation.loopClose`, `BordismPresentation.loopOpen`: the two composites.

## Main results

* `BordismPresentation.epsilon_eq_loop`, `BordismPresentation.epsilonDagger_eq_loop`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar MappingClass

section Section_

variable {B : Type u} [Bicategory.{w, v} B] {a c e : B} {m : c ⟶ a} {p : a ⟶ c}
  (i : p ≫ m ≅ 𝟙 a)

/-- A cell is read after a section of `m` from the cell whiskered by `m`. -/
theorem eq_section_whiskerLeft {t t' : a ⟶ e} (x : t ⟶ t') :
    x = (λ_ t).inv ⊗≫ i.inv ▷ t ⊗≫ p ◁ (m ◁ x) ⊗≫ i.hom ▷ t' ⊗≫ 𝟙 t' := by
  calc x = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ▷ t ⊗≫ x := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ i.inv ▷ t ⊗≫ (i.hom ▷ t ≫ 𝟙 a ◁ x) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Section_

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X Y Y' : B}

/-- A cell to an identity tensored on the second input, after `1 ⊗ k`. -/
theorem whiskerLeft_tensor_close (k : Y ⟶ Y') {t : Y' ⟶ Y'} (x : t ⟶ 𝟙 Y') :
    S.tensorHom (𝟙 X) k ◁ (tensorMap₂ S.tensor (𝟙 (𝟙 X)) x ≫ (S.tensorIdIso X Y').hom) ≫
        (ρ_ _).hom =
      (S.tensorCompLeft X k t).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) (k ◁ x ≫ (ρ_ k).hom) := by
  rw [← Category.comp_id (𝟙 (𝟙 X)), tensorMap₂_comp, Category.comp_id,
    tensorMap₂_whiskerLeft_right, tensorMap₂_rightUnitor_right]
  simp

/-- A cell out of an identity tensored on the second input, after `1 ⊗ k`. -/
theorem whiskerLeft_tensor_open (k : Y ⟶ Y') {t : Y' ⟶ Y'} (x : 𝟙 Y' ⟶ t) :
    (ρ_ _).inv ≫
        S.tensorHom (𝟙 X) k ◁ ((S.tensorIdIso X Y').inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 X)) x) =
      tensorMap₂ S.tensor (𝟙 (𝟙 X)) ((ρ_ k).inv ≫ k ◁ x) ≫ (S.tensorCompLeft X k t).hom := by
  rw [← Category.comp_id (𝟙 (𝟙 X)), tensorMap₂_comp, Category.comp_id,
    tensorMap₂_inv_right S (ρ_ k) (S.tensorCompLeft X k (𝟙 Y') ≪≫
      whiskerLeftIso _ (S.tensorIdIso X Y') ≪≫ ρ_ _) (tensorMap₂_rightUnitor_right S k),
    tensorMap₂_whiskerLeft_right]
  simp

end Tensor

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The 1-cell which puts a unit on the second input. -/
abbrev unitPath : D.obj ⟶ N.monoidal.tensorObj D.obj D.obj :=
  N.monoidal.tensorUnit.rInvApp D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.unit

/-- The unit on the second input is a section of the multiplication, with plain ends. -/
abbrev unitSection : unitPath D ≫ D.mul ≅ 𝟙 D.obj :=
  unitIso D

variable (h : D.IsRibbon)

/-- A unit opened on the second input, the torus slid to it, its loop at the cup closed, the unit
closed. -/
def loopClose : torus D ⟶ 𝟙 D.obj :=
  (λ_ (torus D)).inv ⊗≫ (unitSection D).inv ▷ torus D ⊗≫
    unitPath D ◁
      (iotaR h).hom ⊗≫
    N.monoidal.tensorUnit.rInvApp D.obj ◁
      ((N.monoidal.tensorCompLeft D.obj D.unit (torus D)).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (D.unit ◁ D.epsilon ≫ (ρ_ D.unit).hom)) ▷
        D.mul ⊗≫ (unitSection D).hom

/-- A unit opened on the second input, a loop opened at the cup, the torus slid back, the unit
closed. -/
def loopOpen : 𝟙 D.obj ⟶ torus D :=
  (unitSection D).inv ⊗≫
    N.monoidal.tensorUnit.rInvApp D.obj ◁
      (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) ((ρ_ D.unit).inv ≫ D.unit ◁ D.epsilonDagger) ≫
        (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).hom) ▷ D.mul ⊗≫
    unitPath D ◁
      (iotaR h).inv ⊗≫ (unitSection D).hom ▷ torus D ⊗≫ 𝟙 _

/-- **`ε` is lifted from its value after the cup.** -/
theorem epsilon_eq_loop : D.epsilon = loopClose D h := by
  have e := iotaR_epsilon h
  conv_lhs => rw [eq_section_whiskerLeft (unitSection D) D.epsilon]
  rw [show D.mul ◁ D.epsilon = (iotaR h).hom ≫
      (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilon ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫ (λ_ D.mul).hom ≫ (ρ_ D.mul).inv from
    (Iso.eq_comp_inv (ρ_ D.mul)).2 e.symm |>.trans (by simp only [Category.assoc]),
    loopClose, ← whiskerLeft_tensor_close]
  bicategory

/-- **`ε†` is lifted from its value after the cup.** -/
theorem epsilonDagger_eq_loop : D.epsilonDagger = loopOpen D h := by
  have e := epsilonDagger_iotaR h
  conv_lhs => rw [eq_section_whiskerLeft (unitSection D) D.epsilonDagger]
  rw [show D.mul ◁ D.epsilonDagger = (ρ_ D.mul).hom ≫ (λ_ D.mul).inv ≫
      ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilonDagger) ▷ D.mul ≫ (iotaR h).inv
    from ((Iso.inv_comp_eq (ρ_ D.mul)).1 ((Iso.eq_comp_inv (iotaR h)).2
      ((Category.assoc _ _ _).trans e))).trans (by simp only [Category.assoc]),
    loopOpen, ← whiskerLeft_tensor_open]
  bicategory

end BordismPresentation
