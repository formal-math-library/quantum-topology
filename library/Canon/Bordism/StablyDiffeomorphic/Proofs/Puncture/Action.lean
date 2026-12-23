/-
Actions of endomorphisms of an object on 1-cells, in a bicategory under a pseudofunctor.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Actions on 1-cells out of and into an object

Let `F` be a pseudofunctor, `e` an equivalence from `a` to the value `F o` and `G` the functor
from the endomorphisms of `o` to those of `a` which they give.  A 2-cell `Q : y ≫ f ⟶ f` makes a
2-cell `w : 𝟙 ⟶ G y` act on the 1-cell `e ≫ F f`; whiskered with the value of a 1-cell back into
`o` this action is the action of `w` on the composite through `Q` whiskered.  So an action which
is one from the left and one from the right commutes with the whiskered endomorphisms of the
1-cell, and one which squares to zero vanishes as soon as it has a generalised inverse.

## Main definitions

* `HandleCalculus.PseudofunctorAction.leftAct`, `rightAct`: the two actions.

## Main results

* `HandleCalculus.PseudofunctorAction.leftAct_whiskerRight`, `whiskerLeft_rightAct`: whiskered, they
  are the actions on the composite.
* `HandleCalculus.PseudofunctorAction.whiskerRight_eq_sq_comp`: the consequence of a generalised
  inverse.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

noncomputable section

namespace HandleCalculus.PseudofunctorAction

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- If an endomorphism `R` of `f`, whiskered with `g`, is also an endomorphism of `g` whiskered
with `f`, and `R` has a generalised inverse, then the whiskered endomorphism is its square
followed by something. -/
theorem whiskerRight_eq_sq_comp {f : a ⟶ b} {g : b ⟶ a} {R y : f ⟶ f} {R' : g ⟶ g}
    (h : R ▷ g = f ◁ R') (hy : R ≫ y ≫ R = R) :
    R ▷ g = R ▷ g ≫ R ▷ g ≫ y ▷ g := by
  conv_lhs => rw [← hy]
  rw [comp_whiskerRight, comp_whiskerRight]
  congr 1
  rw [h, ← whisker_exchange]

end Bicategory

section Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Bicategory.{w, v} C]
  (F : B ⥤ᵖ C) {o b : B} {a : C} (e : Bicategory.Equivalence a (F.obj o))

/-- The value of a composite through `o`, read between the values of its two factors. -/
def throughIso (f : o ⟶ b) (g : b ⟶ o) :
    (e.hom ≫ F.map f) ≫ F.map g ≫ e.inv ≅ e.hom ≫ F.map (f ≫ g) ≫ e.inv :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.hom
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp f g).symm e.inv)

/-- An endomorphism of `o` before a 1-cell out of `o`. -/
def beforeIso (y : o ⟶ o) (f : o ⟶ b) :
    (e.hom ≫ F.map y ≫ e.inv) ≫ e.hom ≫ F.map f ≅ e.hom ≫ F.map (y ≫ f) :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫ whiskerLeftIso (F.map y)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit (F.map f) ≪≫ λ_ _) ≪≫ (F.mapComp y f).symm)

/-- An endomorphism of `o` after a 1-cell into `o`. -/
def afterIso (g : b ⟶ o) (y : o ⟶ o) :
    (F.map g ≫ e.inv) ≫ e.hom ≫ F.map y ≫ e.inv ≅ F.map (g ≫ y) ≫ e.inv :=
  α_ _ _ _ ≪≫ whiskerLeftIso (F.map g) ((α_ _ _ _).symm ≪≫
    whiskerRightIso e.counit (F.map y ≫ e.inv) ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (F.mapComp g y).symm e.inv

/-- The action of `w` on a 1-cell out of `o` through `Q : y ≫ f ⟶ f`. -/
def leftAct {y : o ⟶ o} (w : 𝟙 a ⟶ e.hom ≫ F.map y ≫ e.inv) {f : o ⟶ b} (Q : y ≫ f ⟶ f) :
    e.hom ≫ F.map f ⟶ e.hom ≫ F.map f :=
  (λ_ _).inv ≫ w ▷ _ ≫ (beforeIso F e y f).hom ≫ e.hom ◁ F.map₂ Q

/-- The action of `w` on a 1-cell into `o` through `Q : g ≫ y ⟶ g`. -/
def rightAct {y : o ⟶ o} (w : 𝟙 a ⟶ e.hom ≫ F.map y ≫ e.inv) {g : b ⟶ o} (Q : g ≫ y ⟶ g) :
    F.map g ≫ e.inv ⟶ F.map g ≫ e.inv :=
  (ρ_ _).inv ≫ _ ◁ w ≫ (afterIso F e g y).hom ≫ F.map₂ Q ▷ e.inv

/-- The value of the inverse of an associator. -/
theorem map₂_associator_inv_eq {x₀ x₁ x₂ x₃ : B} (f : x₀ ⟶ x₁) (g : x₁ ⟶ x₂) (h : x₂ ⟶ x₃) :
    F.map₂ (α_ f g h).inv = (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≫
      (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv := by
  refine (cancel_epi (F.map₂ (α_ f g h).hom)).1 ?_
  rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id, F.map₂_associator]
  simp

/-- The action from the left, whiskered with a 1-cell into `o`, is the action on the composite
through the whiskered 2-cell. -/
theorem leftAct_whiskerRight {y : o ⟶ o} (w : 𝟙 a ⟶ e.hom ≫ F.map y ≫ e.inv) {f : o ⟶ b}
    (Q : y ≫ f ⟶ f) (g : b ⟶ o) :
    leftAct F e w Q ▷ (F.map g ≫ e.inv) ≫ (throughIso F e f g).hom =
      (throughIso F e f g).hom ≫ ((λ_ _).inv ≫ w ▷ _) ≫
        ((e.endFunctorCompIso _ _).hom ≫ e.hom ◁ (F.mapComp y (f ≫ g)).inv ▷ e.inv) ≫
          e.hom ◁ F.map₂ ((α_ y f g).inv ≫ Q ▷ g) ▷ e.inv := by
  simp only [Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight]
  have hn : (e.hom ≫ F.map y ≫ e.inv) ◁ (e.hom ◁ (F.mapComp f g).inv ▷ e.inv) ≫
      (e.endFunctorCompIso (F.map y) (F.map (f ≫ g))).hom =
        (e.endFunctorCompIso (F.map y) (F.map f ≫ F.map g)).hom ≫
          e.hom ◁ (F.map y ◁ (F.mapComp f g).inv) ▷ e.inv :=
    Functor.LaxMonoidal.μ_natural_right e.endFunctor _ _
  conv_rhs =>
    rw [show (throughIso F e f g).hom = ((α_ _ _ _).hom ≫ e.hom ◁ (α_ _ _ _).inv) ≫
        e.hom ◁ (F.mapComp f g).inv ▷ e.inv by simp [throughIso]]
    rw [Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, reassoc_of% hn]
  simp only [leftAct, beforeIso, throughIso, Equivalence.endFunctorCompIso, F.map₂_comp,
    F.map₂_whisker_right, map₂_associator_inv_eq F, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  bicategory

/-- The action from the right, whiskered with a 1-cell out of `o`, is the action on the composite
through the whiskered 2-cell. -/
theorem whiskerLeft_rightAct {y : o ⟶ o} (w : 𝟙 a ⟶ e.hom ≫ F.map y ≫ e.inv) {g : b ⟶ o}
    (Q : g ≫ y ⟶ g) (f : o ⟶ b) :
    (e.hom ≫ F.map f) ◁ rightAct F e w Q ≫ (throughIso F e f g).hom =
      (throughIso F e f g).hom ≫ ((ρ_ _).inv ≫ _ ◁ w) ≫
        ((e.endFunctorCompIso _ _).hom ≫ e.hom ◁ (F.mapComp (f ≫ g) y).inv ▷ e.inv) ≫
          e.hom ◁ F.map₂ ((α_ f g y).hom ≫ f ◁ Q) ▷ e.inv := by
  simp only [Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight]
  have hn : (e.hom ◁ (F.mapComp f g).inv ▷ e.inv) ▷ (e.hom ≫ F.map y ≫ e.inv) ≫
      (e.endFunctorCompIso (F.map (f ≫ g)) (F.map y)).hom =
        (e.endFunctorCompIso (F.map f ≫ F.map g) (F.map y)).hom ≫
          e.hom ◁ ((F.mapComp f g).inv ▷ F.map y) ▷ e.inv :=
    Functor.LaxMonoidal.μ_natural_left e.endFunctor _ _
  conv_rhs =>
    rw [show (throughIso F e f g).hom = ((α_ _ _ _).hom ≫ e.hom ◁ (α_ _ _ _).inv) ≫
        e.hom ◁ (F.mapComp f g).inv ▷ e.inv by simp [throughIso]]
    rw [Category.assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      reassoc_of% hn]
  simp only [rightAct, afterIso, throughIso, Equivalence.endFunctorCompIso, F.map₂_comp,
    F.map₂_whisker_left, F.map₂_associator, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc]
  bicategory

end Pseudofunctor

end HandleCalculus.PseudofunctorAction
