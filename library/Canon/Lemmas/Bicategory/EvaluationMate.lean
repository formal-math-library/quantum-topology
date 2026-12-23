/-
Evaluation at an object, along the mates of an adjunction.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Evaluation at an object along mates

A pseudofunctor `Φ` to categories and an object `X` of `Φ a` send a 2-morphism between
1-morphisms out of `a` to a morphism between the values of their functors at `X`. For an
adjunction `l ⊣ r` the bijection `(f ≫ l ⟶ h) ≃ (f ⟶ h ≫ r)` becomes the bijection of the
adjunction of functors, so surjectivity of the evaluation passes between the two sides, and the
evaluations vanish together when the functors preserve zero morphisms.

* `CategoryTheory.Pseudofunctor.surjective_app_homEquiv₂_iff`: surjectivity.
* `CategoryTheory.Pseudofunctor.app_homEquiv₂`: the value of a mate.
* `CategoryTheory.Pseudofunctor.app_homEquiv₂_eq_zero_iff`: the vanishing.
-/

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w v u v' u'

variable {B : Type u} [Bicategory.{w, v} B] (Φ : Pseudofunctor B Cat.{v', u'}) {a b c : B}
  {l : b ⟶ c} {r : c ⟶ b}

/-- The adjunction of functors of an adjunction. -/
def functorAdjunction (adj : l ⊣ r) : (Φ.map l).toFunctor ⊣ (Φ.map r).toFunctor :=
  CategoryTheory.Adjunction.ofCat (Φ.mapAdjunction adj)

variable (adj : l ⊣ r) {f : a ⟶ b} {h : a ⟶ c} (X : Φ.obj a)

/-- The value at an object of a mate is the mate of the value. -/
theorem app_homEquiv₂ (y : f ≫ l ⟶ h) :
    (Φ.map₂ (adj.homEquiv₂ y)).toNatTrans.app X =
      (Φ.functorAdjunction adj).homEquiv _ _
          ((Φ.mapComp f l).inv.toNatTrans.app X ≫ (Φ.map₂ y).toNatTrans.app X) ≫
        (Φ.mapComp h r).inv.toNatTrans.app X := by
  rw [Adjunction.homEquiv₂_apply]
  simp [functorAdjunction, CategoryTheory.Adjunction.homEquiv_unit, Functor.map_comp,
    Φ.map₂_whisker_left, Φ.map₂_whisker_right, Φ.map₂_associator, Φ.map₂_right_unitor,
    PrelaxFunctor.map₂_comp, Φ.map₂_iso_inv]

include adj in
/-- The evaluations are surjective on one side of an adjunction exactly when they are on the
other. -/
theorem surjective_app_homEquiv₂_iff :
    (Function.Surjective fun y : f ≫ l ⟶ h => (Φ.map₂ y).toNatTrans.app X) ↔
      Function.Surjective fun x : f ⟶ h ≫ r => (Φ.map₂ x).toNatTrans.app X := by
  let e₁ := Cat.Hom.toNatIso (Φ.mapComp f l)
  let e₂ := Cat.Hom.toNatIso (Φ.mapComp h r)
  let E := ((Iso.homCongr (e₁.app X) (Iso.refl ((Φ.map h).toFunctor.obj X))).trans
    ((Φ.functorAdjunction adj).homEquiv _ _)).trans
      (Iso.homCongr (Iso.refl _) (e₂.app X).symm)
  have key : ∀ y : f ≫ l ⟶ h, (Φ.map₂ (adj.homEquiv₂ y)).toNatTrans.app X =
      E ((Φ.map₂ y).toNatTrans.app X) := fun y => by
    rw [Φ.app_homEquiv₂ adj X y]
    simp [E, e₁, e₂, Iso.homCongr]
  rw [← Function.Surjective.of_comp_iff (fun x => (Φ.map₂ x).toNatTrans.app X)
    adj.homEquiv₂.surjective]
  change _ ↔ Function.Surjective fun y => (Φ.map₂ (adj.homEquiv₂ y)).toNatTrans.app X
  simp only [key]
  exact (Function.Surjective.of_comp_iff' E.bijective _).symm

/-- When the functors preserve zero morphisms, the value of a mate vanishes exactly when the
value of the 2-morphism does. -/
theorem app_homEquiv₂_eq_zero_iff [∀ a, Limits.HasZeroMorphisms (Φ.obj a)]
    [(Φ.map l).toFunctor.PreservesZeroMorphisms] [(Φ.map r).toFunctor.PreservesZeroMorphisms]
    (y : f ≫ l ⟶ h) :
    (Φ.map₂ (adj.homEquiv₂ y)).toNatTrans.app X = 0 ↔ (Φ.map₂ y).toNatTrans.app X = 0 := by
  rw [Φ.app_homEquiv₂ adj X y]
  constructor
  · intro h0
    have h2 := congrArg (((Φ.functorAdjunction adj).homEquiv _ _).symm)
      ((Limits.zero_of_comp_mono _ h0))
    rw [Equiv.symm_apply_apply, CategoryTheory.Adjunction.homEquiv_counit, Functor.map_zero,
      Limits.zero_comp] at h2
    exact Limits.zero_of_epi_comp _ h2
  · intro h0
    rw [h0, Limits.comp_zero, CategoryTheory.Adjunction.homEquiv_unit, Functor.map_zero,
      Limits.comp_zero, Limits.zero_comp]

end CategoryTheory.Pseudofunctor
