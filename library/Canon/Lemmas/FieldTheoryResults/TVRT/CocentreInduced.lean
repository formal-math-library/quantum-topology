/-
Twisted half-braidings induced along jointly monic or jointly epic families.
-/
import Canon.Lemmas.FieldTheoryResults.TVRT.CocentreLinear
import Canon.Lemmas.TensorCat.TwistedHalfBraiding

/-!
# Induced twisted half-braidings

Isomorphisms `Y ⊗ U ≅ Uᘁᘁ ⊗ Y` that a jointly monic family of morphisms from `Y`, or an epimorphism
onto `Y`, compares with given twisted half-braidings are themselves a twisted half-braiding.

* `FieldTheoryResults.TVRT.ofJointlyMono`, `FieldTheoryResults.TVRT.ofEpi`: the objects so given.
-/

noncomputable section

namespace FieldTheoryResults.TVRT

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCocenter (ofRigid forget halfBraiding)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An object with a twisted half-braiding from isomorphisms that are natural and split at tensor
products; the value at the unit follows. -/
def ofMultiplicative (Y : C) (b : ∀ U : C, Y ⊗ U ≅ ((Uᘁ : C)ᘁ : C) ⊗ Y)
    (hn : ∀ {U V : C} (f : U ⟶ V), Y ◁ f ≫ (b V).hom = (b U).hom ≫ (fᘁ)ᘁ ▷ Y)
    (ht : ∀ U V : C, (b (U ⊗ V)).hom =
      (α_ Y U V).inv ≫ (b U).hom ▷ V ≫ (α_ ((Uᘁ : C)ᘁ : C) Y V).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ (b V).hom ≫ (α_ ((Uᘁ : C)ᘁ : C) ((Vᘁ : C)ᘁ : C) Y).inv ≫
          inv (doubleDualTensorHom U V) ▷ Y) : ofRigid C :=
  DrinfeldCocenter.mk Y ⟨b, fun _ _ f => hn f, twisted_unit_of_tensor b hn ht, ht⟩

section Mono

variable {ι : Type*} {Y : C} (X : ι → ofRigid C) (p : ∀ j, Y ⟶ (forget C).obj (X j))
  (b : ∀ U : C, Y ⊗ U ≅ ((Uᘁ : C)ᘁ : C) ⊗ Y)
  (hb : ∀ (U : C) j, (b U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ p j =
    p j ▷ U ≫ (halfBraiding (X j) U).hom)
  (hm : ∀ (W : C) {Z : C} (a c : Z ⟶ W ⊗ Y), (∀ j, a ≫ W ◁ p j = c ≫ W ◁ p j) → a = c)

include hb hm in
/-- Isomorphisms compared with twisted half-braidings by a jointly monic family are natural. -/
theorem natural_of_jointlyMono {U V : C} (f : U ⟶ V) :
    Y ◁ f ≫ (b V).hom = (b U).hom ≫ (fᘁ)ᘁ ▷ Y := by
  refine hm _ _ _ fun j => ?_
  rw [Category.assoc, Category.assoc, hb, whisker_exchange_assoc, halfBraiding_natural,
    ← whisker_exchange, reassoc_of% (hb U j)]

include hb hm in
/-- Isomorphisms compared with twisted half-braidings by a jointly monic family split at tensor
products. -/
theorem multiplicative_of_jointlyMono (U V : C) :
    (b (U ⊗ V)).hom =
      (α_ Y U V).inv ≫ (b U).hom ▷ V ≫ (α_ ((Uᘁ : C)ᘁ : C) Y V).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ (b V).hom ≫ (α_ ((Uᘁ : C)ᘁ : C) ((Vᘁ : C)ᘁ : C) Y).inv ≫
          inv (doubleDualTensorHom U V) ▷ Y := by
  refine hm _ _ _ fun j => ?_
  simp only [Category.assoc]
  rw [hb, halfBraiding_mul, ← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hb, MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc]

/-- The object whose twisted half-braiding a jointly monic family compares with given ones. -/
def ofJointlyMono : ofRigid C :=
  ofMultiplicative Y b (fun f => natural_of_jointlyMono X p b hb hm f)
    (multiplicative_of_jointlyMono X p b hb hm)

end Mono

section Epi

variable {Y : C} (X : ofRigid C) (q : (forget C).obj X ⟶ Y)
  (b : ∀ U : C, Y ⊗ U ≅ ((Uᘁ : C)ᘁ : C) ⊗ Y)
  (hb : ∀ U : C, q ▷ U ≫ (b U).hom = (halfBraiding X U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ q)
  (he : ∀ U : C, Epi (q ▷ U))

include hb he in
/-- Isomorphisms compared with a twisted half-braiding by an epimorphism are natural. -/
theorem natural_of_epi {U V : C} (f : U ⟶ V) :
    Y ◁ f ≫ (b V).hom = (b U).hom ≫ (fᘁ)ᘁ ▷ Y := by
  have := he U
  rw [← cancel_epi (q ▷ U), ← whisker_exchange_assoc, hb, halfBraiding_natural_assoc,
    reassoc_of% (hb U), whisker_exchange]

include hb he in
/-- Isomorphisms compared with a twisted half-braiding by an epimorphism split at tensor
products. -/
theorem multiplicative_of_epi (U V : C) :
    (b (U ⊗ V)).hom =
      (α_ Y U V).inv ≫ (b U).hom ▷ V ≫ (α_ ((Uᘁ : C)ᘁ : C) Y V).hom ≫
        ((Uᘁ : C)ᘁ : C) ◁ (b V).hom ≫ (α_ ((Uᘁ : C)ᘁ : C) ((Vᘁ : C)ᘁ : C) Y).inv ≫
          inv (doubleDualTensorHom U V) ▷ Y := by
  have := he (U ⊗ V)
  rw [← cancel_epi (q ▷ (U ⊗ V)), hb, halfBraiding_mul, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hb, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [Category.assoc]

/-- The object whose twisted half-braiding an epimorphism compares with a given one. -/
def ofEpi : ofRigid C :=
  ofMultiplicative Y b (fun f => natural_of_epi X q b hb he f) (multiplicative_of_epi X q b hb he)

end Epi

end FieldTheoryResults.TVRT
