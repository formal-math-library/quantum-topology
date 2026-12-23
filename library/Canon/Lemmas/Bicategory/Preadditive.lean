/-
Characterisations and examples of locally preadditive bicategories.
-/
import Canon.Bicategory.Preadditive
import Canon.Lemmas.Bicategory.Examples
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Locally preadditive bicategories: characterisation, examples and a non-example

The one-object bicategory of a monoidal preadditive category is locally preadditive exactly
when the tensor product is additive in each variable.  A bicategory with preadditive
categories of 1-morphisms is locally preadditive exactly when composition with a fixed
1-morphism, on either side, is an additive functor.  The one-object bicategory of a preadditive
category with its cartesian monoidal structure is not locally preadditive, unless the category
is trivial.  The one-object bicategory of a commutative ring is locally preadditive, and so is
the two-object bicategory `ArrowBicat R`.
-/

namespace CategoryTheory.Bicategory

universe v u

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The category of 1-morphisms of the one-object bicategory of a monoidal category `C` is `C`
itself, so it is preadditive when `C` is. -/
@[instance_reducible]
def singleObjHomPreadditive (a b : MonoidalSingleObj C) : Preadditive (a ⟶ b) :=
  (inferInstance : Preadditive C)

attribute [local instance] singleObjHomPreadditive

/-- The one-object bicategory of a monoidal preadditive category is locally preadditive. -/
theorem locallyPreadditive_singleObj [MonoidalPreadditive C] :
    LocallyPreadditive (MonoidalSingleObj C) where
  whiskerLeft_add f _ _ η θ := MonoidalPreadditive.whiskerLeft_add (X := f) η θ
  add_whiskerRight η θ h := MonoidalPreadditive.add_whiskerRight (X := h) η θ

/-- If the one-object bicategory of a monoidal category with preadditive morphism groups is
locally preadditive, then the tensor product is additive in each variable. -/
theorem monoidalPreadditive_of_locallyPreadditive_singleObj
    [LocallyPreadditive (MonoidalSingleObj C)] : MonoidalPreadditive C where
  whiskerLeft_zero {X Y Z} := by
    have h := LocallyPreadditive.whiskerLeft_add (B := MonoidalSingleObj C)
      (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
      (c := MonoidalSingleObj.star C) X (0 : Y ⟶ Z) 0
    rw [add_zero] at h
    exact (add_eq_left.mp h.symm)
  zero_whiskerRight {X Y Z} := by
    have h := LocallyPreadditive.add_whiskerRight (B := MonoidalSingleObj C)
      (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
      (c := MonoidalSingleObj.star C) (0 : Y ⟶ Z) 0 X
    rw [add_zero] at h
    exact (add_eq_left.mp h.symm)
  whiskerLeft_add {X Y Z} η θ :=
    LocallyPreadditive.whiskerLeft_add (B := MonoidalSingleObj C)
      (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
      (c := MonoidalSingleObj.star C) X η θ
  add_whiskerRight {X Y Z} η θ :=
    LocallyPreadditive.add_whiskerRight (B := MonoidalSingleObj C)
      (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
      (c := MonoidalSingleObj.star C) η θ X

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

section Additive

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- A bicategory with preadditive categories of 1-morphisms is locally preadditive exactly when
the functors of composition with a fixed 1-morphism, before or after, are additive. -/
theorem locallyPreadditive_iff_additive :
    LocallyPreadditive B ↔
      (∀ {a b : B} (f : a ⟶ b) (c : B), (precomp c f).Additive) ∧
        ∀ (a : B) {b c : B} (g : b ⟶ c), (postcomp a g).Additive := by
  constructor
  · intro h
    exact ⟨fun f c => ⟨fun {g h} {η θ} => LocallyPreadditive.whiskerLeft_add f η θ⟩,
      fun a _ _ g => ⟨fun {f f'} {η θ} => LocallyPreadditive.add_whiskerRight η θ g⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun {a b c} f {g h} η θ => (h₁ f c).map_add,
      fun {a b c} {f g} η θ h => (h₂ a h).map_add⟩

end Additive

section Cartesian

open MonoidalCategory CartesianMonoidalCategory

variable (C : Type u) [Category.{v} C] [Preadditive C] [CartesianMonoidalCategory C]

attribute [local instance] singleObjHomPreadditive

/-- The one-object bicategory of a preadditive category with a cartesian monoidal structure is
not locally preadditive as soon as some object has a non-zero identity: whiskering the zero
morphism by such an object is not zero. -/
theorem not_locallyPreadditive_singleObj_of_cartesian (X : C) (hX : 𝟙 X ≠ 0) :
    ¬ LocallyPreadditive (MonoidalSingleObj C) := by
  intro h
  have := monoidalPreadditive_of_locallyPreadditive_singleObj C
  have h0 : X ◁ (0 : X ⟶ X) = 0 := MonoidalPreadditive.whiskerLeft_zero
  have h1 : fst X X = 0 := by
    rw [← whiskerLeft_fst X (0 : X ⟶ X), h0, Limits.zero_comp]
  apply hX
  rw [← lift_fst (𝟙 X) (𝟙 X), h1, Limits.comp_zero]

/-- The identity of the group of integers is not the zero homomorphism. -/
theorem id_int_ne_zero : 𝟙 (AddCommGrpCat.of ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f.hom (1 : ℤ)) h
  exact one_ne_zero h1

end Cartesian

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

universe u

/-- The one-object bicategory of a commutative ring is locally preadditive. -/
instance RingBicat.locallyPreadditive (R : Type u) [CommRing R] :
    LocallyPreadditive (RingBicat R) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The bicategory `ArrowBicat R` is locally preadditive. -/
instance ArrowBicat.locallyPreadditive (R : Type u) [CommRing R] :
    LocallyPreadditive (ArrowBicat R) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

end CategoryTheory.Bicategory
