import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks

/-!
# The objects of a small category as stacks

Each of the objects of a small category is the spectrum of an algebra.

## Main definitions

* `ComplementaryLemmas.Spectral.CategoryStacks.toObjectsMap`: the passage to the universe of the category.
-/

universe w

open CategoryTheory Opposite Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.Spectral.CategoryStacks

/-- An object of a small category, in the universe of the stacks. -/
structure Stack (D : Type w) : Type (w + 1) where
  /-- The object. -/
  object : D

variable (D : Type w) [Category.{w} D]

instance : Category.{w} (Stack D) where
  Hom X Y := X.object ⟶ Y.object
  id X := 𝟙 X.object
  comp f g := f ≫ g

/-- The spectrum of an algebra. The algebras are the opposite category. -/
abbrev spectrum : (Stack D)ᵒᵖᵒᵖ ⥤ Stack D := unopUnop (Stack D)

instance : (spectrum D).Full := inferInstanceAs (opOpEquivalence (Stack D)).functor.Full

instance : (spectrum D).Faithful := inferInstanceAs (opOpEquivalence (Stack D)).functor.Faithful

/-- A stack, as an object of the category. -/
def toObject : Stack D ⥤ D where
  obj X := X.object
  map f := f

/-- An object of the category, as a stack. -/
def ofObject : D ⥤ Stack D where
  obj X := ⟨X⟩
  map f := f

instance : (toObject D).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (toObject D) (ofObject D) (Iso.refl _)
    (Iso.refl _)).isEquivalence_functor

/-- The objects of the category, in the two universes. -/
def toObjectsMap : nerve (Stack D) ⟶ uliftFunctor.{w + 1}.obj (nerve D) where
  app _ := ↾fun σ => ULift.up (((toObject D).mapComposableArrows _).obj σ)

instance : IsIso (toObjectsMap D) :=
  ⟨{ app := fun _ => ↾fun σ => ((ofObject D).mapComposableArrows _).obj σ.down }, rfl, rfl⟩

end ComplementaryLemmas.Spectral.CategoryStacks
