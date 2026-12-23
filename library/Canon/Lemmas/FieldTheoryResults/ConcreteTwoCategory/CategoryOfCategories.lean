/-
The concrete 2-category of categories and Mathlib's category of categories.
-/
import Mathlib.CategoryTheory.Category.Cat
import Canon.FieldTheoryResults.ConcreteTwoCategory

/-!
# The concrete 2-category of categories is Mathlib's `Cat`

The objects of `ConcreteTwoCategory.cat` are categories without further structure.  So it has the
objects, morphisms and 2-morphisms of the strict 2-category `Cat` of Mathlib.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory.toCat`: the functor to `Cat`.

## Main results

* `FieldTheoryResults.ConcreteTwoCategory.bijective_toCat`: it is an isomorphism, also on 2-morphisms.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.ConcreteTwoCategory

open CategoryTheory

/-- The functor from the concrete 2-category of categories to Mathlib's category `Cat`. -/
def toCat : cat.{u, v}.Obj ⥤ Cat.{v, u} where
  obj X := Cat.of X.carrier
  map f := f.toFunctor.toCatHom

/-- **The concrete 2-category of categories is Mathlib's `Cat`**: the functor between them is
bijective on objects and on morphisms, and every natural transformation is a 2-morphism. -/
theorem bijective_toCat :
    Function.Bijective toCat.{u, v}.obj ∧
      ∀ X Y : cat.{u, v}.Obj, Function.Bijective (toCat.map : (X ⟶ Y) → _) ∧
        ∀ (f g : X ⟶ Y) (α : f.toFunctor ⟶ g.toFunctor), cat.{u, v}.IsTwoCell f.str g.str α := by
  refine ⟨⟨?_, fun C => ⟨⟨C, ⟨⟩⟩, rfl⟩⟩, fun X Y => ⟨⟨?_, fun F => ⟨⟨F.toFunctor, ⟨⟩⟩, rfl⟩⟩,
    fun _ _ _ => trivial⟩⟩
  · rintro ⟨X, ⟨⟩⟩ ⟨Y, ⟨⟩⟩ h
    cases h
    rfl
  · rintro ⟨f, ⟨⟩⟩ ⟨g, ⟨⟩⟩ h
    obtain rfl : f = g := congrArg Cat.Hom.toFunctor h
    rfl

end FieldTheoryResults.ConcreteTwoCategory

end
