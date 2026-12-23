import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Basic
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.ModuleColimits
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Functors of points and their modules as a sheaf formalism

The spaces are functors of sets on a category `J`, for example functors of points. A sheaf on `X` is
a module for every point of `X`, functorial in the test object: a functor on the category of
elements of `X`. The inverse images are coherent.

## Main definitions

* `ComplementaryLemmas.FunctorSheaves.formalism`: the sheaf formalism.
-/

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

open ModuleFamilies

variable (J : Type (u + 1)) [Category.{u} J] (k : Type u) [CommRing k]

/-- The shift is the identity: only one degree is modelled. -/
def shift (X : J ⥤ Type u) : ShiftMkCore (X.Elements ⥤ LargeModule k) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by simp
  zero_add_hom_app _ _ := by simp
  add_zero_hom_app _ _ := by simp

/-- Functorial families of `k`-modules over the points of a functor of sets. -/
def formalism : ShriekSheafFormalism.{u + 1} (J ⥤ Type u) where
  D X := X.Elements ⥤ LargeModule k
  hasShift X := hasShiftMk _ _ (shift J k X)
  pull f := pull (LargeModule k) f
  pushShriek f := push (LargeModule k) f
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _
  pushShriekId X := pushId (LargeModule k) X

instance : ShriekSheafFormalism.IsCoherent (formalism J k) where
  coherentPullback :=
    { pullComp_assoc := fun _ _ _ _ => rfl
      pullComp_id_left := fun _ _ => rfl
      pullComp_id_right := fun _ _ => rfl }

end ComplementaryLemmas.FunctorSheaves
