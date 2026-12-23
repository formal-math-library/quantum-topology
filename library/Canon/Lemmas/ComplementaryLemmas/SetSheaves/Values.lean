import Canon.Lemmas.ComplementaryLemmas.SetSheaves.Formalism
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.ModuleColimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Sheaves on the values of a functor at one object

The spaces are functors of sets on a category `J`, and a sheaf on `X` is a family of modules over
the set `X(j)`, for a fixed object `j`. All maps have a direct image with compact supports, the
direct sum over the fibres.

## Main definitions

* `ComplementaryLemmas.SetSheaves.valueFormalism k j`: the sheaf formalism.
-/

universe u v₁ u₁

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.SetSheaves

open ModuleFamilies

variable (k : Type u) [CommRing k]

/-- Families of modules over sets, with one degree. All maps have a direct image with compact
supports. -/
def moduleFormalism : ShriekSheafFormalism.{u + 1} (Type u) :=
  letI : HasShift (LargeModule k) ℤ := hasShiftMk _ _
    { F _ := 𝟭 _
      zero := Iso.refl _
      add _ _ := (Functor.leftUnitor _).symm
      assoc_hom_app _ _ _ _ := by simp
      zero_add_hom_app _ _ := by simp
      add_zero_hom_app _ _ := by simp }
  formalism (LargeModule k)

variable {J : Type u₁} [Category.{v₁} J] (j : J)

/-- Families of modules over the value of a functor of sets at the object `j`. -/
def valueFormalism : ShriekSheafFormalism.{u + 1} (J ⥤ Type u) where
  D X := (moduleFormalism k).D (X.obj j)
  pull f := (moduleFormalism k).pull (f.app j)
  pushShriek f := (moduleFormalism k).pushShriek (f.app j)
  pullId X := (moduleFormalism k).pullId (X.obj j)
  pullComp f g := (moduleFormalism k).pullComp (f.app j) (g.app j)
  pushShriekId X := (moduleFormalism k).pushShriekId (X.obj j)
  compactifiable := ⊤
  compactifiable_comp _ _ := trivial
  compactifiable_baseChange _ _ := trivial
  compactifiable_section _ _ := trivial
  pushShriekComp {_ _ _ f g} _ _ :=
    (moduleFormalism k).pushShriekComp (f := f.app j) (g := g.app j) trivial trivial
  pushShriekShift {_ _ f} _ := (moduleFormalism k).pushShriekShift (f := f.app j) trivial
  baseChange sq _ := (moduleFormalism k).baseChange (sq.map ((evaluation _ _).obj j)) trivial
  projectionRight {_ _ f} _ := (moduleFormalism k).projectionRight (f := f.app j) trivial
  projectionLeft {_ _ f} _ := (moduleFormalism k).projectionLeft (f := f.app j) trivial

instance : ShriekSheafFormalism.IsCoherent (valueFormalism k j) where
  coherentPullback :=
    { pullComp_assoc := fun _ _ _ _ => rfl
      pullComp_id_left := fun _ _ => rfl
      pullComp_id_right := fun _ _ => rfl }

end ComplementaryLemmas.SetSheaves
