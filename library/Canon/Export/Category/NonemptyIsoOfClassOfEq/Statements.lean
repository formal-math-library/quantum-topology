/-
Statement: objects of a semisimple category with equal classes are isomorphic.
-/
import Canon.CategoryTheory.Abelian.CompositionMultiplicity
import Canon.CategoryTheory.Abelian.GrothendieckClass
import Canon.Export.Category.GrothendieckGroup
import Canon.TensorCat.Basic

/-!
# Grothendieck classes in semisimple categories

In a semisimple abelian category, linear over a field or not, an object is determined up to
isomorphism by its class in the Grothendieck group, equivalently by the multiplicities of the
simple objects.
-/

open CategoryTheory

namespace Export

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In a semisimple abelian category, every object being a finite direct sum of simple objects,
two objects have the same class in the Grothendieck group exactly when they are isomorphic, and
exactly when every simple object has the same multiplicity in both.  A linear structure over a
field and finite-dimensional morphism spaces are not needed and not assumed.

Catalogue: qt-thm-w-export-nonempty-iso-of-classof-eq -/
theorem nonempty_iso_of_grothendieckClass_eq [TensorCat.IsSemisimple C] (X Y : C) :
    (@Eq (GrothendieckGroup C) (CategoryTheory.Abelian.grothendieckClass X)
          (CategoryTheory.Abelian.grothendieckClass Y) ↔
        Nonempty (X ≅ Y)) ∧
      (@Eq (GrothendieckGroup C) (CategoryTheory.Abelian.grothendieckClass X)
          (CategoryTheory.Abelian.grothendieckClass Y) ↔
        ∀ S : C, Simple S → CategoryTheory.Abelian.compositionMultiplicity X S =
          CategoryTheory.Abelian.compositionMultiplicity Y S) :=
  sorry

end Export
