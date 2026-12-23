import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Mathlib.CategoryTheory.Localization.LocallySmall

/-!
# A derived category with small morphisms

A Grothendieck abelian category has a derived category whose morphisms are as small as its own.

## Main results

* `DerivedCategory.nonempty_hasDerivedCategory`.
-/

universe w v u

open CategoryTheory

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- A Grothendieck abelian category has a derived category with small morphism types. -/
theorem nonempty_hasDerivedCategory : Nonempty (HasDerivedCategory.{w} C) := by
  let := HasDerivedCategory.standard C
  exact ⟨MorphismProperty.hasLocalizationOfLocallySmall.{w} _ (DerivedCategory.Q (C := C))⟩

end DerivedCategory
