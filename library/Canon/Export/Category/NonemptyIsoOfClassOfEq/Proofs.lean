/-
Proof that objects of a semisimple category with equal classes are isomorphic.
-/
import Canon.Bridge.Proofs.Export.Category.GrothendieckClass
import Canon.Export.Category.NonemptyIsoOfClassOfEq.Statements

/-!
# Grothendieck classes in semisimple categories, proved

Classes determine the multiplicities, which determine an object of a semisimple category.
-/

open CategoryTheory

namespace Export

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Classes are equal exactly for isomorphic objects, and exactly when the multiplicities of all
simple objects agree.

Route: the standard argument (Etingof–Gelaki–Nikshych–Ostrik, §1.5):
`Export.iso_nonempty_of_grothendieckClass_eq`, resting on Jordan–Hölder and the counting of simple
summands of `Canon.GrothendieckRing.nonempty_iso_of_classOf_eq`;
`Export.grothendieckClass_eq_of_iso` for the converse; and
`Export.grothendieckClass_eq_iff_compositionMultiplicity`. -/
theorem nonempty_iso_of_grothendieckClass_eq_proved [TensorCat.IsSemisimple C] (X Y : C) :
    (@Eq (GrothendieckGroup C) (CategoryTheory.Abelian.grothendieckClass X)
          (CategoryTheory.Abelian.grothendieckClass Y) ↔
        Nonempty (X ≅ Y)) ∧
      (@Eq (GrothendieckGroup C) (CategoryTheory.Abelian.grothendieckClass X)
          (CategoryTheory.Abelian.grothendieckClass Y) ↔
        ∀ S : C, Simple S → CategoryTheory.Abelian.compositionMultiplicity X S =
          CategoryTheory.Abelian.compositionMultiplicity Y S) :=
  ⟨⟨iso_nonempty_of_grothendieckClass_eq, fun ⟨e⟩ => grothendieckClass_eq_of_iso e⟩,
    grothendieckClass_eq_iff_compositionMultiplicity⟩

end Export
