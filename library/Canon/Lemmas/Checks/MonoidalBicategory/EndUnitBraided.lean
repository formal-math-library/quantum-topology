/-
Every braided category with duals is the category of endomorphisms of the unit object of a monoidal
2-category.
-/
import Canon.Lemmas.DouglasReutter.Strictification.Delooping

/-!
# The endomorphisms of the unit object of a delooping

The first example of the braided category of endomorphisms of the unit object of a monoidal
2-category is the delooping of a braided category `C`, which has one object and `C` as its category
of 1-morphisms: the endomorphisms of the unit object are `C`, with the braiding of `C` and not with
the reversed one.  Here `C` is any braided monoidal category with right duals, for instance a
braided fusion category.

* `Checks.MonoidalBicategory.exists_braided_isEquivalence`.
-/

universe v u

namespace Checks.MonoidalBicategory

open CategoryTheory

/-- For every braided monoidal category `C` with right duals there is a monoidal 2-category with one
object whose braided category of endomorphisms of the unit object is equivalent to `C`, by a braided
functor. -/
theorem exists_braided_isEquivalence (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] :
    ∃ (B : Type u) (_ : Bicategory.{v, u} B) (_ : Bicategory.Strict B) (_ : Unique B)
      (M : Bicategory.GrayMonoid B)
      (F : C ⥤ (EndMonoidal M.tensorUnit)ᴹᵒᵖ),
      F.IsEquivalence ∧ Nonempty (@Functor.Braided C _ _ _ _ _ _ M.endUnitBraided F) :=
  ⟨DouglasReutter.Deloop C, inferInstance, inferInstance,
    { default := ⟨⟩, uniq := fun _ => rfl }, (DouglasReutter.Deloop.semistrict C).toGrayMonoid,
    DouglasReutter.Deloop.functor C, inferInstance, ⟨DouglasReutter.Deloop.functorBraided⟩⟩

end Checks.MonoidalBicategory
