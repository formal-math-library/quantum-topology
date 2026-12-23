/-
A braiding is determined by its value on an object which generates the category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Braidings of a category with one generator

If every object of a monoidal category is obtained from one object `X` by tensor products and
isomorphisms, a braiding of the category is determined by the braiding of `X` with itself.

## Main results

* `CategoryTheory.BraidedCategory.eq_iff`: braidings are compared by their isomorphisms.
* `CategoryTheory.BraidedCategory.eq_iff_of_generator`: one generator.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B B' : BraidedCategory C)

/-- Braidings are equal when their isomorphisms are. -/
theorem eq_iff : B = B' ↔ ∀ X Y, (B.braiding X Y).hom = (B'.braiding X Y).hom := by
  refine ⟨fun h => h ▸ fun _ _ => rfl, fun h => ?_⟩
  obtain ⟨b, _, _, _, _⟩ := B
  obtain ⟨b', _, _, _, _⟩ := B'
  obtain rfl : b = b' := funext₂ fun X Y => Iso.ext (h X Y)
  rfl

/-- **A braiding is determined by its value on a generator.**  If an object `X` lies in no proper
monoidal full subcategory closed under isomorphisms, then two braidings are equal as soon as they
agree on `X` and `X`. -/
theorem eq_iff_of_generator {X : C} (hX : ∀ P : ObjectProperty C, P.IsMonoidal →
      P.IsClosedUnderIsomorphisms → P X → ∀ Y, P Y) :
    B = B' ↔ (B.braiding X X).hom = (B'.braiding X X).hom := by
  refine ⟨fun h => h ▸ rfl, fun h => (eq_iff B B').2 fun Y Z => ?_⟩
  have hleft : ∀ Z Y, (B.braiding X Z).hom = (B'.braiding X Z).hom →
      (B.braiding Y Z).hom = (B'.braiding Y Z).hom := fun Z Y h => by
    refine hX (fun Y => (B.braiding Y Z).hom = (B'.braiding Y Z).hom)
      { prop_unit := ?_, prop_tensor := fun Y Y' hY hY' => ?_ } ⟨fun {Y Y'} e hY => ?_⟩ h Y
    · exact (@braiding_tensorUnit_left _ _ _ B Z).trans (@braiding_tensorUnit_left _ _ _ B' Z).symm
    · exact (@braiding_tensor_left_hom _ _ _ B Y Y' Z).trans
        ((by rw [show _ = _ from hY, show _ = _ from hY'] : _ = _).trans
          (@braiding_tensor_left_hom _ _ _ B' Y Y' Z).symm)
    · rw [← cancel_epi (e.hom ▷ Z), B.braiding_naturality_left, B'.braiding_naturality_left,
        show _ = _ from hY]
  refine hleft Z Y (hX (fun Z => (B.braiding X Z).hom = (B'.braiding X Z).hom)
    { prop_unit := ?_, prop_tensor := fun Z Z' hZ hZ' => ?_ } ⟨fun {Z Z'} e hZ => ?_⟩ h Z)
  · exact (@braiding_tensorUnit_right _ _ _ B X).trans (@braiding_tensorUnit_right _ _ _ B' X).symm
  · exact (@braiding_tensor_right_hom _ _ _ B X Z Z').trans
      ((by rw [show _ = _ from hZ, show _ = _ from hZ'] : _ = _).trans
        (@braiding_tensor_right_hom _ _ _ B' X Z Z').symm)
  · rw [← cancel_epi (X ◁ e.hom), B.braiding_naturality_right, B'.braiding_naturality_right,
      show _ = _ from hZ]

end CategoryTheory.BraidedCategory
