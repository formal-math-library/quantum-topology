import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The zero algebra

A zero object of a monoidal category is a monoid object in exactly one way, every morphism
into it is a morphism of monoid objects, and in a braided category it is commutative.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Z : C}

/-- The monoid structure of a zero object: the unit and the multiplication are the only
morphisms into it. -/
@[instance_reducible]
noncomputable def Limits.IsZero.monObj (hZ : IsZero Z) : MonObj Z where
  one := hZ.from_ _
  mul := hZ.from_ _
  one_mul := hZ.eq_of_tgt _ _
  mul_one := hZ.eq_of_tgt _ _
  mul_assoc := hZ.eq_of_tgt _ _

/-- Every morphism from a monoid object into a zero object, with any monoid structure on the
latter, is a morphism of monoid objects. -/
theorem Limits.IsZero.isMonHom (hZ : IsZero Z) [MonObj Z] {A : C} [MonObj A] (f : A ⟶ Z) :
    IsMonHom f :=
  ⟨hZ.eq_of_tgt _ _, hZ.eq_of_tgt _ _⟩

/-- A zero object of a braided category is a commutative monoid object, whatever its monoid
structure. -/
theorem Limits.IsZero.isCommMonObj [BraidedCategory C] (hZ : IsZero Z) [MonObj Z] :
    IsCommMonObj Z :=
  ⟨hZ.eq_of_tgt _ _⟩

end CategoryTheory
