import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Picard categories

A Picard category is a symmetric monoidal category in which every morphism and every object is
invertible.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- A Picard category: a symmetric monoidal category `A` that is a groupoid, every morphism being
invertible, and in which every object is invertible: for each object `a` there is an object `a'`
with `a ⊗ a'` isomorphic to the unit object. That the symmetry of `a ⊗ a` be the identity (strict
commutativity) is not asked.

See more: beilinson-drinfeld-hitchin p.77
See more: beilinson-drinfeld-hitchin p.78 -/
class IsPicardCategory (A : Type u) [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A] :
    Prop extends IsGroupoid A where
  /-- Every object has an inverse for the tensor product. -/
  exists_tensor_iso_unit : ∀ a : A, ∃ a' : A, Nonempty (a ⊗ a' ≅ 𝟙_ A)

end CategoryTheory
