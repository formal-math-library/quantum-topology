/-
Monoidal structures on constant functors.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Functor.Const

/-!
# Constant functors between monoidal categories

The constant functor `C ⥤ D` at a monoid object `A` of `D` is lax monoidal, with the unit and
the multiplication of `A` as comparison maps; it is lax braided when `A` is commutative.  For the
unit object `A = 𝟙_ D` the comparison maps are isomorphisms, so the constant functor at the unit
object is a braided monoidal functor.

These structures are definitions, not instances: a constant functor has one lax monoidal
structure for each monoid structure on its value.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The constant functor at a monoid object `A` is lax monoidal: the unit comparison is the
unit of `A` and every tensor comparison is the multiplication of `A`. -/
@[reducible]
def constLaxMonoidal (A : D) [MonObj A] : ((Functor.const C).obj A).LaxMonoidal where
  ε := (MonObj.one : 𝟙_ D ⟶ A)
  μ _ _ := (MonObj.mul : A ⊗ A ⟶ A)
  μ_natural_left _ _ := by simp
  μ_natural_right _ _ := by simp
  associativity _ _ _ := by simp
  left_unitality _ := by simp
  right_unitality _ := by simp

/-- The constant functor at a commutative monoid object is lax braided. -/
@[reducible]
def constLaxBraided [BraidedCategory C] [BraidedCategory D] (A : D) [MonObj A]
    [IsCommMonObj A] : ((Functor.const C).obj A).LaxBraided where
  toLaxMonoidal := constLaxMonoidal C A
  braided _ _ := by
    change (MonObj.mul : A ⊗ A ⟶ A) ≫ 𝟙 A = (β_ A A).hom ≫ MonObj.mul
    simp

/-- The constant functor at the unit object is monoidal: the unit comparison is the identity
and every tensor comparison is the unitor `𝟙_ D ⊗ 𝟙_ D ≅ 𝟙_ D`. -/
@[reducible]
def constUnitMonoidalB : ((Functor.const C).obj (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ D)
      μIso_hom_natural_left := (constLaxMonoidal C (𝟙_ D)).μ_natural_left
      μIso_hom_natural_right := (constLaxMonoidal C (𝟙_ D)).μ_natural_right
      associativity := (constLaxMonoidal C (𝟙_ D)).associativity
      left_unitality := (constLaxMonoidal C (𝟙_ D)).left_unitality
      right_unitality := (constLaxMonoidal C (𝟙_ D)).right_unitality }

/-- The constant functor at the unit object is braided monoidal. -/
@[reducible]
def constUnitBraided [BraidedCategory C] [BraidedCategory D] :
    ((Functor.const C).obj (𝟙_ D)).Braided where
  toMonoidal := constUnitMonoidalB C
  braided := (constLaxBraided C (𝟙_ D)).braided

end CategoryTheory.Functor
