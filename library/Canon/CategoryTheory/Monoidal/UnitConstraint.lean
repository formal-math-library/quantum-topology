import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The unit constraints of a monoidal category

In a monoidal category with unit object `1` the two functors `X ↦ 1 ⊗ X` and `X ↦ X ⊗ 1` are
naturally isomorphic to the identity functor.  The two natural isomorphisms are the left and the
right unit constraint, also called the unit isomorphisms or unitors.

When a monoidal category is given by its tensor product, its associativity constraint `a`, its
unit `1` and an isomorphism `ι : 1 ⊗ 1 ≅ 1` only, the unit constraints are not part of the data:
the component `l_X : 1 ⊗ X ⟶ X` is the one morphism with `id_1 ⊗ l_X = (ι ⊗ id_X) ∘ a⁻¹_{1,1,X}`,
and `r_X : X ⊗ 1 ⟶ X` is the one morphism with `r_X ⊗ id_1 = (id_X ⊗ ι) ∘ a_{X,1,1}`.  In
Mathlib the unit constraints belong to the data of a monoidal category, and `ι` is their common
component at `1`; the tests prove that the two equations hold and single the components out.

## Main definitions

* `CategoryTheory.MonoidalCategory.leftUnitConstraint C`: the left unit constraint of `C`.
* `CategoryTheory.MonoidalCategory.rightUnitConstraint C`: the right unit constraint of `C`.
-/

namespace CategoryTheory.MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The left unit constraint `l` of the monoidal category `C`: the natural isomorphism from the
functor `X ↦ 1 ⊗ X` to the identity functor of `C`, with components `l_X : 1 ⊗ X ≅ X`.  This is
Mathlib's `MonoidalCategory.leftUnitorNatIso`, whose components are the left unitors `λ_ X`.

See more: egno-tensor-categories p.39
See more: egno-tensor-categories p.40 -/
abbrev leftUnitConstraint : tensorUnitLeft C ≅ 𝟭 C :=
  leftUnitorNatIso C

/-- The right unit constraint `r` of the monoidal category `C`: the natural isomorphism from the
functor `X ↦ X ⊗ 1` to the identity functor of `C`, with components `r_X : X ⊗ 1 ≅ X`.  This is
Mathlib's `MonoidalCategory.rightUnitorNatIso`, whose components are the right unitors `ρ_ X`.

See more: egno-tensor-categories p.39
See more: egno-tensor-categories p.40 -/
abbrev rightUnitConstraint : tensorUnitRight C ≅ 𝟭 C :=
  rightUnitorNatIso C

end CategoryTheory.MonoidalCategory
