/-
Statement: acting by an object of a rigid monoidal category is right exact.
-/
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Acting by an object of a rigid category

In a left module category over a rigid monoidal category, the functor given by acting with a
fixed object is left adjoint to acting with its left dual, so it is right exact.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

namespace Export

universe w w' v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- For a left action of a rigid monoidal category `C` on `M` and an object `X` of `C`, the
functor `m ↦ X ⊙ m` preserves finite colimits; it is left adjoint to acting with the left dual of
`X`, and hence preserves all colimits that exist.

Catalogue: qt-thm-w-export-preservesfinitecolimits-actionleft -/
theorem preservesFiniteColimits_actionLeft (X : C) :
    PreservesFiniteColimits (actionLeft M X) ∧
      Nonempty (actionLeft M X ⊣ actionLeft M (ᘁX)) ∧
      PreservesColimitsOfSize.{w, w'} (actionLeft M X) :=
  sorry

end Export
