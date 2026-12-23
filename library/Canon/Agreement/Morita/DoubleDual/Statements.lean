/-
The canonical functor from a fusion category to its double dual is a tensor equivalence.
-/
import Canon.Agreement.Morita.DoubleDual.Monoidal
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.Functor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The double dual theorem

* `RefAgreement.doubleDual`: for a fusion category `C` and an indecomposable semisimple module
  category `M`, the canonical functor `C ⥤ (C*_M)*_M` is a tensor equivalence.
-/

universe w v₁ u₁ v₂ u₂

namespace RefAgreement

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- **The double dual theorem.** Let `C` be a fusion category over an algebraically closed field
`k` of characteristic zero and `M` a finite semisimple `k`-linear abelian category with a bilinear
action of `C`, nonzero and indecomposable as a module category. The canonical functor
`X ↦ X ⊙ₗ -` from `C` to the dual of `C*_M` with respect to `M`, with the monoidal structure made
of the inverse constraints of the action that it carries, is a
`k`-linear tensor functor and an equivalence of categories. The objects of both dual categories
are all the linear module endofunctors, every linear endofunctor of `M` being right exact: this
is the first clause.

Catalogue: qt-thm-w-ref-add-doubledual -/
theorem doubleDual (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
    [IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]
    (hM : IsIndecomposableModuleCategory C M) :
    (∀ F : M ⥤ M, F.Additive → F.Linear k → PreservesFiniteColimits F) ∧
      IsTensorFunctor k (canonicalFunctor k C M).1 ∧ (canonicalFunctor k C M).1.IsEquivalence :=
  sorry

end RefAgreement
