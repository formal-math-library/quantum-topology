/-
Invertibility of braided fusion categories in the Morita 4-category of braided tensor categories.
-/
import Canon.BraidedDualizability.Invertible
import Canon.PrTensor.IndCompletion
import Canon.TensorCat.Centralizer
import Mathlib.Algebra.CharZero.Defs
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Invertible braided fusion categories

* `BraidedDualizability.isInvertibleObject_iff_hasTrivialMugerCenter`: over an algebraically
  closed field of characteristic zero a braided fusion category has an ind-completion in `BrTens`,
  which is invertible exactly when the category is non-degenerate.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

universe u

/-- Let `k` be an algebraically closed field of characteristic zero and `A` a braided fusion
category over `k`. The ind-completion of `A` exists as an object of `BrTens`: there are a braided
tensor category `X` in the presentable setting and a braided `k`-linear functor from `A` to `X`
that exhibits `X` as the ind-completion of `A`. For every such `X`, the object `X` of `BrTens`
is invertible if and only if `A` is non-degenerate: every object of `A` whose double braiding
with every object is the identity is a finite direct sum of copies of the unit object.

Catalogue: qt-thm-w-step-invertible-braided-fusion-categories -/
theorem isInvertibleObject_iff_hasTrivialMugerCenter (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [TensorCat.IsFusion k A] :
    (∃ (X : BrTensCat k) (I : A ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive) (_ : I.Linear k),
        IsIndCompletion I) ∧
      ∀ (X : BrTensCat k) (I : A ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k],
        IsIndCompletion I →
          (IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩ ↔
            TensorCat.HasTrivialMugerCenter A) :=
  sorry

end BraidedDualizability
