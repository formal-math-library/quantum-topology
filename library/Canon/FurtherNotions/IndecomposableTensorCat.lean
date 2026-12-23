/-
Indecomposable finite tensor categories, with a unit object that need not be simple.
-/
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Indecomposable finite tensor categories

The finite tensor categories of this library have a unit object that need not be simple: they are
the multi-tensor categories of Kong and Zheng. Some of them are direct sums of smaller ones.

* `FurtherNotions.IsIndecomposableTensorCat C`: the finite tensor category `C` has an object that is not
  zero, and one of the two summands vanishes whenever `C` splits.
-/

namespace FurtherNotions

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

/-- A finite tensor category `C`, whose unit object need not be simple, is *indecomposable* if it
has an object that is not zero and splits only in the trivial way: whenever two `k`-linear monoidal
functors `F₁ : C ⥤ C₁` and `F₂ : C ⥤ C₂` to finite tensor categories together form an equivalence
from `C` to their direct sum `C₁ × C₂`, all objects of `C₁` or all objects of `C₂` are zero. Such a
`C` is no direct sum of two nonzero monoidal categories of any kind
(`FurtherNotions.isIndecomposableTensorCat_iff_isIndecomposable`). The category `C` is indecomposable
exactly if it is not zero and `0` and `𝟙` are the only idempotent endomorphisms of its unit object
that act in the same way from both sides (`FurtherNotions.isIndecomposableTensorCat_iff`).

See more: kong-zheng-center-functor-fully p.13 -/
def IsIndecomposableTensorCat {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k) : Prop :=
  (∃ X : C.carrier, ¬ IsZero X) ∧
    ∀ (C₁ C₂ : FinTensorCat.{w, v, u} k) (F₁ : C.carrier ⥤ C₁.carrier)
      (F₂ : C.carrier ⥤ C₂.carrier) [F₁.Monoidal] [F₂.Monoidal] [F₁.Additive] [F₂.Additive]
      [F₁.Linear k] [F₂.Linear k], (F₁.prod' F₂).IsEquivalence →
        (∀ X : C₁.carrier, IsZero X) ∨ ∀ X : C₂.carrier, IsZero X

end FurtherNotions
