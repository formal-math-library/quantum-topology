/-
Factorisation of symmetric monoidal functors through the maximal Picard subgroupoid.
-/
import Canon.HigherCat.LaxArrow
import Canon.HigherCat.PicardSubgroupoid

/-!
# Factorisation through the maximal Picard subgroupoid

A symmetric monoidal functor takes its values in the invertible part of its target, up to
equivalence, when it is equivalent to the composite of a symmetric monoidal functor to the
maximal Picard subgroupoid with the inclusion.  For field theories this is one of the two ways to
say that the theory is invertible; the other is `HigherCat.symmMonoidalFun.IsInvertibleTheory`.

## Main definitions

* `HigherCat.symmMonoidalFun.FactorsThroughPicard Z`: `Z` factors up to equivalence through the
  inclusion of the maximal Picard subgroupoid of its target.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- The symmetric monoidal functor `Z` from `A` to `B` factors, up to equivalence, through the
maximal Picard subgroupoid of `B`: some symmetric monoidal functor from `A` to the maximal
Picard subgroupoid, followed by the inclusion, is equivalent to `Z` as an object of the symmetric
monoidal functors from `A` to `B`.

See more: schommer-pries-invertible-tft p.7
See more: freed-cobordism-hypothesis p.29
Convention: equivalence is that of objects of the n-uple space of symmetric monoidal functors; A and B are any functors from Γ, the source's case being a bordism category and a symmetric monoidal (∞,n)-category, whose maximal Picard subcategory is `picardSubgroupoid`. -/
def symmMonoidalFun.FactorsThroughPicard {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun A B).Obj) : Prop :=
  ∃ W : (symmMonoidalFun A (picardSubgroupoid B)).Obj,
    IsEquivalentObj (symmMonoidalFun A B)
      (symmMonoidalFun.postcompObj (picardSubgroupoid.inclusion B) W) Z

end HigherCat
