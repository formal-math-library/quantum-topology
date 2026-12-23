import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.ReversedMonoidal
import Canon.InfinityFoundations.SmallColimits

/-!
# Relative tensor products of infinity-categories with small colimits

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category with small colimits, which its tensor product
preserves in each variable, acting from the right on `M` and from the left on `N` in the same way.
The tensor product of `M` and `N` over `A` is the infinity-category `T` with small colimits that is
universal for balanced functors: functors out of the two-sided bar construction `M ×_A N` that
invert its coCartesian edges and preserve small colimits in each variable.

## Main definitions

* `FurtherTheory.IsCocontinuouslyTensored p l`: `p` acts through `l` from the left on an
  infinity-category, both have small colimits, and the products preserve them in each variable.
* `FurtherTheory.IsRelativeTensor p r l P`: the balanced functor `P` exhibits its target as the
  relative tensor product.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory Limits InfinityCat

namespace FurtherTheory

variable {A M N : SSet.{w + 1}} (p : A ⟶ NDelta.{w + 1} 1) (r : M ⟶ A) (l : N ⟶ A)

/-- The map `l : N ⟶ A` exhibits its fibre over `[0]` as an infinity-category *cocontinuously
tensored* over the monoidal infinity-category `p`, from the left: it is left tensored over `p`,
both infinity-categories have small colimits, and the tensor product of `p` and the action preserve
them separately in each variable.

See more: lurie-ha p.733
Convention: all small colimits, small meaning `w`-small, for the colimits of given shapes in the source; tensor products and actions are determined up to natural equivalence, and every one is asked to preserve colimits. -/
structure IsCocontinuouslyTensored : Prop where
  /-- The infinity-category is left tensored over `p`. -/
  tensored : IsLeftTensored p l
  /-- The monoidal infinity-category has small colimits. -/
  hasSmallColimits_acting : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1})
  /-- The infinity-category on which it acts has small colimits. -/
  hasSmallColimits : HasSmallColimits.{w} (tensoredUnderlying p l : SSet.{w + 1})
  /-- The tensor product preserves small colimits in each variable. -/
  product : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T
  /-- The action preserves small colimits in each variable. -/
  action : ∀ T, IsActionFunctor p l T → PreservesColimitsInEachVariable.{w} T

/-- A functor `P` from the two-sided bar construction `M ×_A N` to `T` *exhibits `T` as the tensor
product of `M` and `N` over `A`*, among infinity-categories with small colimits.  Here `M` is
cocontinuously tensored over `A` from the right and `N` from the left, `T` has small colimits, `P`
is balanced and preserves small colimits in each variable, and precomposition with `P` is an
equivalence, for every infinity-category `E` with small colimits, from the functors `T ⟶ E` that
preserve small colimits to the balanced functors from `M` and `N` to `E` that do so in each
variable.

See more: lurie-ha p.734 ; lurie-ha p.733
See more: ben-zvi-francis-nadler-integral-transforms p.31
Convention: all small colimits, for the colimits of given shapes in the source; a right action is a left action of the reverse of the monoidal infinity-category; the tensor product, determined up to equivalence, is a condition on `P`; all infinity-categories lie in the universe of `M` and `N`. -/
structure IsRelativeTensor {T : SSet.{w + 1}} (P : pullback r l ⟶ T) : Prop where
  /-- `M` is tensored over `A` from the right. -/
  right : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r
  /-- `N` is tensored over `A` from the left. -/
  left : IsCocontinuouslyTensored.{w} p l
  /-- The target is an infinity-category. -/
  quasicategory : T.Quasicategory
  /-- The target has small colimits. -/
  hasSmallColimits : HasSmallColimits.{w} T
  /-- The functor is balanced and preserves small colimits in each variable. -/
  isBalancedCocontinuous : IsBalancedCocontinuous.{w} p r l P
  /-- The functor is universal among those. -/
  universal : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), HasSmallColimits.{w} E →
    ∃ R : (cocontinuousFunctors.{w} T E : SSet.{w + 1}) ⟶ balancedFunctors.{w} p r l E,
      R ≫ (balancedFunctors.{w} p r l E).ι =
          (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E ∧
        InfinityCat.IsEquivalence R

end FurtherTheory
