import Canon.HigherCat.LaxArrow

/-!
# Lax natural transformations

A lax natural transformation between two symmetric monoidal functors `F`, `G` is a symmetric
monoidal functor to the lax arrows whose ends are `F` and `G`, as defined by Johnson-Freyd and
Scheimbauer. Its component at an arrow `f : x ⟶ y` is a 2-morphism from the component at `x`
followed by `G f` to `F f` followed by the component at `y`.

## Main definitions

* `HigherCat.LaxTransformation F G`: symmetric monoidal lax natural transformations.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- A symmetric monoidal lax natural transformation from `F` to `G`: a symmetric monoidal
functor to the lax arrows whose source is `F` and whose target is `G`. None of its components
has to be invertible.

See more: johnson-freyd-classification-topological-orders p.13
Convention: any n, any functors on Segal's Γ to n-uple simplicial spaces as source and target; as usual, the 2-morphism at f : x ⟶ y runs from the component at x followed by G f to F f followed by the component at y; ends are compared strictly, through the target's model of maps out of representables. -/
@[ext] structure LaxTransformation {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F G : (symmMonoidalFun A C).Obj) where
  /-- The functor to the lax arrows. -/
  toLaxArrow : (symmMonoidalFun A (laxArrow C)).Obj
  /-- Its source is `F`. -/
  source_eq : symmMonoidalFun.postcompObj (laxArrowEnd 0 C) toLaxArrow =
    symmMonoidalFun.postcompObj (toLaxArrowEndsModel C) F
  /-- Its target is `G`. -/
  target_eq : symmMonoidalFun.postcompObj (laxArrowEnd 1 C) toLaxArrow =
    symmMonoidalFun.postcompObj (toLaxArrowEndsModel C) G

end HigherCat
