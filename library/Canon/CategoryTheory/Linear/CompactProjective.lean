/-
Compact projective objects of a linear category over a commutative ring.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Compact projective objects of a linear category

Let `k` be a commutative ring. An object `x` of a `k`-linear category `X` is compact projective
when the functor `X(x, -)` from `X` to the category of `k`-modules preserves all small colimits.
The compact projective objects are also called small projective or tiny objects.

## Main definitions

* `CategoryTheory.Linear.IsCompactProjective k x`: the object `x` is compact projective. It is
  a property of the objects of `X`, and `(IsCompactProjective k).FullSubcategory` is the full
  subcategory `Comp(X)` of compact projective objects of `X`.
-/

universe w v u

namespace CategoryTheory

open Opposite Limits

namespace Linear

variable (k : Type w) [CommRing k] {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]

/-- The object `x` of the `k`-linear category `X` is *compact projective*: the functor
`X(x, -)` from `X` to the category of `k`-modules, which sends `y` to the module of morphisms
from `x` to `y`, preserves all small colimits. The full subcategory `Comp(X)` of compact
projective objects of `X` is `(IsCompactProjective k).FullSubcategory`.

See more: brochier-jordan-snyder-dualizability p.20
Convention: `k` is any commutative ring, the source taking a field of characteristic zero, and `X` is any `k`-linear category, not required to be tensored over the `k`-modules; small colimits are those of diagrams indexed by categories of the size of the morphisms of `X`. -/
def IsCompactProjective : ObjectProperty X := fun x =>
  PreservesColimitsOfSize.{v, v} ((linearCoyoneda k X).obj (op x))

end Linear

end CategoryTheory
