import Canon.HigherCat.Core
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The underlying `∞`-groupoid of an `(∞, n)`-category

An `(∞, n)`-category `C` has an underlying `∞`-groupoid `C^∼`, what is left of `C` when the
morphisms that are not invertible are discarded, and `C^∼` is included in `C`. For an n-uple
simplicial space `X` the `∞`-groupoid is the space of objects of `X`, regarded as a constant
n-uple simplicial space, and the inclusion is made of the degeneracy maps of `X`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.underlyingGroupoid X`: the underlying `∞`-groupoid of `X`
  with its inclusion, an object over `X`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The map from the constant n-uple simplicial space at the space of objects of `X` to `X`
whose component at a multi-index `k` is the degeneracy map from the level `(0, …, 0)` to the
level `k`. -/
def coreInclusion (X : NUpleSimplicialSpace.{u} n) : const n X.core ⟶ X where
  app k := X.map (toZero k.unop).op
  naturality k k' h := by
    change 𝟙 (X.obj (op (zeroIndex n))) ≫ X.map (toZero k'.unop).op =
      X.map (toZero k.unop).op ≫ X.map h
    rw [Category.id_comp, ← X.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj
      (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The underlying `∞`-groupoid of an n-uple simplicial space `X`, with its inclusion into `X`:
the object over `X` whose source is the constant n-uple simplicial space at the space of
objects of `X`, the level `(0, …, 0)`, and whose map to `X` has as component at a multi-index
`k` the degeneracy map from the level `(0, …, 0)` to the level `k`. A constant n-uple
simplicial space is an `∞`-groupoid regarded as an `(∞, n)`-category. When `X` is a complete
n-fold Segal space, a model of an `(∞, n)`-category `C`, this is `C^∼` with its inclusion into
`C`: of the morphisms of `C` the degenerate ones are kept, and by completeness these are the
invertible ones up to homotopy (on the nose when the spaces of `X` are discrete).

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: `(∞, n)`-categories are complete n-fold Segal spaces and `∞`-groupoids are constant n-uple simplicial spaces; stated for every n-uple simplicial space, where without completeness some invertible morphisms are not degenerate and are discarded as well. -/
def underlyingGroupoid (X : NUpleSimplicialSpace.{u} n) : Over X :=
  Over.mk (coreInclusion X)

end NUpleSimplicialSpace

end HigherCat
