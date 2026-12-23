import Canon.HigherCat.MonoidalFun

/-!
# The higher category of functors

The functors from one `(∞, n)`-category to another are the objects of an `(∞, n)`-category, whose
morphisms are the natural transformations and whose higher cells are the transformations between
these.  For `n`-uple simplicial spaces `A` and `C` this file defines the `n`-uple simplicial space
`functorCategory A C` of homotopy coherent maps from `A` to `C`, which is this `(∞, n)`-category
when `A` and `C` are complete `n`-fold Segal spaces.

The symmetric monoidal functors are treated in the same way in `HigherCat.symmMonoidalFun`.

## Main definitions

* `FurtherTheorems.TangleHypothesis.functorCategory A C`: the `(∞, n)`-category of functors.
-/

universe u

open CategoryTheory HigherCat

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ}

/-- The `(∞, n)`-category `Fun(A, C)` of functors from `A` to `C`, for two `n`-uple simplicial
spaces `A` and `C`.  Its level at a multi-index `k` is the simplicial set of homotopy coherent maps
of `n`-uple simplicial spaces from the product of `A` with the walking cell of multi-index `k` to
`C`, and morphisms of multi-indices act through the walking cells.

So its objects are the homotopy coherent maps from `A` to `C`, the functors; its 1-morphisms are the
coherent maps out of the product of `A` with the walking arrow, the natural transformations; and its
2-morphisms are the coherent maps out of the product of `A` with the free 2-cell between two
parallel arrows.

If `C` is a complete `n`-fold Segal space, then so is `Fun(A, C)`.  If `A` is one as well, then for
every complete `n`-fold Segal space `E` the isomorphism classes of functors from `E` to `Fun(A, C)`
are those of functors from `E × A` to `C`, which determines `Fun(A, C)` up to equivalence.

See more: lurie-classification-tft-cobordism-hypothesis p.43

Convention: an (∞,n)-category is a complete n-fold Segal space, a functor a homotopy coherent map; defined for all n-uple simplicial spaces A and C, with the source's meaning for complete C; then A need not be complete, the functors being those out of its completion. -/
def functorCategory (A C : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n :=
  coherentHom (𝟭 (Fin n → SimplexCategory)ᵒᵖ) A C

end FurtherTheorems.TangleHypothesis
