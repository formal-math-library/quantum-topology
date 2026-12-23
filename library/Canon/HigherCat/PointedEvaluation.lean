import Canon.HigherCat.Pointed

/-!
# Evaluation of pointed maps at a vertex of the source

A pointed map between `N`-uple simplicial spaces has a value at every vertex of every level of
its source: the value of its underlying homotopy coherent natural transformation there. This file
records that value as a map of simplicial sets from the space of pointed maps to the level of the
target.

## Main definitions

* `HigherCat.pointedMapSpace.evalAt j C x K a`: evaluation at the vertex `a` of the level `K`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ}

/-- Evaluation of pointed maps at a vertex of the source. Let `j : A₀ ⟶ A` be a map of `N`-uple
simplicial spaces, `x` an object of `C`, and `a` a vertex of the level `K` of `A`. The map goes
from the space of maps from `A` to `C` that are constant at `x` on `A₀`, up to a specified
homotopy, to the level `K` of `C`. It sends a pointed map to the value at `a` of its underlying
homotopy coherent natural transformation, and a simplex of pointed maps to the simplex of these
values; the path that witnesses the pointing plays no part. On a map of `N`-uple simplicial
spaces `f : A ⟶ C` that is constant at `x` on `A₀` the value is `f a`.

See more: standard textbooks
Convention: maps are homotopy coherent natural transformations, and the value at `a` is that of the component at the multi-index `K` of `a` itself, with no structure map applied; `a` is any vertex of `A`, in the base or not. -/
noncomputable def pointedMapSpace.evalAt {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (a : A.obj K _⦋0⦌) : pointedMapSpace j C x ⟶ C.obj K :=
  pointedMapSpace.forget j C x ≫ coherentNat.evalAt K a

end HigherCat
