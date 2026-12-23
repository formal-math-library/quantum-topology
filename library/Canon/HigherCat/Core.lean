import Canon.HigherCat.NUple

/-!
# The space of objects of an n-uple simplicial space

The simplicial set at the multi-index `(0, …, 0)` of an n-uple simplicial space `X` is its space
of objects `HigherCat.NUpleSimplicialSpace.core X`.  When `X` is a complete n-fold Segal space,
that is, a model of an (∞,n)-category, this space is a model of the ∞-groupoid of its objects and
invertible morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The space of objects of an n-uple simplicial space `X`: the simplicial set of `X` at the
multi-index `(0, …, 0)`, which is the value of `X` on the `0`-cell.  Its vertices are the objects
of `X`.

See more: ayala-francis-cobordism-hypothesis p.13
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: (∞,n)-categories are n-fold Segal spaces, so the value on the 0-cell is the level (0, …, 0); it is taken for every n-uple simplicial space, and it is the ∞-groupoid left after discarding non-invertible morphisms only when X is complete. -/
def core (X : NUpleSimplicialSpace.{u} n) : SSet.{u} :=
  X.obj (op (zeroIndex n))

end NUpleSimplicialSpace

end HigherCat
