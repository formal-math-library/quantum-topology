import Canon.HigherCat.InvertibleTheory

/-!
# Higher categories all of whose morphisms are invertible

An `(∞, n)`-category is an `(∞, 0)`-category when all its `j`-morphisms with `0 < j ≤ n` are
invertible. In the model by n-uple simplicial spaces a `j`-morphism is a point of the level
`(1, …, 1, 0, …, 0)` with `j` entries `1`, and it is invertible when it is an invertible arrow of
the simplicial space in which the `j`-morphisms are composed.

## Main definitions

* `CobordismLurie.HasInvertibleMorphisms X`: every morphism of positive dimension of `X` is
  invertible.
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

variable {n : ℕ}

/-- All morphisms of every positive dimension of the n-uple simplicial space `X` are invertible:
for each `j` with `1 ≤ j ≤ n`, every point of the level `(1, …, 1, 0, …, 0)` with `j` entries `1`
is an invertible arrow of the simplicial space `X_{1, …, 1, •, 0, …, 0}`, whose varying index is
the `j`-th and in which the `j`-morphisms are composed, with inverses up to paths in its levels.

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.16
Convention: the (∞,n)-categories are complete n-fold Segal spaces, in which a path between parallel j-morphisms is an invertible (j+1)-morphism; the condition is written for every n-uple simplicial space. -/
def HasInvertibleMorphisms (X : NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ f : ((X.cellLine j) _⦋1⦌) _⦋0⦌, IsInvertible (X.cellLine j) f

end CobordismLurie
