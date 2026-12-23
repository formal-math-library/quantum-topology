import Canon.HigherCat.InftyCategory
import Canon.HigherCat.ZeroTruncated

/-!
# n-categories

A weak n-category has objects, 1-morphisms between objects, 2-morphisms between parallel
1-morphisms, and so on up to n-morphisms, with compositions that are associative and unital up
to coherent higher morphisms. In the model of n-fold complete Segal spaces it is an
`(∞, n)`-category that has no morphisms above dimension `n` other than identities: its spaces
of n-morphisms are homotopically discrete.

## Main definitions

* `HigherCat.IsNCategory X`: the n-uple simplicial space `X` is an n-category.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- An n-category, in the weak sense: an n-uple simplicial space `X` that is an
`(∞, n)`-category whose n-morphisms between two parallel (n-1)-morphisms form a homotopically
discrete space. The condition is given by recursion on `n`. A 0-category is an
`(∞, 0)`-category, a Kan complex, that is homotopically discrete: a set, up to homotopy. An
(n+1)-category is an `(∞, n + 1)`-category in which, for all objects `x` and `y`, the arrows
from `x` to `y` form an n-category. So an n-category has objects; between two objects it has
1-morphisms, the objects of the (n-1)-category of arrows; between two parallel 1-morphisms it
has 2-morphisms; and so on up to the n-morphisms, which between two parallel (n-1)-morphisms
form a set up to homotopy. The compositions of all these morphisms and their coherence are
those of the `(∞, n)`-category.

See more: schommer-pries-thesis-2d-extended-tqft p.17
See more: baez-dolan-higher-dimensional-algebra-tqft p.8
See more: schommer-pries-thesis-2d-extended-tqft p.17
Convention: the source fixes no model; the one taken here is the n-fold complete Segal space of `IsInftyNCategory`, where the Segal conditions carry the compositions and their coherence, cut off above dimension n: the n-morphisms between two parallel (n-1)-morphisms form a homotopically discrete space. -/
def IsNCategory : {n : ℕ} → NUpleSimplicialSpace.{u} n → Prop
  | 0, X => IsInftyNCategory X ∧ IsHomotopicallyDiscrete (X.obj (op (zeroIndex 0)))
  | _ + 1, X => IsInftyNCategory X ∧ ∀ x y : X.Obj, IsNCategory (X.homSpace x y)

end HigherCat
