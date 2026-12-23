import Canon.Bordism.Higher.Gamma
import Canon.HigherCat.MonoidalFun

/-!
# The higher category of field theories

The field theories of dimension `n` with values in a symmetric monoidal `(∞, n)`-category `C`
are the symmetric monoidal functors from the bordism category `Bord_n` to `C`, and they are the
objects of an `(∞, n)`-category `Hom(Bord_n, C)`, whose morphisms are the symmetric monoidal
natural transformations and their higher analogues.

Here a symmetric monoidal `(∞, n)`-category is a functor from Segal's category `Γ` to `n`-uple
simplicial spaces, the bordism category is the `Γ`-object of `n`-dimensional bordisms embedded
in `ℝ^∞ × ℝ^n` with disjoint union, and `Hom(Bord_n, C)` is the `n`-uple simplicial space of
symmetric monoidal functors between them.

## Main definitions

* `HigherBord.homBord n C`: the `n`-uple simplicial space `Hom(Bord_n, C)`.
* `HigherBord.homBord.value Z K p`: the value of a field theory at a bordism.
-/

open CategoryTheory

namespace HigherBord

open HigherCat Simplicial Opposite

/-- The higher category `Hom(Bord_n, C)` of field theories of dimension `n` with values in `C`,
a functor from Segal's category `Γ` to `n`-uple simplicial spaces such as a symmetric monoidal
`(∞, n)`-category: the `n`-uple simplicial space of symmetric monoidal functors to `C` from the
`Γ`-object of `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^n`, whose symmetric monoidal
structure is disjoint union.

Its objects are the field theories: the homotopy coherent maps of `Γ`-objects from the bordisms
to `C`, which assign to every bordism a cell of `C` of the same multi-index, to a disjoint
union the product of the values, and to the empty bordism the unit.  Its cells of a multi-index
`k` are the homotopy coherent maps to `C` from the product of the bordisms with the walking
cell of multi-index `k`: for `k = (1, 0, …, 0)` these are the natural transformations between
two field theories, which assign to every object `W` a 1-morphism between the two values at
`W` and to every bordism a square whose filling is a path in a space of cells of `C`; for the
later multi-indices they are the transformations between transformations.

See more: freed-cobordism-hypothesis p.27
See more: freed-cobordism-hypothesis p.27
Convention: Bord_n is the Γ-object PBordGamma n n of bordisms embedded in ℝ^∞ × ℝ^n with disjoint union, not completed; a k-morphism is a homotopy coherent map of Γ-objects from Bord_n times the walking k-cell to C, its naturality cells being paths (strong, not lax); C may be any functor from Γ to spaces of the lowest universe. -/
def homBord (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    NUpleSimplicialSpace.{0} n :=
  symmMonoidalFun (PBordGamma n n) C

/-- The value of the field theory `Z` with values in `C` at a bordism `p`, a cell of a
multi-index `K` of the bordism category: a cell of `C` of the same multi-index. -/
def homBord.value {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (Z : (homBord n C).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : (((PBordGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (((C.obj (1 : ℕ)).obj K) _⦋0⦌) :=
  (symmMonoidalFun.evalAt C K p).app (op ⦋0⦌) Z

end HigherBord
