import Canon.HigherCat.InftyCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# `E_n`-monoidal `(∞, k)`-categories

An associative algebra in a symmetric monoidal `(∞, 1)`-category has a unit and a product that are
associative and unital up to coherent isomorphism. When the tensor product is the Cartesian
product, such an algebra is a monoid in Segal's form: a simplicial object `A_•` whose level `A_0`
is terminal and whose Segal maps `A_m → A_1 × ⋯ × A_1` are equivalences. The unit is the map
`A_0 → A_1`, the product is the map `A_1 × A_1 ≃ A_2 → A_1`, and the higher levels carry the
coherences. The product of two monoids is taken level by level, so an algebra in algebras is a
simplicial object in two directions that is a monoid in each, and an `E_n`-algebra is an n-uple
simplicial object that is a monoid in each of its `n` directions.

Here the algebras are taken in `(∞, k)`-categories, in the model of complete k-fold Segal spaces:
an n-uple simplicial object in k-uple simplicial spaces is an (n+k)-uple simplicial space, an
equivalence is a map that is a weak homotopy equivalence at every level, and the terminal
`(∞, k)`-category has weakly contractible levels.

## Main definitions

* `HigherCat.prependIndexFunctor a k`: the multi-index `(a_1, …, a_n, b_1, …, b_k)` as a functor
  of `(b_1, …, b_k)`.
* `HigherCat.IsIteratedMonoid n Y`: the (n+k)-uple simplicial space `Y` is an n-uple simplicial
  object in `(∞, k)`-categories that is a monoid in each of its `n` directions.
* `HigherCat.EnMonoidalCategory n k`: an `E_n`-monoidal `(∞, k)`-category.
* `HigherCat.EnMonoidalCategory.underlying`: the `(∞, k)`-category that carries the structure.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The functor on multi-indices that puts the entries of a multi-index `a` of length `n` in
front of a multi-index of length `k`: it sends `(b_1, …, b_k)` to
`(a_1, …, a_n, b_1, …, b_k)`, and a morphism to itself with identities in front. -/
def prependIndexFunctor {n : ℕ} (a : Fin n → SimplexCategory) (k : ℕ) :
    (Fin k → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory) :=
  Functor.pi' fun i => Fin.addCases
    (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
    (fun i => (Functor.const _).obj (a i))
    (fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j) i

/-- The (n+k)-uple simplicial space `Y`, read as an n-uple simplicial object
`a ↦ Y_{a, •}` in k-uple simplicial spaces, is a **monoid in `(∞, k)`-categories in each of its
`n` directions**:

* for all values `a` of the first `n` indices, the k-uple simplicial space `Y_{a, •}` is an
  `(∞, k)`-category;
* whenever one of the first `n` indices is `0`, the level of `Y` is weakly contractible, so that
  `Y_{a, •}` is then the terminal `(∞, k)`-category, the unit of the Cartesian product;
* in each of the first `n` directions, with all other indices fixed at any values, the simplicial
  space in that index is a Segal space; as its level `0` is weakly contractible, its Segal maps
  compare the level `m` with the m-fold product of the level `1`.

For `n = 0` only the first condition is left: `Y` is an `(∞, k)`-category. Levelwise weak homotopy
equivalences between diagrams of Kan complexes preserve and reflect the conditions
(`HigherCat.isIteratedMonoid_iff_of_levelwise`). -/
def IsIteratedMonoid (n : ℕ) {k : ℕ} (Y : NUpleSimplicialSpace.{u} (n + k)) : Prop :=
  (∀ a : Fin n → SimplexCategory, IsInftyNCategory ((prependIndexFunctor a k).op ⋙ Y)) ∧
    (∀ (i : Fin n) (x : Fin (n + k) → SimplexCategory), x (Fin.castAdd k i) = ⦋0⦌ →
      IsWeakEquivalence (CartesianMonoidalCategory.toUnit (Y.obj (op x)))) ∧
    ∀ (i : Fin n) (x : Fin (n + k) → SimplexCategory), IsSegalSpace (Y.slice (Fin.castAdd k i) x)

/-- An **`E_n`-monoidal `(∞, k)`-category**: an `E_n`-algebra in the `(∞, 1)`-category of
`(∞, k)`-categories, whose tensor product is the Cartesian product. For `n ≥ 1` these are, up to
equivalence, the objects of `Alg^(n)`, associative algebras in associative algebras and so on `n`
times (`HigherCat.EnMonoidalCategory.exists_iteratedAlgebras`), and for `n = 0` the objects with a
unit map (`HigherCat.EnMonoidalCategory.exists_unitMaps`).

For `n ≥ 1` it is given as an n-uple simplicial object `a ↦ Y_{a, •}` in `(∞, k)`-categories, the
(n+k)-uple simplicial space `carrier`, that is a monoid in each of its `n` directions. In each
direction the level `0` is the terminal `(∞, k)`-category and the level `m` is the m-fold product
of the level `1`, the unit and the product being the maps from the levels `0` and `2` to the
level `1`. The `(∞, k)`-category with this structure is `Y_{1, …, 1, •}`.

For `n = 0` there is no direction, `carrier` is an `(∞, k)`-category `C`, and the structure is a
unit: an object of `C`, that is, a functor from the terminal `(∞, k)`-category to `C`. So an
`E_0`-monoidal `(∞, k)`-category is a pointed `(∞, k)`-category. For `n ≥ 1` the field `unit`
carries nothing.

See more: standard textbooks
See more: lurie-classification-tft-cobordism-hypothesis p.88
See more: lurie-classification-tft-cobordism-hypothesis p.87
Convention: `(∞, k)`-categories are complete k-fold Segal spaces; an associative algebra for the Cartesian product is a monoid in Segal's form, a simplicial object with terminal level `0` whose Segal maps are level-by-level weak equivalences; an iterated algebra is such a monoid in each direction. -/
structure EnMonoidalCategory (n k : ℕ) where
  /-- The n-uple simplicial object in `(∞, k)`-categories, as an (n+k)-uple simplicial space. -/
  carrier : NUpleSimplicialSpace.{u} (n + k)
  /-- It is a monoid in `(∞, k)`-categories in each of its `n` directions. -/
  isIteratedMonoid : IsIteratedMonoid n carrier
  /-- For `n = 0`, the unit: an object of the `(∞, k)`-category. -/
  unit : n = 0 → carrier.Obj

/-- The `(∞, k)`-category that carries an `E_n`-monoidal structure: the levels `(1, …, 1, •)` of
the n-uple simplicial object, with `1` in each of the `n` directions. For `n = 0` these are all
the levels. -/
def EnMonoidalCategory.underlying {n k : ℕ} (C : EnMonoidalCategory.{u} n k) :
    NUpleSimplicialSpace.{u} k :=
  (prependIndexFunctor (fun _ : Fin n => ⦋1⦌) k).op ⋙ C.carrier

end HigherCat
