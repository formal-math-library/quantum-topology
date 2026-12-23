import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Canon.CategoryTheory.Omega.Basic.CategoryObject

/-!
# The ∞-categories of n-categories

Starting from spaces, the `(n + 1)`-categories are the category objects of the ∞-category of
`n`-categories whose object of objects is a space.

## Main definitions

* `SSet.NCatTower`: the ∞-categories `0Cat`, `1Cat`, `2Cat`, … of small `n`-categories.
* `SSet.NCatTower.diagram`: an `(n + 1)`-category as a simplicial object of `n`-categories.
-/

universe u

open CategoryTheory Simplicial

namespace SSet

open ComplementaryLemmas CategoryObject

/-- The ∞-category of small `n`-categories together with the class of those that are spaces: for
`n = 0` all of them, and for `n + 1` the constant simplicial objects. -/
noncomputable def nCatWithSpaces (n : ℕ) : Σ C : SSet.{u + 1}, (C _⦋0⦌ → Prop) :=
  match n with
  | 0 => ⟨infinityCategoryOfSpaces.{u}, fun _ => True⟩
  | n + 1 => ⟨catObjects (nCatWithSpaces n).1 (nCatWithSpaces n).2,
      fun X => IsConstant (homOfVertex X.1)⟩

/-- The ∞-categories `0Cat`, `1Cat`, `2Cat`, … of small `n`-categories, univalence not required:
`0Cat` is the ∞-category of spaces, and the objects of `(n + 1)Cat` are the category objects of
`nCat` whose object of objects is a space.

See more: gepner-heine-street-roberts p.14
Convention: `(n + 1)`-categories are categories enriched in `nCat`; they are taken as category objects of `nCat`, which is the same for the cartesian product. -/
noncomputable def NCatTower (n : ℕ) : SSet.{u + 1} := (nCatWithSpaces n).1

/-- The simplicial object of `n`-categories that an `(n + 1)`-category is. -/
noncomputable def NCatTower.diagram {n : ℕ} (X : (NCatTower.{u} (n + 1)) _⦋0⦌) :
    nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶ NCatTower.{u} n := homOfVertex X.1

end SSet
