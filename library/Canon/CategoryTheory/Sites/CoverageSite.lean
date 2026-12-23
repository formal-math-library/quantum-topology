import Mathlib.CategoryTheory.Sites.Precoverage

/-!
# Sites: a category with a coverage

A site is a category together with a coverage: covering families of morphisms into each object,
containing the isomorphisms, stable under pullback along any morphism (the fibre products
involved being required to exist) and closed under composition. The three axioms are Mathlib's
classes on a `Precoverage`. The tests give the site of open covers of a topological space, the
Grothendieck topology that a site generates and Mathlib's `Pretopology` when the category has
all pullbacks.
-/

universe v u

namespace CategoryTheory

/-- A site: a category `Carrier` together with a coverage on it. The coverage gives for every
object `X` the collection `coverage X` of its covering families, each a family of morphisms with
target `X`, recorded as the set of its members (a presieve). It obeys three axioms:

* `hasIsos`: for every isomorphism `f`, the one-element family `{f}` is covering;
* `hasPullbacks` and `isStableUnderBaseChange`: if `{fᵢ : Dᵢ ⟶ D}` is covering and `g : C ⟶ D`
  is any morphism, then every fibre product `C ×_D Dᵢ` exists and the projections
  `C ×_D Dᵢ ⟶ C` form a covering family of `C`;
* `isStableUnderComposition`: if `{fᵢ : Dᵢ ⟶ D}` is covering and `{gᵢⱼ : Dᵢⱼ ⟶ Dᵢ}` is covering
  for every `i`, then the composites `{gᵢⱼ ≫ fᵢ}` form a covering family of `D`.

See more: schommer-pries-thesis-2d-extended-tqft p.293 -/
structure CoverageSite where
  /-- The objects of the underlying category. -/
  Carrier : Type u
  /-- The underlying category. -/
  [category : Category.{v} Carrier]
  /-- The coverage: the covering families of each object. -/
  coverage : Precoverage Carrier
  hasIsos : coverage.HasIsos
  hasPullbacks : coverage.HasPullbacks
  isStableUnderBaseChange : coverage.IsStableUnderBaseChange
  isStableUnderComposition : coverage.IsStableUnderComposition

instance (S : CoverageSite.{v, u}) : Category.{v} S.Carrier := S.category

end CategoryTheory
