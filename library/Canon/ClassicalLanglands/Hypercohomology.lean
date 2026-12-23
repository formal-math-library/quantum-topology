import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheaf

/-!
# Hypercohomology of complexes of sheaves of modules

For a topological space `X` and a commutative ring `k`, the `n`-th hypercohomology of a bounded
below complex of sheaves of `k`-modules on `X` is the `n`-th cohomology of its image under the
right derived functor of global sections. It is a `k`-module and is functorial in the complex.

## Main definitions

* `ClassicalLanglands.globalSections`: the functor `Γ(X, -)` on sheaves of `k`-modules.
* `ClassicalLanglands.hypercohomology`: the functor sending a bounded below complex `K` to
  `Hⁿ(X, K)`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

variable (k : Type u) [CommRing k] (X : TopCat.{u})

/-- The functor of global sections on sheaves of `k`-modules on `X`. -/
def globalSections : TopCat.Sheaf (ModuleCat.{u} k) X ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ (evaluation _ _).obj (op ⊤)

instance : (globalSections k X).Additive where
  map_add := by intros; rfl

/-- The `n`-th hypercohomology `Hⁿ(X, K)` of a bounded below complex `K` of sheaves of
`k`-modules on the space `X`: the `n`-th cohomology of `RΓ(X, K)`, where `RΓ(X, -)` is the right
derived functor of global sections on the bounded below derived category. It is functorial in
`K`.

See more: decataldo-migliorini-decomposition p.10
See more: standard textbooks -/
def hypercohomology (n : ℤ) :
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) ⥤ ModuleCat.{u} k :=
  letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  letI := HasDerivedCategory.standard (ModuleCat.{u} k)
  DerivedCategory.Plus.Q ⋙ (globalSections k X).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) n

end ClassicalLanglands

end
