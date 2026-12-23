import Canon.AlgebraicGeometry.Analytic.Comparison
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.Sites

universe w v u

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat

variable (e : Type u) [Field e] (X : TopCat.{u})

/-- `Shv^all(X)`, all sheaves of `e`-vector spaces on a space `X`: the derived category of the
sheaves of `e`-modules on `X`, with the usual t-structure `DerivedCategory.TStructure.t`.
See more: agkrrv-restricted-variation, §G.1.1.
Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
abbrev AllSheaves [HasDerivedCategory.{w} (Sheaf (ModuleCat.{u} e) X)] : Type _ :=
  DerivedCategory (Sheaf (ModuleCat.{u} e) X)

/-- `Shv^all_{loc.const.}(X) ⊆ Shv^all(X)`: the objects all of whose cohomology sheaves `H^n(F)` are
locally constant (`TopCat.Sheaf.IsLocallyConstant`).
See more: agkrrv-restricted-variation, §4.7.1, unnumbered (implicit).
Catalogue: rt-def-shvall-loc-const-all-sheaves-locally-constant-cohomology. -/
def AllSheaves.locallyConstant [HasDerivedCategory.{w} (Sheaf (ModuleCat.{u} e) X)] :
    ObjectProperty (AllSheaves.{w} e X) :=
  fun F => ∀ n : ℤ, ((DerivedCategory.homologyFunctor _ n).obj F).IsLocallyConstant

end TopCat

namespace AlgebraicGeometry

/-- `Shv^all(Y)` for `Y` over `Spec ℂ`: all sheaves of `e`-vector spaces on `Y(ℂ)` with its
analytic topology, the library's `Scheme.ComplexPoints (R := ℂ) Y p`.
See more: agkrrv-restricted-variation, §G.1.1.
Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
abbrev Scheme.AllSheaves (e : Type) [Field e] (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ))
    [HasDerivedCategory.{w}
      (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) Y p)))] :
    Type _ :=
  TopCat.AllSheaves.{w} e (TopCat.of (Scheme.ComplexPoints (R := ℂ) Y p))

end AlgebraicGeometry

end
