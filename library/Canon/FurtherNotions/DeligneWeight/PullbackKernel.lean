/-
The cohomology classes of a variety that vanish on a semi-simplicial smooth projective variety.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.AlgebraicTopology.SingularCohomology

/-!
# The kernel of the pull-back to a semi-simplicial variety

A semi-simplicial variety has the cohomology of its realisation.  So the cohomology of a variety `Z`
is pulled back to the semi-simplicial varieties over `Z`.

## Main definitions

* `ComparisonTheorems.DeligneWeight.pullbackKernel D i`: the classes in `H^i(Z; ℚ)` that vanish on `D`.
-/

open AlgebraicTopology Module Module.Grassmannian

namespace ComparisonTheorems.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b r : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- The **kernel of the pull-back** `H^i(Z; ℚ) → H^i(D; ℚ)` from a projective variety `Z` to a
semi-simplicial smooth projective variety `D` over `Z`, with the levels `0, …, r - 1`.  The cohomology
of `D` is that of its realisation.

See more: standard textbooks -/
noncomputable def pullbackKernel (D : SmoothTruncation Z r) (i : ℕ) :
    Submodule ℚ (singularCohomologyB ℚ Z ℚ i) :=
  LinearMap.ker (singularCohomologyB.map ℚ ℚ i D.realisationMap)

end ComparisonTheorems.DeligneWeight
