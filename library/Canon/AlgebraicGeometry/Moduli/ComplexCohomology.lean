/-
Singular cohomology of a space with complex coefficients.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Mathlib.Analysis.Complex.Basic

/-!
# The cohomology of a space with complex coefficients

The ring in which the classes of cohomological field theories take their values.

## Main definitions

* `ComplexCohomology X`: the direct sum of the groups `H^k(X; ℂ)`.
-/

universe u

open DirectSum AlgebraicTopology

noncomputable section

/-- The cohomology `H^*(X; ℂ)` of a space: the direct sum of its singular cohomology groups with
complex coefficients, a ring by the cup product.

See more: standard textbooks
Convention: `H^*(X; ℂ)` denotes the total singular cohomology, the direct sum of the groups `H^k(X; ℂ)` over all degrees `k ≥ 0`. -/
abbrev ComplexCohomology (X : Type u) [TopologicalSpace X] : Type u :=
  ⨁ k, singularCohomologyB ℂ X ℂ k

end
