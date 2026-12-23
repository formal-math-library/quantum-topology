import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# The singular chain complex of a topological space

The singular chain complex `C_*(X)` of a topological space `X` has as `n`-chains the free abelian
group on all the singular `n`-simplices of `X`, the continuous maps from the standard
`n`-simplex to `X`, and as differential the alternating sum of the face operators. Mathlib
builds it, for coefficients in any category with coproducts, as
`AlgebraicTopology.singularChainComplexFunctor`. This file names the complex of abelian groups.

## Main definitions

* `AlgebraicTopology.integralSingularChainComplex X`: the singular chain complex `C_*(X)`.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

/-- The singular chain complex `C_*(X)` of a topological space `X`, a chain complex of abelian
groups (`ℤ`-modules) in degrees `n ≥ 0`: Mathlib's singular chain complex of `X` with
coefficients in `ℤ`. Its group `C_n(X)` of `n`-chains is the free abelian group on the set
`S_n X` of all singular `n`-simplices of `X`, degenerate ones included, which are the continuous
maps from the standard `n`-simplex `Δ^n ⊆ ℝ^{n+1}` to `X`; its differential `C_n(X) → C_{n-1}(X)`
is `∑_{i=0}^{n} (-1)^i d_i` on the basis, where the face operator `d_i` composes a singular
simplex with the `i`-th face map `Δ^{n-1} → Δ^n`, which puts a zero into slot `i`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.12.
See more: Miller, Lectures on Algebraic Topology, Definitions 1.3, 1.6; Anschütz, Lecture notes on étale
cohomology
See more: schwede-symmetric-spectra p.336
Convention: the complex is indexed by the natural numbers, so that there are no chains in negative degrees; abelian groups are taken as `ℤ`-modules, the coefficient group `ℤ` being lifted to the universe of `X`. -/
noncomputable def integralSingularChainComplex (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of X)

end AlgebraicTopology
