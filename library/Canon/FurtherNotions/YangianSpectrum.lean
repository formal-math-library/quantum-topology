/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.QuantumGroup.Yangian.Poles

/-!
# The poles of the eigenvalues of a Yangian module

On a finite-dimensional module over the Yangian the commuting fields `ξ_i(u)` are rational
functions of `u`, and so are their eigenvalues.  Gautam and Toledano Laredo attach to a set `Π` of
complex numbers the category of the modules on which these eigenvalues have their zeros and poles in
`Π`.

## Main definition

* `ComparisonTheorems.YangianSpectrum.eigenvaluePoles C ħ V`: the poles of the eigenvalues; the same set
  as `QuantumGroup.Yangian.eigenvaluePoles`, by a test.
-/

open QuantumGroup QuantumGroup.Yangian

universe u v

namespace ComparisonTheorems.YangianSpectrum

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)
  (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- The set of the poles of the eigenvalues of the `ξ_i(u)` on `V`, over all nodes `i`: the poles of
the rational functions `γ(u) = 1 + ħ ∑ r, γ_r u^(-r-1)` for which some vector `v ≠ 0` satisfies
`ξ_{i,r} v = γ_r v` for all `r`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.28
See more: gautam-toledano-laredo-yangians-quantum-loop p.20
Convention: the page that defines these sets has one commuting rational function `M`; this is the union of its sets of poles for `M = ξ_i(u)` over all nodes `i`. On a finite-dimensional module every eigenvalue of the commuting family `ξ_{i,r}` has an eigenvector, so this is every eigenvalue; their zeros are not counted. This is the set `𝒫_S` of p.28, by part (iii) of its lemma; on a finite-dimensional module, the source's case, it is the set `𝒫` of all poles of the `ξ_i(u)`, by `QuantumGroup.Yangian.eigenvaluePoles_eq_iUnion_xiPoles`: the unipotent parts add none. For a series that is not rational every number counts as a pole. -/
def eigenvaluePoles : Set ℂ :=
  {z | ∃ (i : I) (γ : ℕ → ℂ) (v : V), v ≠ 0 ∧ (∀ r, xiOp C ħ V i r v = γ r • v) ∧
    z ∈ RationalSeries.poles fun r => ħ * γ r}

end ComparisonTheorems.YangianSpectrum
