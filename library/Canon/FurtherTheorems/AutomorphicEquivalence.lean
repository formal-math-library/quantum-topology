/-
Decay functions on a metric space of sites, and the decay of the generator of the spectral flow.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Decay functions of quasi-local interactions

The terms of a quasi-local interaction through two sites are bounded by a function of their
distance. The Lieb–Robinson bounds need functions that are summable over the sites and are
reproduced by convolution. Multiplied by a slower than exponential factor and rescaled, such a
function bounds the interaction that generates the spectral flow.

## Main definitions

* `FurtherTheorems.AutomorphicEquivalence.IsDecayFunction Γ F C`: the decay functions on the sites `Γ`.
* `FurtherTheorems.AutomorphicEquivalence.flowDecay F μ κ`: the decay of the generator.
-/

open Set

namespace FurtherTheorems.AutomorphicEquivalence

/-- `F` is a decay function on the metric space `Γ` of sites, with the convolution constant `C`: it
is positive and non-increasing, its sums `∑ y, F (d(x, y))` over the sites are bounded uniformly in
`x`, and `∑ z, F (d(x, z)) F (d(z, y)) ≤ C F (d(x, y))` for all sites `x` and `y`.

See more: bmns-automorphic-equivalence-within p.13
Convention: the function is defined on all real numbers and free at the negative ones; a sum over all sites is bounded when its finite partial sums are; C is any constant with the bound, not the least one. -/
structure IsDecayFunction (Γ : Type*) [PseudoMetricSpace Γ] (F : ℝ → ℝ) (C : ℝ) : Prop where
  /-- The function is positive. -/
  pos : ∀ r, 0 ≤ r → 0 < F r
  /-- The function is non-increasing. -/
  antitoneOn : AntitoneOn F (Ici 0)
  /-- The function is uniformly summable over the sites. -/
  exists_sum_le : ∃ M, ∀ (x : Γ) (S : Finset Γ), ∑ y ∈ S, F (dist x y) ≤ M
  /-- The convolution constant is positive. -/
  const_pos : 0 < C
  /-- The convolution of the function with itself is at most `C` times the function. -/
  sum_mul_le : ∀ (x y : Γ) (S : Finset Γ), ∑ z ∈ S, F (dist x z) * F (dist z y) ≤ C * F (dist x y)

/-- The decay `F_Ψ(r) = u_μ(max (κ r) (e ^ 2)) F(κ r)` of the interaction that generates the
spectral flow, with `u_μ(x) = exp (-μ x / log x ^ 2)`.

See more: bmns-automorphic-equivalence-within p.16
Convention: κ stands for γ / (8 v), with the gap γ and the Lieb–Robinson velocity v of the model; for κ r < 0, outside the source's domain, the value is u_μ(e ^ 2) F(κ r). -/
noncomputable def flowDecay (F : ℝ → ℝ) (μ κ r : ℝ) : ℝ :=
  Real.exp (-μ * max (κ * r) (Real.exp 2) / Real.log (max (κ * r) (Real.exp 2)) ^ 2) * F (κ * r)

end FurtherTheorems.AutomorphicEquivalence
