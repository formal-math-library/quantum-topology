import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Mathlib.Topology.Homotopy.Contractible

open Set Metric Topology
open scoped UniformConvergence

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)

namespace diffDiskBoundary

/-- The `k`-th derivative `D^k σ : ℝ^d → L^k(ℝ^d; ℝ^d)` of an element `σ` of `Diff(D^d, ∂)`
(extended by the identity to `ℝ^d`). It is a point of the space of such maps with the topology of
uniform convergence on compact sets. For `k = 0` it records `σ` itself.

See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of
Diff(S⁴), §1, unnumbered (statement of the conjecture).
Catalogue: ht-def-4-dimensional-smale-conjecture. -/
def iteratedFDerivOnCompacts (d k : ℕ) (σ : diffDiskBoundary d) :
    𝔼 d →ᵤ[{K | IsCompact K}] ContinuousMultilinearMap ℝ (fun _ : Fin k => 𝔼 d) (𝔼 d) :=
  UniformOnFun.ofFun _ (iteratedFDeriv ℝ k ⇑(σ : Equiv.Perm (𝔼 d)))

/-- The `C^∞` topology on `Diff(D^d, ∂)`. It is the infimum over `k` of the topologies induced by
`σ ↦ D^k σ`, with uniform convergence on compact sets. So a net converges exactly when each of its
derivatives converges uniformly on compacts, equivalently on `D^d`, where they differ from those of
the identity. It is Hausdorff.

See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of
Diff(S⁴), §1, unnumbered (statement of the conjecture).
Catalogue: ht-def-4-dimensional-smale-conjecture. -/
instance instTopologicalSpace (d : ℕ) : TopologicalSpace (diffDiskBoundary d) :=
  ⨅ k, TopologicalSpace.induced (iteratedFDerivOnCompacts d k) inferInstance

end diffDiskBoundary

/-- The generalized Smale conjecture in dimension `d`: the group `Diff(D^d, ∂)`, with its `C^∞`
topology, is contractible. For `d = 4` this is the 4-dimensional Smale conjecture (Kirby's problem
list, Problems 4.34 and 4.126; Randall–Schweitzer). By the splitting
`Diff(S^d) ≃ O_{d+1} × Diff(D^d, ∂)` it is equivalent to `Diff(S^d) ≃ O_{d+1}`. It holds
trivially for `d = 0`, where `Diff(D^0, ∂)` is the trivial group. It is known for `d ≤ 3` (the
case `d = 3` is Hatcher's theorem). It is false for `d = 4`: Watanabe found nontrivial elements
of `π_* BDiff(D^4, ∂) ⊗ ℚ`.

See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of
Diff(S⁴), §1, unnumbered (statement of the conjecture).
Catalogue: ht-def-4-dimensional-smale-conjecture. -/
def SmaleConjectureFor (d : ℕ) : Prop :=
  ContractibleSpace (diffDiskBoundary d)

end
