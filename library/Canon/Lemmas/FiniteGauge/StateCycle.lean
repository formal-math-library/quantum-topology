/-
The hermitian form of the state space does not depend on the fundamental cycle chosen for it.
-/
import Canon.FiniteGauge.StateSpace

/-!
# The fundamental cycle of the hermitian form

The inner product of two states of a closed oriented manifold is written on one fundamental cycle,
`FiniteGauge.stateCycle`.  Every other fundamental cycle gives the same inner product.

## Main results

* `FiniteGauge.bundleIntegral_stateCycle`
* `FiniteGauge.StateSpace.inner_eq_of_isFundamentalCycle`
-/

open AlgebraicTopology BordismB
open scoped ComplexConjugate InnerProductSpace

namespace FiniteGauge

variable {G : Type*} [Group G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {S : ClosedOrientedManifold d} {y : singularChain S.carrier d}

/-- **The chosen fundamental cycle does not matter**: every fundamental cycle gives the same sum of
the products of the values of two states. -/
theorem bundleIntegral_stateCycle (hy : Manifold.IsFundamentalCycle S.orientation y)
    (f f' : stateSubmodule α S) :
    (bundleIntegral ∅ Set.univ fun τ => conj (f.1 τ (stateCycle S)) * f'.1 τ (stateCycle S)) =
      bundleIntegral ∅ Set.univ fun τ => conj (f.1 τ y) * f'.1 τ y := by
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub hy
    (isFundamentalCycle_stateCycle S)
  refine congrArg (bundleIntegral ∅ Set.univ) (funext fun τ => ?_)
  have key (g : stateSubmodule α S) :
      g.1 τ (stateCycle S) = (chainPhase (τ.cochain α) a : ℂ) * g.1 τ y := by
    rw [← g.2.2.2 τ y a hy, ha, add_sub_cancel]
  rw [key, key, map_mul, mul_mul_mul_comm, Complex.conj_mul', Circle.norm_coe]
  simp

/-- The inner product of two states is the sum over the flat bundles on any fundamental cycle. -/
theorem StateSpace.inner_eq_of_isFundamentalCycle [Finite G]
    {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
    (hy : Manifold.IsFundamentalCycle S.orientation y) (f f' : StateSpace α hα S) :
    ⟪f, f'⟫_ℂ = bundleIntegral ∅ Set.univ fun τ => conj (f τ y) * f' τ y :=
  bundleIntegral_stateCycle hy f f'

end FiniteGauge
