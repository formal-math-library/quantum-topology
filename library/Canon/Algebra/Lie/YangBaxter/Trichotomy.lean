/-
Gauge steps and rationality of solutions of the classical Yang–Baxter equation.
-/
import Canon.Algebra.Lie.YangBaxter.Spectral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.DiscreteSubset

/-!
# Notions for the Belavin–Drinfeld trichotomy

Nondegenerate solutions of the classical Yang–Baxter equation in difference form are elliptic,
or a single gauge step away from trigonometric ones, or a single gauge step away from rational
ones.  This file defines gauge steps and rationality.

## Main definitions

* `LieAlgebra.expAdjoint a u`: the automorphism `exp (u ad a)`.
* `LieAlgebra.IsGaugeStep`: a single gauge step between solutions.
* `LieAlgebra.IsRationalMap`: rational functions of one variable with values in a vector space.
-/

noncomputable section

open TensorProduct Module Filter

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- The exponential `exp (u ad a)` of the inner derivation `u ad a`, in the topology that the
finite dimensional space of endomorphisms of `g` has as a complex module.

See more: standard textbooks
-/
def expAdjoint (a : g) (u : ℂ) : Module.End ℂ g :=
  letI := moduleTopology ℂ (Module.End ℂ g)
  haveI : IsModuleTopology ℂ (Module.End ℂ g) := ⟨rfl⟩
  haveI := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ g)
  NormedSpace.exp (u • ad ℂ g a)

/-- A **gauge step** from `r` to `r'`, maps from the complex plane to `g ⊗ g`: for some nonzero
constants `c` and `lam`, an automorphism `σ` and an element `a` that annihilates every regular value
of `r`, `r' u = c (σ ⊗ σ)((exp (u ad a) ⊗ 1)(r (lam u)))` outside a discrete set.

The trichotomy calls two solutions equivalent when they are one step apart.  Between meromorphic
maps a step can be taken back, but two steps in a row need not be one step, even on nondegenerate
solutions.  Belavin and Drinfeld's equivalence relation, by a holomorphic family of automorphisms,
is wider: it is `LieAlgebra.IsHolomorphicallyEquivalent`.

See more: abedin-geometrization-solutions-generalized p.2
Convention: one gauge step, as the trichotomy of one-parameter solutions has it, not Belavin–Drinfeld's equivalence relation, which is wider, nor the two-parameter formal one of p.11: rescaling a constant c, variable u ↦ λu, gauge σ exp(u ad a) with a annihilating r; maps are equal off a discrete set. The page gives no formula for its equivalence; a step keeps difference form.
-/
def IsGaugeStep (r r' : ℂ → g ⊗[ℂ] g) : Prop :=
  ∃ (c lam : ℂˣ) (σ : g ≃ₗ⁅ℂ⁆ g) (a : g), (∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0) ∧
    r' =ᶠ[codiscrete ℂ] fun u =>
      c • TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g)
        (LinearMap.rTensor g (expAdjoint a u) (r (lam * u)))

/-- A map of one complex variable to a vector space is **rational** when it is a polynomial with
coefficients in the space divided by a nonzero complex polynomial, outside the finite set of
zeros of the denominator.

See more: standard textbooks
Convention: rational functions are taken up to their values at finitely many points: the values at the zeros of the denominator, where the poles are, play no role.
-/
def IsRationalMap {V : Type*} [AddCommGroup V] [Module ℂ V] (f : ℂ → V) : Prop :=
  ∃ (q : Polynomial ℂ) (p : ℕ →₀ V), q ≠ 0 ∧
    ∀ z, q.eval z ≠ 0 → f z = (q.eval z)⁻¹ • p.sum fun i v => z ^ i • v

end LieAlgebra

end
