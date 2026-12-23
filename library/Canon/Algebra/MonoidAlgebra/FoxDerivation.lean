import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Fox derivations of a group ring

The group ring `k[G]` is a bimodule over itself in an unsymmetric way: from the left it acts by
multiplication, from the right through the augmentation `ε : k[G] → k`, the sum of the
coefficients.  The derivations of this bimodule are the Fox derivations of the free differential
calculus: the linear maps `D : k[G] → k[G]` with `D (u v) = D u · ε v + u · D v`.

## Main definition

* `MonoidAlgebra.foxDerivationSubmodule k G`: the Fox derivations of `k[G]`, as a submodule of the
  `k`-linear maps of `k[G]` to itself.
-/

namespace MonoidAlgebra

/-- The Fox derivations of the group ring `k[G]`: the `k`-linear maps `D : k[G] → k[G]` with
`D (u * v) = ε v • D u + u * D v` for all `u` and `v`, where `ε v`, the augmentation of `v`, is
the sum of the coefficients of `v`.  These are the derivations of `k[G]` with values in the
bimodule `k[G]` on which `k[G]` acts by multiplication on the left and through `ε` on the right.
Sums and scalar multiples of Fox derivations are Fox derivations, so they form a submodule of the
linear maps.

See more: goldman-symplectic-nature p.20; goldman-symplectic-nature p.20
Convention: any group `G` and any commutative ring `k` are allowed, the source has `k = ℤ` and `G` free on `x_1, …, x_n`; the product `D u · ε v` of the source is written `ε v • D u`; the Fox derivations are given as the submodule that they form in the `k`-linear maps of the group algebra of `G` to itself. -/
def foxDerivationSubmodule (k G : Type*) [CommRing k] [Group G] :
    Submodule k (MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) where
  carrier := {D | ∀ u v : MonoidAlgebra k G,
    D (u * v) = (v.coeff.sum fun _ c => c) • D u + u * D v}
  add_mem' := fun {D₁ D₂} h₁ h₂ u v => by
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, h₁ u v, h₂ u v, smul_add,
      mul_add, add_add_add_comm]
  zero_mem' := fun u v => by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, mul_zero,
      add_zero]
  smul_mem' := fun c D h u v => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, h u v, smul_add,
      smul_comm c, mul_smul_comm]

end MonoidAlgebra
