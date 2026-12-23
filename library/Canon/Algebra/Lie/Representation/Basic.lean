import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Representations of a Lie algebra

A representation of a Lie algebra `g` over a field `k` on a `k`-vector space `V` is a `k`-linear map
`ρ` from `g` to the linear operators on `V` that carries the bracket of `g` to the commutator of
operators. The tests identify these with Mathlib's Lie algebra homomorphisms
`g →ₗ⁅k⁆ Module.End k V` and with `g`-module structures on `V`.
-/

/-- A representation of the Lie algebra `g` on the vector space `V`, both over the field `k`: a
`k`-linear map `ρ` from `g` to the `k`-linear operators on `V` with
`ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x` for all `x`, `y`, the product of operators being composition.
This says that `ρ` is a homomorphism of Lie algebras into `gl(V)`, the operators on `V` under the
commutator bracket.
See more: cdm-vassiliev-book p.466
See more: frenkel-langlands-loop-groups p.389 -/
structure LieAlgebra.Representation (k g V : Type*) [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup V] [Module k V] where
  /-- The linear map `ρ` from `g` to the operators on `V`. -/
  toLinearMap : g →ₗ[k] Module.End k V
  /-- The bracket of `g` goes to the commutator of operators. -/
  map_lie' : ∀ x y : g,
    toLinearMap ⁅x, y⁆ = toLinearMap x * toLinearMap y - toLinearMap y * toLinearMap x
