/-
The antipode of a weak quasi-Hopf algebra.
-/
import Canon.Lemmas.Hopf.TensorLegs

/-!
# Antipodes of weak quasi-Hopf algebras

A weak quasi-Hopf algebra is an algebra `H` with a multiplicative coproduct `Δ`, which need not
preserve the unit, a counit `ε` and an associator `φ = ∑ φ¹ ⊗ φ² ⊗ φ³`, which need not be
invertible and only has a quasi-inverse `ϕ = ∑ ϕ¹ ⊗ ϕ² ⊗ ϕ³`. Its antipode is a triple
`(S, α, β)` of an anti-automorphism `S` of `H` and two elements `α`, `β` of `H` with

`∑ S(ξ¹) α ξ² = ε(ξ) α`, `∑ ξ¹ β S(ξ²) = ε(ξ) β`, `∑ φ¹ β S(φ²) α φ³ = 1`,
`∑ S(ϕ¹) α ϕ² β S(ϕ³) = 1`,

where `Δ(ξ) = ∑ ξ¹ ⊗ ξ²`. These are the laws of the antipode of a quasi-Hopf algebra, read with
the quasi-inverse in place of the inverse of the associator.

## Main definition

* `Hopf.IsWeakQuasiAntipode Δ ε φ ϕ S α β`: the triple `(S, α, β)` is an antipode.

It is written on the data that enter it, as `Hopf.quasiDrinfeldElement` is. Triple tensors are
bracketed to the left, `(H ⊗ H) ⊗ H`.
-/

open TensorProduct

namespace Hopf

universe u v

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- An antipode of a weak quasi-Hopf algebra `H` with coproduct `Δ`, counit `ε`, associator
`φ = ∑ φ¹ ⊗ φ² ⊗ φ³` and quasi-inverse `ϕ = ∑ ϕ¹ ⊗ ϕ² ⊗ ϕ³` of the associator: a triple
`(S, α, β)` of an anti-automorphism `S` of the algebra `H`, that is a bijective linear map with
`S(a b) = S(b) S(a)`, and two elements `α`, `β` of `H` such that, writing `Δ(ξ) = ∑ ξ¹ ⊗ ξ²`,

* `∑ S(ξ¹) α ξ² = ε(ξ) α` for all `ξ`;
* `∑ ξ¹ β S(ξ²) = ε(ξ) β` for all `ξ`;
* `∑ φ¹ β S(φ²) α φ³ = 1`;
* `∑ S(ϕ¹) α ϕ² β S(ϕ³) = 1`.

The conditions are taken for arbitrary linear maps `Δ`, `ε` and tensors `φ`, `ϕ`: none of the
laws of a weak quasi-Hopf algebra enters the definition.

See more: alekseev-grosse-schomerus-i p.37 -/
structure IsWeakQuasiAntipode (Δ : H →ₗ[k] H ⊗[k] H) (ε : H →ₗ[k] k)
    (φ ϕ : (H ⊗[k] H) ⊗[k] H) (S : H →ₗ[k] H) (α β : H) : Prop where
  /-- `S` is bijective. -/
  bijective : Function.Bijective S
  /-- `S` reverses products. -/
  map_mul : ∀ a b : H, S (a * b) = S b * S a
  /-- `∑ S(ξ¹) α ξ² = ε(ξ) α`. -/
  counit_alpha : ∀ ξ : H, mulInsertTwo S α LinearMap.id (Δ ξ) = ε ξ • α
  /-- `∑ ξ¹ β S(ξ²) = ε(ξ) β`. -/
  counit_beta : ∀ ξ : H, mulInsertTwo LinearMap.id β S (Δ ξ) = ε ξ • β
  /-- `∑ φ¹ β S(φ²) α φ³ = 1`. -/
  assoc_eq_one : mulInsertThree LinearMap.id β S α LinearMap.id φ = 1
  /-- `∑ S(ϕ¹) α ϕ² β S(ϕ³) = 1`. -/
  assocInv_eq_one : mulInsertThree S α LinearMap.id β S ϕ = 1

end Hopf
