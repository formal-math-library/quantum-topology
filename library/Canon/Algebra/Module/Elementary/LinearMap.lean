/-
Linear maps between modules over a commutative ring, as a property of a function.
-/
import Mathlib.Algebra.Module.Defs

/-!
# Module homomorphisms

A function between two modules over a commutative ring `R` is an `R`-module homomorphism, or an
`R`-linear map, when it respects addition and commutes with the scalars.

## Main definitions

* `Module.IsHomomorphism R ρ`: the function `ρ` is `R`-linear.

The tests compare it with Mathlib's `IsLinearMap` and with the bundled linear maps `M →ₗ[R] M'`.
-/

namespace Module

/-- A function `ρ : M → M'` between modules over a commutative ring `R` is an `R`-*module
homomorphism*, or an `R`-*linear map*, if `ρ (α + β) = ρ α + ρ β` for all `α`, `β` in `M` and
`ρ (c • α) = c • ρ α` for all `c` in `R` and `α` in `M`.

See more: shoup-computational-intro p.381 -/
def IsHomomorphism (R : Type*) {M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (ρ : M → M') : Prop :=
  (∀ α β : M, ρ (α + β) = ρ α + ρ β) ∧ ∀ (c : R) (α : M), ρ (c • α) = c • ρ α

end Module
