import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Algebras with a leading basis over a torus

An algebra has a leading basis over a torus when it has a basis `x α * K μ`, `α` an exponent on a
finite ordered set of variables and `μ` in a lattice, the `K μ` multiply as the lattice adds and
commute with every `x α` up to a nonzero scalar, and `x α * x β` is a nonzero multiple of
`x (α + β)` modulo terms of smaller order.

* `LeadingPBW`: the data and conditions.
* `LeadingPBW.twist_mul`, `LeadingPBW.twist_ne_zero`: the scalars are characters of the lattice
  without zeros.
-/

noncomputable section

open Submodule

/-- An algebra with a basis `x α * K μ` over a torus with leading products. -/
structure LeadingPBW (k A : Type*) [Field k] [Ring A] [Algebra k A] (σ τ O : Type*)
    [AddCommMonoid O] [LinearOrder O] where
  /-- The order of an exponent. -/
  ord : (σ → ℕ) →+ O
  /-- The order separates exponents. -/
  ord_injective : Function.Injective ord
  /-- The exponent zero is least. -/
  ord_zero_le : ∀ α, ord 0 ≤ ord α
  /-- There are no infinite descending chains of exponents. -/
  wellFounded : WellFounded fun α β => ord α < ord β
  /-- The monomial of an exponent. -/
  x : (σ → ℕ) → A
  /-- The torus. -/
  K : Multiplicative (τ → ℤ) →* A
  /-- The scalar of commutation of a torus element with a monomial. -/
  twist : (τ → ℤ) → (σ → ℕ) → k
  /-- The monomial of the exponent zero is one. -/
  x_zero : x 0 = 1
  /-- The torus commutes with the monomials up to scalars. -/
  K_mul_x : ∀ μ α, K (.ofAdd μ) * x α = twist μ α • (x α * K (.ofAdd μ))
  /-- The basis. -/
  basis : Module.Basis ((σ → ℕ) × (τ → ℤ)) k A
  /-- The members of the basis. -/
  basis_apply : ∀ p, basis p = x p.1 * K (.ofAdd p.2)
  /-- The leading term of a product of two monomials. -/
  x_mul : ∀ α β, ∃ c : k, c ≠ 0 ∧
    x α * x β - c • x (α + β) ∈ span k (basis '' {p | ord p.1 < ord (α + β)})

namespace LeadingPBW

variable {k A σ τ O : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid O] [LinearOrder O]
  (P : LeadingPBW k A σ τ O)

/-- A torus element times a member of the basis. -/
theorem K_mul_basis (μ : τ → ℤ) (p : (σ → ℕ) × (τ → ℤ)) :
    P.K (.ofAdd μ) * P.basis p = P.twist μ p.1 • P.basis (p.1, μ + p.2) := by
  rw [P.basis_apply, P.basis_apply, ← mul_assoc, P.K_mul_x, smul_mul_assoc, mul_assoc,
    ← map_mul, ← ofAdd_add]

/-- The monomial of an exponent is a member of the basis. -/
theorem x_eq_basis (α : σ → ℕ) : P.x α = P.basis (α, 0) := by
  rw [P.basis_apply, ofAdd_zero, map_one, mul_one]

/-- A member of the basis times a torus element. -/
theorem basis_mul_K (p : (σ → ℕ) × (τ → ℤ)) (ν : τ → ℤ) :
    P.basis p * P.K (.ofAdd ν) = P.basis (p.1, p.2 + ν) := by
  rw [P.basis_apply, P.basis_apply, mul_assoc, ← map_mul, ← ofAdd_add]

/-- The scalar of commutation is multiplicative in the torus element. -/
theorem twist_mul (μ ν : τ → ℤ) (α : σ → ℕ) :
    P.twist (μ + ν) α = P.twist μ α * P.twist ν α := by
  have h := P.K_mul_x (μ + ν) α
  rw [ofAdd_add, map_mul, mul_assoc, P.K_mul_x, mul_smul_comm, ← mul_assoc, P.K_mul_x,
    smul_mul_assoc, smul_smul, mul_assoc, ← map_mul, ← ofAdd_add,
    ← P.basis_apply (α, μ + ν)] at h
  have := congrArg (fun a => P.basis.repr a (α, μ + ν)) h
  simpa [mul_comm] using this.symm

/-- The scalar of commutation of the unit is one. -/
theorem twist_zero (α : σ → ℕ) : P.twist 0 α = 1 := by
  have h := P.K_mul_x 0 α
  rw [ofAdd_zero, map_one, one_mul, mul_one, P.x_eq_basis] at h
  simpa using (congrArg (fun a => P.basis.repr a (α, 0)) h).symm

/-- The scalar of commutation does not vanish. -/
theorem twist_ne_zero (μ : τ → ℤ) (α : σ → ℕ) : P.twist μ α ≠ 0 := fun h => by
  simpa [P.twist_zero, h] using P.twist_mul μ (-μ) α

/-- The character of the lattice given by the commutation with a monomial. -/
def twistChar (α : σ → ℕ) : Multiplicative (τ → ℤ) →* k where
  toFun μ := P.twist μ.toAdd α
  map_one' := P.twist_zero α
  map_mul' μ ν := P.twist_mul μ.toAdd ν.toAdd α

end LeadingPBW

end
