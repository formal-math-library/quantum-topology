import Mathlib.Analysis.Complex.Order

/-!
# Faithful tracial states on complex star algebras

A tracial state takes the value one at the unit, is invariant under cyclic permutations of
products and is positive; it is faithful when only zero has `τ (star a * a) = 0`.

## Main definition

* `LinearMap.IsFaithfulTracialState τ`: the functional `τ` is a faithful tracial state.
-/

open scoped ComplexOrder ComplexConjugate

namespace LinearMap

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The linear functional `τ` on a complex `*`-algebra is a *faithful (positive) tracial state*:
it takes the value `1` at the unit, `τ (a * b) = τ (b * a)`, it sends adjoints to conjugates, and
`τ (star a * a)` is a positive real number for every `a ≠ 0`.

See more: standard textbooks -/
def IsFaithfulTracialState (τ : A →ₗ[ℂ] ℂ) : Prop :=
  τ 1 = 1 ∧ (∀ a b, τ (a * b) = τ (b * a)) ∧ (∀ a, τ (star a) = conj (τ a)) ∧
    ∀ a, a ≠ 0 → 0 < τ (star a * a)

end LinearMap
