import Mathlib.Data.Set.Defs
import Mathlib.Data.Nat.Notation

/-!
# Cartesian products of finitely many sets

The Cartesian product `S₁ × ⋯ × Sₙ` of a finite list of sets, as a set of `n`-tuples.

## Main definitions

* `Set.cartesianProduct S`: the tuples `a` with `a i ∈ S i` for every index `i`.

Tuples are functions on `Fin n`; the factor of index `i` is a set in a type `α i` of its own.
The product of `n` copies of one set `S` is `Set.cartesianProduct fun _ : Fin n => S`, and the
tuple with `n` entries equal to `x` is `fun _ : Fin n => x`. The product agrees with Mathlib's
`Set.univ.pi S`; the tests prove this.
-/

namespace Set

/-- The Cartesian product of the sets `S 0, …, S (n - 1)`: the set of the `n`-tuples `a` whose
entry `a i` lies in `S i`, for every index `i`.

See more: shoup-computational-intro p.14
Convention: the indices are those of `Fin n`, not `1, …, n`; `n = 0` is allowed, and then the product is the set of the empty tuple. -/
def cartesianProduct {n : ℕ} {α : Fin n → Type*} (S : ∀ i, Set (α i)) : Set (∀ i, α i) :=
  {a | ∀ i, a i ∈ S i}

end Set
