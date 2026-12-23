import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Defs

/-!
# The Mahowald invariant in a monoid

In equivariant homotopy theory the invariant of a stable class `α` with respect to a stable class
`β` is formed in the monoid of all stable stems: `α` is divided by `β` as often as possible, and the
quotients are the invariant.
-/

/-- The *Mahowald invariant* of `α` with respect to `β` in a monoid: the `γ` with `α = γ β^k` for
some `k` such that `α` is not divisible by `β^{k+1}` (`α ≠ γ' β^{k+1}` for every `γ'`).
See more: hopkins-lin-shi-xu-10-8, Definition 1.25.
Catalogue: ht-def-equivariant-mahowald-invariant. -/
def Monoid.mahowaldInvariant {M : Type*} [Monoid M] (β α : M) : Set M :=
  {γ | ∃ k : ℕ, α = γ * β ^ k ∧ ∀ γ' : M, α ≠ γ' * β ^ (k + 1)}
