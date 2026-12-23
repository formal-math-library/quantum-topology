import Mathlib.Algebra.Group.End
import Mathlib.Order.Interval.Set.Defs

/-!
# The symmetric group on the set `{1, …, n}`

The group of bijections of `{1, …, n}` under composition, for every natural number `n`, with
the group structure that Mathlib puts on the permutations of a type.
-/

/-- The symmetric group `Σ_n`, for a natural number `n`: its elements are the bijections of the
set `{1, 2, …, n}` to itself and its product is composition of maps, `(σ τ)(i) = σ(τ(i))`. For
`n = 0` the set is empty and the group is trivial.

See more: schwede-symmetric-spectra p.6 -/
abbrev SymmetricGroup (n : ℕ) : Type :=
  Equiv.Perm (Set.Icc 1 n)
