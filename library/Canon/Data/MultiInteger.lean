import Mathlib.Order.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# Multi-integers

A multi-integer with `n` components is an ordered list `i = (i₁, …, iₙ)` of `n` integers, an
element of `ℤⁿ`.  For an integer `m`, the expression `1 ⩽ i ⩽ m` means that every component of
`i` lies between `1` and `m` inclusive: it is the componentwise order of Mathlib on `ℤⁿ`, with
`1` and `m` read as the lists `(1, …, 1)` and `(m, …, m)`.
-/

/-- A multi-integer with `n` components: an element `i = (i₁, …, iₙ)` of `ℤⁿ`, that is an
ordered list of `n` integers, written as the function sending an index `k` to the component
`iₖ`.  For an integer `m`, the source's expression `1 ⩽ i ⩽ m` is `1 ≤ i ∧ i ≤ m` in Mathlib's
componentwise order on functions, where the numeral `1` and the cast of `m` are the
multi-integers `(1, …, 1)` and `(m, …, m)`; ranging over `1 ⩽ i ⩽ m` is ranging over the
interval `Finset.Icc 1 m` of multi-integers.
Convention: the components are indexed by `Fin n`, that is by `0, …, n - 1` in place of
`1, …, n`.  The case `n = 0` is allowed: there is one multi-integer with no components, the
empty list.
See more: detcherry-kalfagianni-yang-tv-volume p.2 -/
abbrev MultiInteger (n : ℕ) : Type :=
  Fin n → ℤ
