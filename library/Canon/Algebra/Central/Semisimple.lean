import Canon.Algebra.Central.Simple

/-- A *division ring* (skew field), as a property of a ring `A`: `A` has two distinct elements
and every nonzero element of `A` is a unit, i.e. has a two-sided inverse `b` with
`a b = 1 = b a`. A *division algebra* over a field `k` is a `k`-algebra `A` with
`IsDivisionRing A`: its underlying ring is a division ring. This is the `Prop`-valued
counterpart of Mathlib's class `DivisionRing`, as `IsField` is of `Field`.
Original citation: Milne, Class Field Theory, Example 1.10.
See more: Stacks Project, Tag 0740.
See more: Milne, Introduction to Shimura varieties, p. 130, unnumbered (§ Division algebras; the
Brauer group).
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §15, unnumbered,
'Division algebras; the Brauer group'.
Catalogue: nt-def-division-algebra. -/
structure IsDivisionRing (A : Type*) [Ring A] : Prop where
  /-- `A` is nontrivial: `0 ≠ 1`, so the zero ring is not a division ring. -/
  exists_pair_ne : ∃ x y : A, x ≠ y
  /-- Every nonzero element of `A` has a two-sided inverse. -/
  isUnit_of_ne_zero : ∀ {a : A}, a ≠ 0 → IsUnit a
