import Mathlib.Algebra.Module.Defs

/-!
# Modules over a commutative ring

The textbook notion of a module over a commutative ring with unity, as a name for Mathlib's
`Module` under those hypotheses.

## Main definitions

* `RingModule R M`: the `R`-module structures on the abelian group `M`, for a commutative ring `R`.
-/

/-- An `R`-module structure on an abelian group `M`, for a commutative ring `R` with unity: a
scalar multiplication `R → M → M` with `c • d • α = (c * d) • α`, `(c + d) • α = c • α + d • α`,
`c • (α + β) = c • α + c • β` and `1 • α = α`. This is Mathlib's `Module R M` for these `R` and
`M`; its two further fields `0 • α = 0` and `c • 0 = 0` follow from the four laws, since `M` is a
group.

See more: shoup-computational-intro p.376 -/
abbrev RingModule (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] : Type _ :=
  Module R M
