import Mathlib.Algebra.Ring.Defs

/-!
# Commutative rings with unity

A commutative ring with unity is a set with an addition and a multiplication such that addition
makes it an abelian group, multiplication is associative, commutative and distributes over
addition, and there is a multiplicative identity. This is Mathlib's `CommRing`, and
`CommutativeRingWithUnity R` is a name for it.
-/

universe u

/-- A commutative ring with unity on `R`: an addition and a multiplication on `R` such that `R`
is an abelian group under addition, multiplication is associative and commutative, distributes
over addition on both sides, and has a two-sided identity. The identity need not differ from
zero.

See more: shoup-computational-intro p.184 -/
abbrev CommutativeRingWithUnity (R : Type u) : Type u :=
  CommRing R
