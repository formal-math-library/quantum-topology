import Mathlib.Algebra.Algebra.Hom

/-!
# Algebra homomorphisms to the ground ring

For an algebra `R` over a commutative ring `k`, the set `Hom_{k-Alg}(R, k)` of `k`-algebra
homomorphisms from `R` to `k`. Central characters of representations of `R` are elements of
this set for the centre of `R`.
-/

/-- `Hom_{k-Alg}(R, k)`: the type of homomorphisms of `k`-algebras from the `k`-algebra `R` to
`k`, where `k` is an algebra over itself.
See more: fkl-unicity p.6 -/
abbrev AlgHomToBase (k R : Type*) [CommRing k] [Ring R] [Algebra k R] : Type _ :=
  R →ₐ[k] k
