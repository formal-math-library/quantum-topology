import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Category.TopPair

/-!
# Relative singular homology with coefficients in a module

For a pair of spaces `(X, A)` and a module `M` over a ring `R`, the homology `H_n(X, A; M)` of the
relative singular chain complex with coefficients in `M`.
-/

universe u

open CategoryTheory Limits AlgebraicTopology

/-- The relative singular homology `H_n(X, A; M)` of a pair of spaces `(X, A)` with coefficients
in a module `M` over a ring `R`, which need not be commutative: the `n`-th homology of the
quotient of the singular chain complex of `X` with coefficients in `M` by that of `A`.

The singular chain complex with coefficients in `M` is Mathlib's: in degree `q` it is the direct
sum of copies of `M` indexed by the singular `q`-simplices, that is `S_q(X; R) ⊗_R M` for the free
module `S_q(X; R)` on the singular `q`-simplices, with boundary `∂ ⊗ id_M`. The inclusion of `A`
in `X` induces a map of these complexes, and its cokernel is, degree by degree,
`(S_q(X; R) / S_q(A; R)) ⊗_R M`, because tensoring with `M` is right exact. The homology is an
`R`-module, as `M` is.

Convention: a pair is an embedding of `A` in `X` (Mathlib's `TopPair`); modules are left modules,
and `R`, `M` and the two spaces lie in one universe.

See more: Miller, Lectures on Algebraic Topology, Lecture 20, before Proposition 20.11
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.25.
See more: Miller, Lectures on Algebraic Topology, Lecture 20, before Proposition 20.11 -/
noncomputable def TopPair.relativeHomologyWithCoefficients (R : Type u) [Ring R]
    (M : ModuleCat.{u} R) (P : TopPair.{u}) (n : ℕ) : ModuleCat.{u} R :=
  (cokernel (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map P.map)).homology n
