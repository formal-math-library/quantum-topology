/-
The relative singular chain complex of a pair of spaces.
-/
import Canon.AlgebraicTopology.SingularChainComplex

/-!
# The relative singular chain complex

For a pair of spaces, a space `A` with a subspace `B`, the singular chains of `B` with
coefficients in a commutative ring `R` form a subcomplex of the singular chains of `A`, and the
quotient complex is the relative singular chain complex of the pair.  Its homology is the
relative singular homology `AlgebraicTopology.relativeHomology`.

## Main definitions

* `AlgebraicTopology.relativeSingularChainComplex R A B h`: the chain complex
  `S_*(A, B; R) = S_*(A; R) / S_*(B; R)` of `R`-modules.
-/

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The **relative singular chain complex** `S_*(A, B; R)`, also called the singular chain
complex of the pair `(A, B)`, with coefficients in a commutative ring `R`.  Here `S_q(A; R)` is
the free `R`-module on the singular `q`-simplices of `A`, the continuous maps from the standard
`q`-simplex to `A`, and the boundary of a singular simplex is the alternating sum of its faces.
Composition with the inclusion of `B` in `A` embeds the chain complex `S_*(B; R)` in
`S_*(A; R)`, compatibly with the boundaries.  The relative complex is the quotient: its module
of `q`-chains is `S_q(A, B; R) = S_q(A; R) / S_q(B; R)`, with the boundary induced by that of
`S_*(A; R)`.

See more: Rognes, Lecture Notes on Algebraic Topology II (2012), §2.6; Miller, Lectures on Algebraic
Topology, Definition 8.5; Sossinsky, Topology-2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.13.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), §2.6; Miller, Lectures on Algebraic
Topology, Definition 8.5; Sossinsky, Topology-2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.29.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), §2.6; Miller, Lectures on Algebraic
Topology, Definition 8.5; Sossinsky, Topology-2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.14.
See more: Rognes, Lecture Notes on Algebraic Topology II (2012), §2.6; Miller, Lectures on Algebraic
Topology, Definition 8.5; Sossinsky, Topology-2
Convention: the pair of spaces is given by two subsets `B ⊆ A` of one ambient space, with the subspace topologies; the degrees are the natural numbers, the chains of negative degree being zero; singular chains are those of Mathlib with coefficients in the ring itself. -/
noncomputable def relativeSingularChainComplex (A B : Set X) (h : B ⊆ A) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  relativeChainComplex R A B h

end AlgebraicTopology
