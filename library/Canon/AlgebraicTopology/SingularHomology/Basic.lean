import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Category.TopPair

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace TopCat

abbrev SingularSimplex (X : TopCat.{u}) (q : ℕ) : Type u :=
  C(stdSimplex ℝ (Fin (q + 1)), X)

variable (R : Type u) [CommRing R]

abbrev singularChainComplex : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

abbrev singularHomology (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} R :=
  singularChainComplex R ⋙ HomologicalComplex.homologyFunctor _ _ n

end TopCat

namespace TopPair

variable (R : Type u) [CommRing R]

/-- The relative singular chain complex `S_*(X, A; R)` of a pair of spaces `(X, A)`, with
coefficients in a commutative ring `R`: the cokernel, among chain complexes of `R`-modules, of
the chain map `S_*(A; R) ⟶ S_*(X; R)` that the inclusion of `A` in `X` induces. In each degree
`q` it is the quotient `S_q(X; R) / S_q(A; R)` of the free modules on the singular `q`-simplices,
with the boundary induced by that of `S_*(X; R)`.

See more: Miller, Lectures on Algebraic Topology, Definitions 8.5–8.6; Lecture 20, before Proposition
20.11; Sossinsky, Topology-2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.13.
See more: Miller, Lectures on Algebraic Topology, Definitions 8.5–8.6; Lecture 20, before Proposition
20.11; Sossinsky, Topology-2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.29.
See more: Miller, Lectures on Algebraic Topology, Definitions 8.5–8.6; Lecture 20, before Proposition
20.11; Sossinsky, Topology-2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.14.
See more: Miller, Lectures on Algebraic Topology, Definitions 8.5–8.6; Lecture 20, before Proposition
20.11; Sossinsky, Topology-2
Convention: a pair of spaces is an object of Mathlib's category `TopPair`, an embedding of a topological space `A` in a topological space `X`; the degrees are the natural numbers, chains of negative degree being zero; singular chains are Mathlib's, with coefficients in the ring itself. -/
abbrev singularChainComplex (P : TopPair.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel ((TopCat.singularChainComplex R).map P.map)

abbrev singularHomology (P : TopPair.{u}) (n : ℕ) : ModuleCat.{u} R :=
  (singularChainComplex R P).homology n

end TopPair
