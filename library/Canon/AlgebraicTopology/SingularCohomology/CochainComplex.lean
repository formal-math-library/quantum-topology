/-
The singular cochain complex of a topological space with coefficients in a module.
-/
import Canon.Algebra.Homology.Kunneth
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# The singular cochain complex

For a commutative ring `R`, an `R`-module `A` and a topological space `X`, the singular cochain
complex `S^*(X; A)` is the Hom cochain complex into `A` of the singular chain complex
`S_*(X; R)` of `X` with coefficients in `R`.

## Main definitions

* `AlgebraicTopology.singularCochainComplexB R A X`: the cochain complex `S^*(X; A)`.

Its terms and coboundary are computed in
`Canon.AlgebraicTopology.SingularCohomology.CochainComplex.Sanity`, where it is also compared
with the cochains, cocycles and cohomology of `Canon.AlgebraicTopology.SingularCohomology`,
which are written with functions on singular simplices.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

/-- The singular cochain complex `S^*(X; A)` of a topological space `X` with coefficients in a
module `A` over a commutative ring `R`: the Hom cochain complex
`ChainComplex.homCochainComplex` into `A` of the singular chain complex `S_*(X; R)`. Here
`S_*(X; R)` is Mathlib's singular chain complex of `X` with coefficients in `R`, whose module of
`q`-chains is free on the singular `q`-simplices of `X`, placed in the degrees `q ≥ 0` of a chain
complex graded by the integers. So the term of degree `q ≥ 0` is `Hom_R (S_q(X; R), A)`, the
terms of negative degree are zero, and the coboundary is the one of the Hom cochain complex:
`(δ φ) (c) = (-1) ^ q • φ (∂ c)` for `φ` of degree `q` and a chain `c` of degree `q + 1`. The
module `A` may be `R` itself. The ring, the module and the space lie in one universe.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Miller, Lectures on Algebraic Topology, Notation 26.4, Definition 26.5; Møller, From singular
chains to Alexander Duality, Chapter 4; Anschütz, Lecture notes on étale cohomology, Definition 2.14
Convention: the coboundary carries the sign of the Hom cochain complex, (δφ)(c) = (-1)^q φ(∂c) for φ of degree q; the complex is graded by the integers and is zero in negative degrees -/
noncomputable def singularCochainComplexB (R : Type u) [CommRing R] (A : Type u)
    [AddCommGroup A] [Module R A] (X : Type u) [TopologicalSpace X] :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ChainComplex.homCochainComplex
    ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (TopCat.of X)).extend
        ⟨fun q : ℕ => (q : ℤ), Nat.cast_injective, fun {i j} h => by
          rw [ComplexShape.down_Rel] at h ⊢
          omega⟩)
    (ModuleCat.of R A)

end AlgebraicTopology
