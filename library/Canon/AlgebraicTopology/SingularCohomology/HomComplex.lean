import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Singular cohomology as the cohomology of the dual of the singular chain complex

For a commutative ring `R`, an `R`-module `M` and a topological space `X`, the singular chain
complex `S_*(X; R)` is Mathlib's `AlgebraicTopology.singularChainComplexFunctor`, whose module of
`q`-chains is free on the singular `q`-simplices of `X` and whose boundary is the alternating sum
of the faces.  Applying `Hom_R (-, M)` gives the singular cochain complex, and its cohomology is
the singular cohomology of `X` with coefficients in `M`.

## Main definitions

* `AlgebraicTopology.singularChainsOver R X`: the complex `S_*(X; R)`.
* `AlgebraicTopology.singularHomCoboundary R M X p q`: `Hom_R (∂, M)` from `Hom_R (S_p, M)` to
  `Hom_R (S_q, M)`, for the boundary `∂ : S_q → S_p`.
* `AlgebraicTopology.singularHomCocycles`, `AlgebraicTopology.singularHomCoboundaries`: the kernel
  of the coboundary out of degree `q` and the image of the coboundary into degree `q`.
* `AlgebraicTopology.singularHomCohomology R M X q`: the `R`-module `H^q(X; M)`.
-/

universe u v w

open CategoryTheory

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  (X : Type u) [TopologicalSpace X]

/-- The singular chain complex `S_*(X; R)` of a topological space `X` with coefficients in a
commutative ring `R`: Mathlib's singular chain complex of `X` with coefficients in the `R`-module
`R`, taken in the universe of `X`.  Its module of `q`-chains is the coproduct of copies of `R`
over the singular `q`-simplices of `X`, and its boundary is the alternating sum of the faces. -/
noncomputable abbrev singularChainsOver : ChainComplex (ModuleCat.{max u w} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj (ModuleCat.of R (ULift.{u} R))).obj
    (TopCat.of X)

/-- The map `Hom_R (∂, M) : Hom_R (S_p(X; R), M) → Hom_R (S_q(X; R), M)`, `φ ↦ φ ∘ ∂`, for the
boundary `∂ : S_q(X; R) → S_p(X; R)` of the singular chain complex.  For `q = p + 1` it is the
coboundary `δ` of singular cochains; for other `p` and `q` the boundary, and so this map, is
zero. -/
noncomputable def singularHomCoboundary (p q : ℕ) :
    ((singularChainsOver R X).X p →ₗ[R] M) →ₗ[R] ((singularChainsOver R X).X q →ₗ[R] M) :=
  LinearMap.lcomp R M ((singularChainsOver R X).d q p).hom

/-- The singular `q`-cocycles: the cochains in `Hom_R (S_q(X; R), M)` killed by the coboundary
to degree `q + 1`. -/
noncomputable def singularHomCocycles (q : ℕ) :
    Submodule R ((singularChainsOver R X).X q →ₗ[R] M) :=
  LinearMap.ker (singularHomCoboundary R M X q (q + 1))

/-- The singular `q`-coboundaries: the image in `Hom_R (S_q(X; R), M)` of the coboundary from
degree `q - 1`.  For `q = 0` this is the image of the zero map, as there are no chains in
degree `-1`. -/
noncomputable def singularHomCoboundaries (q : ℕ) :
    Submodule R ((singularChainsOver R X).X q →ₗ[R] M) :=
  LinearMap.range (singularHomCoboundary R M X (q - 1) q)

/-- The **singular cohomology** `H^q(X; M)` of a topological space `X` with coefficients in a
module `M` over a commutative ring `R`, in degree `q`: the `R`-module
`ker (δ : Hom_R (S_q(X; R), M) → Hom_R (S_{q+1}(X; R), M))` modulo
`im (δ : Hom_R (S_{q-1}(X; R), M) → Hom_R (S_q(X; R), M))`, where `S_*(X; R)` is the singular
chain complex of `X` and `δ = Hom_R (∂, M)` is composition with its boundary.  It is the
cohomology of the singular cochain complex `Hom_R (S_*(X; R), M)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Miller, Lectures on Algebraic Topology, Notation 26.4, Definition 26.5; Anschütz, Lecture
notes on étale cohomology, Definition 2.14; Ranicki, Algebraic and Geometric Surgery
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.13.
See more: Miller, Lectures on Algebraic Topology, Lecture 19; Notation 26.4, Definition 26.5; Møller,
From singular chains to Alexander Duality, Definition 4.1 -/
noncomputable abbrev singularHomCohomology (q : ℕ) : Type (max u v w) :=
  singularHomCocycles R M X q ⧸
    (singularHomCoboundaries R M X q).submoduleOf (singularHomCocycles R M X q)

end AlgebraicTopology
