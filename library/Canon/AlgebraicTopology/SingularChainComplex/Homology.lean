/-
Singular homology with coefficients in a commutative ring, as a functor of the space.
-/
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Singular homology with coefficients in a ring

Mathlib's singular homology functor takes a coefficient object of any preadditive category with
coproducts and homology. This file fixes the form with coefficients in a commutative ring `R`:
the functor `H_q(-; R)` from topological spaces to `R`-modules.

## Main definitions

* `AlgebraicTopology.singularHomologyB R q`: the functor `X ↦ H_q(X; R)`.

Its value on `X` is the homology of the complex `AlgebraicTopology.singularChainComplexB R X` of
`Canon.AlgebraicTopology.SingularChainComplex`.
-/

universe u v

open CategoryTheory

namespace AlgebraicTopology

/-- Singular homology `H_q(-; R)` with coefficients in a commutative ring `R`, as a functor from
topological spaces to `R`-modules: Mathlib's singular homology functor of the category of
`R`-modules in degree `q`, at the coefficient module `R`. A space `X` goes to the `q`-th homology
of its singular chain complex `S_*(X; R)`, whose term of degree `n` is the free `R`-module on
the singular `n`-simplices of `X` and whose boundary is the alternating sum of the faces; a
continuous map `f` goes to the map induced by `σ ↦ f ∘ σ` on singular simplices.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.12.
See more: Miller, Lectures on Algebraic Topology, Lecture 19 (functoriality: Lecture 2); Ranicki,
Algebraic and Geometric Surgery
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.13.
See more: Miller, Lectures on Algebraic Topology, Lecture 19 (functoriality: Lecture 2); Ranicki,
Algebraic and Geometric Surgery
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.14; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.13.
See more: Miller, Lectures on Algebraic Topology, Lecture 19 (functoriality: Lecture 2); Ranicki,
Algebraic and Geometric Surgery
Convention: the degree q is a natural number; the ring R, as the coefficient module, is placed in the universe of the space by ULift -/
noncomputable def singularHomologyB (R : Type v) [CommRing R] (q : ℕ) :
    TopCat.{u} ⥤ ModuleCat.{max u v} R :=
  (singularHomologyFunctor (ModuleCat.{max u v} R) q).obj (ModuleCat.of R (ULift.{u} R))

end AlgebraicTopology
