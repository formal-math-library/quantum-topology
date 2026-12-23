/-
Singular cohomology with coefficients in a module, as a contravariant functor of the space.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Singular cohomology as a functor

For a commutative ring `R`, an `R`-module `A` and a degree `n`, the `R`-modules `H^n(X; A)` of
`Canon.AlgebraicTopology.SingularCohomology` and the pull-backs `f^*` along continuous maps form
a contravariant functor from topological spaces to `R`-modules, the counterpart of Mathlib's
`AlgebraicTopology.singularHomologyFunctor`.

## Main definitions

* `AlgebraicTopology.singularCohomologyB.functor R A n`: the functor `X ↦ H^n(X; A)`.
-/

universe u v w

open CategoryTheory Opposite

namespace AlgebraicTopology

/-- Singular cohomology in degree `n` with coefficients in a module `A` over a commutative ring
`R`, as a contravariant functor from topological spaces to `R`-modules: a space `X` goes to the
`R`-module `H^n(X; A)`, the singular `n`-cocycles of `X` with values in `A` modulo the
coboundaries, and a continuous map `f : X → Y` goes to the pull-back `f^* : H^n(Y; A) → H^n(X; A)`
of classes of cocycles along `f`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Miller, Lectures on Algebraic Topology, Definition 26.5; Lecture 27, opening paragraph;
Anschütz, Lecture notes on étale cohomology, Definition 2.14
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.13; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Miller, Lectures on Algebraic Topology, Definition 26.5; Lecture 27, opening paragraph;
Anschütz, Lecture notes on étale cohomology, Definition 2.14
Convention: the degree is a natural number; the cochains in degree n are the A-valued functions on the singular n-simplices, which is Hom_R(S_n(X; R), A) because S_n(X; R) is free on them; in degree 0 nothing is divided out, as S_{-1} = 0 -/
noncomputable def singularCohomologyB.functor (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (n : ℕ) : TopCat.{u}ᵒᵖ ⥤ ModuleCat.{max u v} R where
  obj X := ModuleCat.of R (singularCohomologyB R X.unop A n)
  map f := ModuleCat.ofHom (singularCohomologyB.map R A n f.unop.hom)
  map_id X := by
    ext c
    exact LinearMap.congr_fun (singularCohomologyB.map_id R A n) c
  map_comp f g := by
    ext c
    exact LinearMap.congr_fun (singularCohomologyB.map_comp R A n f.unop.hom g.unop.hom) c

end AlgebraicTopology
