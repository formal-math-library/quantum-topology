/-
Indecomposable graded projective modules over the algebras `R(ν)` and their classes.
-/
import Canon.KLR.GrothendieckRing
import Canon.KLR.Duality
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Indecomposable graded projective modules over the algebras `R(ν)`

The Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the Khovanov–Lauda–Rouquier algebras is an
algebra over `ℤ[q, q⁻¹]`. It is spanned by the classes of the indecomposable finitely generated
graded projective modules over the algebras `R(ν)`, and the classes of those that are
self-dual correspond to Lusztig's canonical basis when the matrix `Q` comes from an oriented
graph and the ground field has characteristic zero.

## Main definitions

* `KLRAlgebra.grothendieckAlgebra c Q`: the algebra `K₀(R)` over `ℤ[q, q⁻¹]`.
* `KLRAlgebra.IndecomposableProjective c Q`: an indecomposable finitely generated graded
  projective module over one of the algebras `R(ν)`.
* `KLRAlgebra.IndecomposableProjective.k0`: its class in `K₀(R)`.
* `KLRAlgebra.IndecomposableProjective.IsSelfDualShift`: a grading shift of it is self-dual.
-/

universe u v

open CategoryTheory
open scoped DirectSum

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the Khovanov–Lauda–Rouquier algebras, as
an algebra over `ℤ[q, q⁻¹]`: the direct sum over all `ν` of the Grothendieck groups
`K₀(R(ν))` of finitely generated graded projective `R(ν)`-modules, with the product `[Ind]`
induced by induction (the ring structure `K0.gring`), in which `q` acts by shifting the grading
of a module up by one.

See more: khovanov-lauda-i p.35
See more: khovanov-lauda-i p.3 -/
noncomputable def grothendieckAlgebra [DecidableEq I] : AlgCat (LaurentPolynomial ℤ) :=
  AlgCat.of (LaurentPolynomial ℤ) (⨁ ν, K₀ c Q ν)

/-- An indecomposable finitely generated graded projective module over one of the
Khovanov–Lauda–Rouquier algebras `R(ν)`: a multiset `ν`, a graded left `R(ν)`-module that is
finitely generated and projective, and that is indecomposable in the category of graded
modules and degree-preserving maps: it is not zero, and in every decomposition as a direct sum
of two graded modules one of the summands is zero.

See more: khovanov-lauda-i p.26 -/
structure IndecomposableProjective where
  /-- The multiset `ν` of the algebra `R(ν)` over which the module is defined. -/
  ν : Multiset I
  /-- The graded `R(ν)`-module. -/
  module : GradedModuleCatB (grading c Q ν)
  /-- The module is finitely generated and projective. -/
  isFGProjective : GradedModuleCatB.isFGProjective (grading c Q ν) module
  /-- The module is indecomposable. -/
  indecomposable : Indecomposable module

namespace IndecomposableProjective

variable {c Q}

/-- The class `[P]` in the Grothendieck ring `K₀(R)` of an indecomposable finitely generated
graded projective module `P` over `R(ν)`: its class in `K₀(R(ν))`, in the summand of `ν`.

See more: khovanov-lauda-i p.26 -/
noncomputable def k0 [DecidableEq I] (P : IndecomposableProjective c Q) :
    grothendieckAlgebra c Q :=
  DirectSum.of (K₀ c Q) P.ν (KTheory.GradedK0.of P.module P.isFGProjective)

/-- The grading shift `P{s}` of the indecomposable graded projective module `P` is self-dual:
it is isomorphic, by a degree-preserving isomorphism, to its dual `HOM(P{s}, R(ν))^ψ`.

See more: standard textbooks -/
def IsSelfDualShift [Fact (∀ i j, c i j = c j i)] (P : IndecomposableProjective c Q) (s : ℤ) :
    Prop :=
  IsSelfDual c Q P.ν (P.module⟦s⟧)

end IndecomposableProjective

end KLRAlgebra
