import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial
open scoped LinearAlgebra.Projectivization

/-- An affine plane algebraic curve `C` over a field `k` is given by a nonzero polynomial
`f(X, Y) ∈ k[X, Y]`, its defining equation. Two proportional equations are different curves.
A nonzero constant is allowed, and it gives a curve with no points.
Original citation: Milne, Modular Functions and Modular Forms, p. 8.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definition 1.5.
Catalogue: nt-def-affine-plane-curve. -/
structure AffinePlaneCurve (k : Type*) [Field k] where
  /-- The defining polynomial `f(X, Y)`. -/
  eqn : MvPolynomial (Fin 2) k
  /-- The defining polynomial is nonzero. -/
  eqn_ne_zero : eqn ≠ 0

namespace AffinePlaneCurve

variable {k : Type*} [Field k] (C : AffinePlaneCurve k)

/-- The points `C(K)` of `C` with coordinates in a field `K ⊇ k`: the zeros of `f` in `K × K`.
Original citation: Milne, Modular Functions and Modular Forms, p. 8.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definition 1.5.
Catalogue: nt-def-affine-plane-curve. -/
def points (K : Type*) [Field K] [Algebra k K] : Set (Fin 2 → K) :=
  {x | aeval x C.eqn = 0}

/-- The ring of regular functions `k[C] = k[X, Y] / (f(X, Y))`.
Original citation: Milne, Modular Functions and Modular Forms, p. 8.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definition 1.5.
Catalogue: nt-def-affine-plane-curve. -/
abbrev coordinateRing : Type _ :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {C.eqn}

/-- The field of rational functions `k(C)`: the field of fractions of `k[C]`. It is a field when
`f` is irreducible, which is the only case where it is usually named. For reducible `f` it is the
total ring of fractions.
Original citation: Milne, Modular Functions and Modular Forms, p. 8.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definition 1.5.
Catalogue: nt-def-affine-plane-curve. -/
abbrev functionField : Type _ :=
  FractionRing C.coordinateRing

/-- A point `x ∈ K²` is a singular point of `C : f = 0` if `f`, `∂f/∂X` and `∂f/∂Y` all vanish at
`x`.
Original citation: Milne, Modular Functions and Modular Forms, p. 8.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definition 1.5.
Catalogue: nt-def-nonsingular-smooth-affine-plane-curve. -/
def IsSingularPoint {K : Type*} [Field K] [Algebra k K] (x : Fin 2 → K) : Prop :=
  aeval x C.eqn = 0 ∧ ∀ i, aeval x (pderiv i C.eqn) = 0

/-- `C` is nonsingular if there is no point with coordinates in the algebraic closure of `k`
at which `f`, `∂f/∂X` and `∂f/∂Y` all vanish, that is, if `C` has no singular point with
coordinates in `k̄`.
Original citation: Milne, Modular Functions and Modular Forms, p. 8.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definition 1.5.
Catalogue: nt-def-nonsingular-smooth-affine-plane-curve. -/
def IsNonsingular : Prop :=
  ∀ x : Fin 2 → AlgebraicClosure k, ¬ C.IsSingularPoint x

end AffinePlaneCurve

/-- A projective plane curve `C` over a field `k` is given by a nonconstant homogeneous polynomial
`F(X, Y, Z)`. Here this means `F` is homogeneous of degree `deg F`, and `deg F > 0`, which also
excludes `F = 0`.
Original citation: Milne, Modular Functions and Modular Forms, p. 8-9.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definitions 3.12, 6.14; Construction
6.16; Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023).
Catalogue: nt-def-projective-plane-curve. -/
structure ProjectivePlaneCurve (k : Type*) [Field k] where
  /-- The defining homogeneous polynomial `F(X, Y, Z)`. -/
  eqn : MvPolynomial (Fin 3) k
  /-- `F` is homogeneous (of degree its total degree). -/
  isHomogeneous : eqn.IsHomogeneous eqn.totalDegree
  /-- `F` is nonconstant. -/
  totalDegree_pos : 0 < eqn.totalDegree

namespace ProjectivePlaneCurve

variable {k : Type*} [Field k] (C : ProjectivePlaneCurve k)

/-- The points `C(K)` of `C` with coordinates in a field `K ⊇ k`: the points `(x : y : z)` of
`ℙ²(K) = (K³ ∖ 0) / K^×` at which `F` vanishes. The test is made on the chosen representative
`p.rep`. Homogeneity makes it independent of that choice.
Original citation: Milne, Modular Functions and Modular Forms, p. 8-9.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definitions 3.12, 6.14; Construction
6.16; Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023).
Catalogue: nt-def-projective-plane-curve. -/
def points (K : Type*) [Field K] [Algebra k K] : Set (ℙ K (Fin 3 → K)) :=
  {p | aeval p.rep C.eqn = 0}

/-- The homogeneous coordinate ring `k[C] = k[X, Y, Z] / (F(X, Y, Z))`.
Original citation: Milne, Modular Functions and Modular Forms, p. 8-9.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definitions 3.12, 6.14; Construction
6.16; Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023).
Catalogue: nt-def-projective-plane-curve. -/
abbrev homogeneousCoordinateRing : Type _ :=
  MvPolynomial (Fin 3) k ⧸ Ideal.span {C.eqn}

/-- The field of rational functions `k(C)` of a curve with `(F)` prime (`F` irreducible). It is
the field of degree-zero fractions `G / H` in `k[C]`, where `G` and `H` are homogeneous of the
same degree and `H ∉ (F)`. It is realised as the residue field of the homogeneous localisation of
`k[X, Y, Z]` at the prime `(F)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 8-9.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definitions 3.12, 6.14; Construction
6.16; Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023).
Catalogue: nt-def-projective-plane-curve. -/
abbrev functionField [(Ideal.span {C.eqn}).IsPrime] : Type _ :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
  IsLocalRing.ResidueField
    (HomogeneousLocalization.AtPrime (homogeneousSubmodule (Fin 3) k) (Ideal.span {C.eqn}))

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The `k`-algebra structure of `k(C)`, which makes it a field extension of `k`. A constant
`c ∈ k` is sent to the degree-zero polynomial `c`, then into the homogeneous localisation, then to
its residue field.
Original citation: Milne, Modular Functions and Modular Forms, p. 8-9.
See more: Gathmann, Plane Algebraic Curves (class notes 2023), Definitions 3.12, 6.14; Construction
6.16; Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023).
Catalogue: nt-def-projective-plane-curve. -/
noncomputable instance instAlgebraFunctionField {C : ProjectivePlaneCurve k}
    [(Ideal.span {C.eqn}).IsPrime] : Algebra k C.functionField :=
  ((IsLocalRing.residue _).comp ((algebraMap (homogeneousSubmodule (Fin 3) k 0)
    (HomogeneousLocalization.AtPrime (homogeneousSubmodule (Fin 3) k)
      (Ideal.span {C.eqn}))).comp (algebraMap k (homogeneousSubmodule (Fin 3) k 0)))).toAlgebra

/-- A nonzero `v ∈ K³` is a singular point of `C : F = 0` if `F`, `∂F/∂X`, `∂F/∂Y` and `∂F/∂Z`
all vanish at `v`.
Original citation: Milne, Modular Functions and Modular Forms, p. 9.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023), Definition 1.5; Hoskins, Moduli
problems and geometric invariant theory.
Catalogue: nt-def-nonsingular-smooth-projective-plane-curve. -/
def IsSingularPoint {K : Type*} [Field K] [Algebra k K] (v : Fin 3 → K) : Prop :=
  v ≠ 0 ∧ aeval v C.eqn = 0 ∧ ∀ i, aeval v (pderiv i C.eqn) = 0

/-- `C` is nonsingular if `F`, `∂F/∂X`, `∂F/∂Y` and `∂F/∂Z` have no common nonzero zero in the
algebraic closure of `k`. This is Milne's criterion. His definition asks the three affine charts
`F(1, Y, Z)`, `F(X, 1, Z)` and `F(X, Y, 1)` to be nonsingular, and the two agree in every
characteristic.
Original citation: Milne, Modular Functions and Modular Forms, p. 9.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023), Definition 1.5.
Catalogue: nt-def-nonsingular-smooth-projective-plane-curve. -/
def IsNonsingular : Prop :=
  ∀ v : Fin 3 → AlgebraicClosure k, ¬ C.IsSingularPoint v

end ProjectivePlaneCurve

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- The Weierstrass model of Milne's cubic `Y²Z = 4X³ − aXZ² − bZ³`. Setting `x = 4X` and
`y = 4Y` turns `Y² = 4X³ − aX − b` into `y² = x³ − 4a x − 16 b`. Its discriminant is
`2¹² (a³ − 27 b²)`, and its `WeierstrassCurve.j` is Milne's `j(E) = 1728 a³ / (a³ − 27 b²)`.
Rescaling `(a, b) ↦ (c⁴ a, c⁶ b)` gives an isomorphic model, so it does not change `j`.
Original citation: Milne, Modular Functions and Modular Forms, p. 9-10.
See more: Sutherland, 18.783 Elliptic Curves, Lecture 15 (2025), Definition 15.2.
Catalogue: nt-def-j-invariant. -/
def ofClassical (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -4 * a
  a₆ := -16 * b

end WeierstrassCurve
