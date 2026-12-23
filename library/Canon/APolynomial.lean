/-
The A-polynomial of a knot in the three-sphere.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Canon.AlgebraicSet.PurePart
import Canon.Knot.PeripheralPair

/-!
# The A-polynomial

Following Cooper, Culler, Gillet, Long and Shalen, one looks at the representations `ρ` of the
group of a knot in `SL₂(ℂ)` for which the images of the longitude `ℓ` and of a meridian `μ` are
upper triangular, and records the pair `(l, m)` of their upper left entries.

For a group `G` with two chosen elements `ℓ` and `μ`:

* `APolynomial.eigenvalueSet G ℓ μ` : the set of these pairs, a subset of `ℂ²`;
* `APolynomial.deformationVariety G ℓ μ` : its Zariski closure in `ℂ²`;
* `IsAPolynomial G ℓ μ A` : the integer polynomial `A` in two variables is an A-polynomial of
  `(G, ℓ, μ)`.

For a knot `K` in the 3-sphere, whose group is the fundamental group of the complement, with a
meridian and the longitude in the sense of `Knot.IsPeripheralPair`:

* `Knot.deformationVariety K` : the deformation variety of `K`, the set of the pairs `(l, m)`
  themselves, inside `(ℂˣ)²`; its Zariski closure is `APolynomial.deformationVariety` of the group
  of `K` with a peripheral pair;
* `Knot.IsAPolynomial K A` : `A` is an A-polynomial of `K`.

Points of `ℂ²` are functions `Fin 2 → ℂ` and polynomials are `MvPolynomial (Fin 2) _`; the variable
`X 0` is `l` and the variable `X 1` is `m`.
-/

open MvPolynomial

namespace APolynomial

/-- The eigenvalue set of a group `G` with two elements `ℓ` and `μ`: the set of points
`(l, m) ∈ ℂ²` for which some representation `ρ : G → SL₂(ℂ)` sends `ℓ` and `μ` to upper triangular
matrices with upper left entries `l` and `m`.  Coordinate `0` is the eigenvalue `l` of the first
element and coordinate `1` the eigenvalue `m` of the second. -/
def eigenvalueSet (G : Type*) [Group G] (ℓ μ : G) : Set (Fin 2 → ℂ) :=
  {x | ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (ρ ℓ) 1 0 = 0 ∧ (ρ μ) 1 0 = 0 ∧ (ρ ℓ) 0 0 = x 0 ∧ (ρ μ) 0 0 = x 1}

/-- The deformation variety of `(G, ℓ, μ)`: the Zariski closure in `ℂ²` of the eigenvalue set, that
is, the common zero set of all polynomials in two variables that vanish on the eigenvalue set. -/
def deformationVariety (G : Type*) [Group G] (ℓ μ : G) : Set (Fin 2 → ℂ) :=
  zeroLocus ℂ (vanishingIdeal ℂ (eigenvalueSet G ℓ μ))

end APolynomial

/-- `IsAPolynomial G ℓ μ A` says that the polynomial `A` in two variables with integer
coefficients is an A-polynomial of the group `G` with the elements `ℓ` and `μ`: its coefficients
have no common divisor other than `±1`, it has no repeated factor over `ℂ`, and its zero set in
`ℂ²` is the union of the one-dimensional irreducible components of the deformation variety of
`(G, ℓ, μ)`.  Such an `A` is determined up to sign. -/
def IsAPolynomial (G : Type*) [Group G] (ℓ μ : G) (A : MvPolynomial (Fin 2) ℤ) : Prop :=
  (∀ d : ℤ, C d ∣ A → IsUnit d) ∧
  Squarefree (map (Int.castRingHom ℂ) A) ∧
  zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) =
    purePart ℂ 1 (APolynomial.deformationVariety G ℓ μ)

namespace Knot

open Metric
open scoped Manifold

/-- The deformation variety `D(K)` of a knot `K` in the 3-sphere, a subset of the plane: the set
of the pairs `(l, m)` for which some representation of the group of `K` in `SL₂(ℂ)` sends the
longitude `ℓ` and a meridian `μ` of `K` to upper triangular matrices with upper left entries `l`
and `m`.  The group of `K` is the fundamental group of the complement of `K`, and `(μ, ℓ)` is a
peripheral pair of `K`, a meridian together with the preferred longitude; every base point and
every peripheral pair gives the same set.  Both coordinates of a point of this set are nonzero,
and the set is the lift, to the pairs of nonzero numbers, of the image of the restriction map from
the characters of the group of `K` to the characters of the peripheral subgroup.  The set itself
is taken, not its Zariski closure: for the unknot it is the line `l = 1` without the point
`(1, 0)`.

See more: garoufalidis-characteristic-deformation p.3
Convention: coordinate `0` is the eigenvalue `l` of the longitude, coordinate `1` the eigenvalue `m` of the meridian; every base point and peripheral pair gives the same set, so the union over them is taken; the set is the image itself, inside `(ℂˣ)²`, with no Zariski closure in `ℂ²`. -/
def deformationVariety (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Set (Fin 2 → ℂ) :=
  {p | ∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x), IsPeripheralPair K μ ℓ ∧
    p ∈ APolynomial.eigenvalueSet (FundamentalGroup K.complement x) ℓ μ}

/-- `Knot.IsAPolynomial K A` says that the polynomial `A` in two variables with integer
coefficients is an A-polynomial of the knot `K` in the 3-sphere: for a meridian `μ` and the
preferred longitude `ℓ` of `K` in the group of `K`, the coefficients of `A` have no common divisor
other than `±1`, `A` has no repeated factor over `ℂ`, and its zero set in `ℂ²` is the union of the
one-dimensional irreducible components of the Zariski closure of the set of pairs `(l, m)` of
upper left entries of `ρ ℓ` and `ρ μ`, for the representations `ρ` of the group of `K` in `SL₂(ℂ)`
that make both upper triangular.  Every knot has such an `A`, it is determined up to sign, and it
does not depend on the base point or on the peripheral pair.

See more: le-tran-aj-conjecture p.7
See more: gukov-a-polynomial p.16
See more: gukov-a-polynomial p.17
Convention: `X 0` is the eigenvalue `l` of the longitude, `X 1` the eigenvalue `m` of the meridian; every base point and peripheral pair gives the same `A`; all one-dimensional components are kept: the factor `X 0 - 1` of the abelian representations stays, and the unknot has `A = X 0 - 1`. -/
def IsAPolynomial (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (A : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x), IsPeripheralPair K μ ℓ ∧
    _root_.IsAPolynomial (FundamentalGroup K.complement x) ℓ μ A

end Knot
