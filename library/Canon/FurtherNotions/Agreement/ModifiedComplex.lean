/-
The invariant Υ of a complex over the polynomials in two variables.
-/
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.NNReal.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Υ of a complex

A Heegaard diagram with two basepoints `w` and `z` of a knot gives a complex over `F₂[U, V]` that
counts a holomorphic disk with `U ^ n_w V ^ n_z`.  For `t` in `[0, 2]` its `t`-modified complex has
`v ^ (2 - t)` in place of `U` and `v ^ t` in place of `V`, over the long power series in a variable
`v`.  It is graded by `M - t A`, for the Maslov grading `M` and the Alexander grading `A` of the
generators, and `v` lowers the grading by one.  The value of `Υ` at `t` is the greatest degree of a
homogeneous non-torsion class of the homology of this complex.

## Main definitions

* `FurtherNotions.IsUpsilonOfComplex δ M A f`: the function `f` on `[0, 2]` is `Υ` of the complex.

Its parts are `IsUpsilonOfComplex.substitute` (the differential with other elements in place of `U`
and `V`), `IsUpsilonOfComplex.differential` (that of the `t`-modified complex) and
`IsUpsilonOfComplex.nonTorsionDegrees` (the degrees of the non-torsion classes).
-/

open scoped NNReal

noncomputable section

namespace FurtherNotions

variable {G : Type*} (δ : Module.End (MvPolynomial (Fin 2) (ZMod 2))
  (G →₀ MvPolynomial (Fin 2) (ZMod 2)))

/-- The differential `δ` with the elements `p` and `q` of a commutative ring `R` in place of the
variables `U` and `V`: the generators stay, and the coefficients are evaluated. -/
def IsUpsilonOfComplex.substitute {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (p q : R) :
    Module.End R (G →₀ R) :=
  Finsupp.linearCombination R fun x =>
    (δ (Finsupp.single x 1)).mapRange (MvPolynomial.aeval ![p, q]) (map_zero _)

/-- The differential `∂_t` of the `t`-modified complex, over the long power series: the series
`∑ v ^ α` over a well-ordered set of non-negative real exponents.  Each `U ^ i V ^ j` in `δ` becomes
`v ^ (t j + (2 - t) i)`. -/
def IsUpsilonOfComplex.differential (t : Set.Icc (0 : ℝ) 2) :
    Module.End (HahnSeries ℝ≥0 (ZMod 2)) (G →₀ HahnSeries ℝ≥0 (ZMod 2)) :=
  substitute δ (HahnSeries.single (.mk (2 - t) (sub_nonneg.2 t.2.2)) 1)
    (HahnSeries.single (.mk t t.2.1) 1)

/-- The degrees of the homogeneous non-torsion classes of the homology of the `t`-modified complex.
A cycle is homogeneous of degree `g` if `M(x) - t A(x) - α = g` for each of its terms `v ^ α x`, and
its class is non-torsion if no power of `v` makes the cycle a boundary. -/
def IsUpsilonOfComplex.nonTorsionDegrees (M : G → ℤ) (A : G → ℚ) (t : Set.Icc (0 : ℝ) 2) : Set ℝ :=
  {g | ∃ c : G →₀ HahnSeries ℝ≥0 (ZMod 2), (∀ x, ∀ α ∈ (c x).support, (M x - t * A x - α : ℝ) = g) ∧
    differential δ t c = 0 ∧
    ∀ β : ℝ≥0, HahnSeries.single β (1 : ZMod 2) • c ∉ LinearMap.range (differential δ t)}

/-- The function `f` on `[0, 2]` is the invariant `Υ` of the complex with the differential `δ` over
`F₂[U, V]`, the Maslov grading `M` and the Alexander grading `A` of the generators: `f t` is the
greatest degree, for the grading `M - t A`, of a homogeneous non-torsion class of the homology of
the `t`-modified complex.

See more: oss-concordance-homomorphisms-knot p.21 ; oss-concordance-homomorphisms-knot p.20
Convention: for any complex on any set of generators; the knot Floer complex of a diagram counts a disk with `U ^ n_w V ^ n_z`, so that the `t`-modified complex counts it with `v ^ (t n_z + (2 - t) n_w)`. -/
def IsUpsilonOfComplex (M : G → ℤ) (A : G → ℚ) (f : Set.Icc (0 : ℝ) 2 → ℝ) : Prop :=
  ∀ t, IsGreatest (IsUpsilonOfComplex.nonTorsionDegrees δ M A t) (f t)

end FurtherNotions
