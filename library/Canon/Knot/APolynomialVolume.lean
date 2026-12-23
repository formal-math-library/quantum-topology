/-
Paths on the A-polynomial curve of a knot that start from the complete structure, in logarithmic
coordinates, and the volume obtained by integration along them.
-/
import Canon.APolynomial
import Canon.Hyperbolic.Volume
import Canon.Knot.Complement
import Canon.Knot.PeripheralPair
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The generalized volume on the A-polynomial curve

The hyperbolic structures on the complement of a hyperbolic knot `K` in the 3-sphere, complete or
not, are recorded by the pairs `(l, m)` of eigenvalues of the holonomies of the longitude and of
the meridian.  These pairs lie on the curve `A(l, m) = 0` of the A-polynomial of `K`, and the
complete structure is the point `(-1, 1)`.  Its volume `Vol(K)` extends to a function on the
curve, by integration of the 1-form `2 (-log |l| d(arg m) + log |m| d(arg l))` along a path that
starts from `(-1, 1)`.

A path is written in the logarithmic coordinates `u` and `v`, where `l = exp u` and
`m = exp v`.  Then `log |l|` and `log |m|` are the real parts of `u` and `v`, and their imaginary
parts are continuous branches of `arg l` and `arg m` along the path.

## Main definitions

* `LogHolonomyPath K`: a piecewise smooth path on the A-polynomial curve of the hyperbolic knot
  `K` from `(-1, 1)`, through smooth points of the curve, that leaves `(-1, 1)` by deformations
  of a discrete faithful representation, in the direction in which the volume decreases.
* `LogHolonomyPath.generalizedVolume`: the number `Vol(K) + 2 ∫ (-log |l| d(arg m) +
  log |m| d(arg l))`, the integral being taken along the path.

The auxiliary `LogHolonomyPath.volumeIntegral` is the integral of the 1-form along a parametrised
curve of the plane of the coordinates `(u, v)`.
-/

open MvPolynomial Metric
open scoped Manifold ContDiff MatrixGroups

/-- The integral of the 1-form `-log |l| d(arg m) + log |m| d(arg l)` along a curve
`s ↦ γ s = (u s, v s)` given in the logarithmic coordinates, with `l = exp u` and `m = exp v`,
over the parameters from `0` to `t`.  Along such a curve `log |l| = Re u`, `log |m| = Re v`, and
`Im u`, `Im v` are branches of `arg l`, `arg m`, so that the integrand at the parameter `s` is
`-Re (u s) * (Im v)' s + Re (v s) * (Im u)' s`. -/
noncomputable def LogHolonomyPath.volumeIntegral (γ : ℝ → ℂ × ℂ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    (-(γ s).1.re * deriv (fun r => (γ r).2.im) s + (γ s).2.re * deriv (fun r => (γ r).1.im) s)

/-- A path on the A-polynomial curve of the hyperbolic knot `K` in the 3-sphere from the complete
hyperbolic structure, in logarithmic coordinates: `t ↦ (u t, v t)`, piecewise smooth on `[0, 1]`,
with the eigenvalues `l = exp u` of the longitude and `m = exp v` of the meridian, so that `Im u`,
`Im v` are branches of `arg l`, `arg m`.  It starts at `(πi, 0)`, the point `(l, m) = (-1, 1)`.
For `0 < t ≤ 1` it runs through smooth points of the curve of the non-abelian representations:
zeros of `B`, where `A = (l - 1) B`, at which a partial derivative of `B` does not vanish; such a
point may have `l = 1`.  The start itself may be a singular point.

For small `t ≥ 0` the pairs `(l, m)` are eigenvalues, on a common eigenvector, of representations
`ρ t` in `SL(2, ℂ)` varying continuously, `ρ 0` faithful and discrete in `PSL(2, ℂ)`; by Thurston
and Mostow–Prasad, not proved here, that is the holonomy of the complete structure up to
conjugation and complex conjugation, and such a knot is hyperbolic.  Of the two conjugate branches
it is the one on which `∫ -log |l| d(arg m) + log |m| d(arg l)` is negative for small `t > 0`.

See more: gukov-a-polynomial p.39
See more: gukov-a-polynomial p.38
Convention: K is hyperbolic by a discrete faithful representation; l = exp u is X 0, m = exp v is X 1 of IsAPolynomial, abelian factor X 0 - 1 divided out; arg l, arg m start at π, 0; only 0 ≤ t ≤ 1 counts; the branch deforms that representation, told from its conjugate by negative volume near 0. -/
structure LogHolonomyPath (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) where
  /-- The path `t ↦ (u t, v t)`, in the logarithmic coordinates. -/
  toFun : ℝ → ℂ × ℂ
  /-- The path starts at `(u, v) = (πi, 0)`, the point `(l, m) = (-1, 1)` of the complete
  structure. -/
  map_zero : toFun 0 = (Real.pi * Complex.I, 0)
  /-- The path is piecewise smooth on `[0, 1]`. -/
  piecewise_smooth : ∃ (n : ℕ) (c : Fin (n + 2) → ℝ),
    StrictMono c ∧ c 0 = 0 ∧ c (Fin.last (n + 1)) = 1 ∧
      ∀ i : Fin (n + 1), ContDiffOn ℝ ∞ toFun (Set.Icc (c i.castSucc) (c i.succ))
  /-- After its start the path runs through smooth points of the A-polynomial curve, the factor
  `l - 1` of the abelian representations being left out. -/
  smooth_point : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
      ∃ B : MvPolynomial (Fin 2) ℤ, A = (X 0 - 1) * B ∧
        aeval ![Complex.exp (toFun t).1, Complex.exp (toFun t).2] B = 0 ∧
          (aeval ![Complex.exp (toFun t).1, Complex.exp (toFun t).2] (pderiv 0 B) ≠ 0 ∨
            aeval ![Complex.exp (toFun t).1, Complex.exp (toFun t).2] (pderiv 1 B) ≠ 0)
  /-- Near its start the path is carried by representations that deform a discrete faithful
  one. -/
  deforms_faithful : ∃ δ > 0, ∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
    Knot.IsPeripheralPair K μ ℓ ∧
      ∃ ρ : ℝ → (FundamentalGroup K.complement x →* SL(2, ℂ)),
        (∀ g, ContinuousOn (fun t => ρ t g) (Set.Icc 0 δ)) ∧
        Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)) ∧
        DiscreteTopology ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (ρ 0)).range ∧
        ∀ t ∈ Set.Icc (0 : ℝ) δ, (ρ t ℓ) 1 0 = 0 ∧ (ρ t μ) 1 0 = 0 ∧
          (ρ t ℓ) 0 0 = Complex.exp (toFun t).1 ∧ (ρ t μ) 0 0 = Complex.exp (toFun t).2
  /-- Near its start the path runs in the direction in which the volume decreases. -/
  volume_decreasing : ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
    LogHolonomyPath.volumeIntegral toFun t < 0

/-- The generalized volume `Vol(l, m)` of the knot `K` at the end `(l, m)` of a path `γ` on its
A-polynomial curve that starts from the point `(-1, 1)` of the complete hyperbolic structure:
the number `Vol(K) + 2 ∫ (-log |l| d(arg m) + log |m| d(arg l))`, where `Vol(K)` is the
hyperbolic volume of the complement of `K` and the integral is taken along `γ`.  The value
may depend on the path, and not only on its end.

See more: gukov-a-polynomial p.39
See more: gukov-a-polynomial p.38
Convention: K is hyperbolic by a discrete faithful representation; l = exp u is X 0, m = exp v is X 1 of IsAPolynomial, abelian factor X 0 - 1 divided out; arg l, arg m start at π, 0; only 0 ≤ t ≤ 1 counts; the branch deforms that representation, told from its conjugate by negative volume near 0. -/
noncomputable def LogHolonomyPath.generalizedVolume
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (γ : LogHolonomyPath K) :
    ℝ :=
  (Hyperbolic.volume ↥K.complement).toReal + 2 * LogHolonomyPath.volumeIntegral γ.toFun 1
