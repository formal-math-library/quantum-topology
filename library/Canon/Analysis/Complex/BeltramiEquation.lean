/-
The Beltrami equation and its normalised homeomorphic solutions.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Canon.Analysis.Complex.RiemannSphereOrientation

/-!
# The Beltrami equation

For `μ : ℂ → ℂ` the Beltrami equation is `∂f/∂z̄ = μ ∂f/∂z`. Its derivatives are taken in the
sense of distributions and are required to be locally square integrable, so that `f` need not be
differentiable anywhere in the classical sense.

## Main definitions

* `Complex.HasDistribDeriv v f g`: `g` is the distributional derivative of `f` along `v`.
* `Complex.IsBeltramiSolution μ f`: `f` has locally square-integrable distributional derivatives
  and solves the Beltrami equation with coefficient `μ` almost everywhere.
* `Complex.IsNormalisedBeltramiHomeomorph μ f`: `f` is an orientation-preserving homeomorphism of
  the Riemann sphere that fixes `0`, `1`, `∞` and solves the equation on `ℂ`.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Complex

/-- The locally integrable function `g` on the plane is *the distributional derivative* of the
locally integrable function `f` along the vector `v`: integrating by parts against every smooth
real function `w` with compact support gives `∫ (∂ᵥ w) f = -∫ w g` for Lebesgue measure. It is
determined almost everywhere.

See more: standard textbooks -/
def HasDistribDeriv (v : ℂ) (f g : ℂ → ℂ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
    ∀ w : ℂ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∫ z, fderiv ℝ w z v • f z = -∫ z, w z • g z

/-- The function `f : ℂ → ℂ` is a solution of class `W^{1,2}` locally of the Beltrami equation
with coefficient `μ`: it has distributional derivatives `fx` along `1` and `fy` along `I`, both
square integrable on every compact set, and `∂f/∂z̄ = μ ∂f/∂z` almost everywhere, where
`∂f/∂z̄ = (fx + I fy) / 2` and `∂f/∂z = (fx - I fy) / 2`.

See more: Clop, Faraco, Mateu, Orobitg, Zhong, Beltrami equations with coefficient in the Sobolev space
W^{1,p}, arXiv:math/0703680, §1, eq. (1) (after Ahlfors–Bers, 1960); Lyubich, Conformal Geometry and
Dynamics of Quadratic Polynomials, vol I-II
Convention: only the derivatives are required to be square integrable on compact sets; `μ` is any function and enters only up to a null set. -/
def IsBeltramiSolution (μ f : ℂ → ℂ) : Prop :=
  ∃ fx fy : ℂ → ℂ, HasDistribDeriv 1 f fx ∧ HasDistribDeriv I f fy ∧
    (∀ K : Set ℂ, IsCompact K →
      MemLp fx 2 (volume.restrict K) ∧ MemLp fy 2 (volume.restrict K)) ∧
    ∀ᵐ z, (fx z + I * fy z) / 2 = μ z * ((fx z - I * fy z) / 2)

/-- A *normalised homeomorphic solution* of the Beltrami equation with coefficient `μ`: an
orientation-preserving homeomorphism `f` of the Riemann sphere which fixes `0`, `1` and `∞` and
whose restriction `g` to `ℂ` solves the equation. As `f` fixes `∞`, the map `g` exists and is
unique.

See more: Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II, §14, Measurable
Riemann Mapping Theorem; §11.3 (after Ahlfors–Bers, 1960); Canary, McCullough, Homotopy Equivalences
of 3-Manifolds and Deformation Theory of Kleinian Groups; Druţu, Kapovich, Geometric Group Theory,
Theorem 23.15 -/
def IsNormalisedBeltramiHomeomorph (μ : ℂ → ℂ) (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop :=
  f ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
  f ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
  f OnePoint.infty = OnePoint.infty ∧ RiemannSphere.IsOrientationPreserving f ∧
  ∃ g : ℂ → ℂ, (∀ z : ℂ, f (z : OnePoint ℂ) = (g z : OnePoint ℂ)) ∧ IsBeltramiSolution μ g

end Complex
