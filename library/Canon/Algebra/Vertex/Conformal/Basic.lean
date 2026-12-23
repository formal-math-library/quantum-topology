import Mathlib.Analysis.Calculus.Conformal.NormedSpace
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic

/-!
# Two-dimensional conformal field theory: first notions

We treat the Euclidean plane as `ℂ` and set up the language in which conformal field theory on it
is phrased: conformal coordinate changes, quasi-primary fields, and radial quantization.

## Main definitions

* `IsConformalTransformation D w`: on the open set `D`, the map `w` is a conformal coordinate
  change.
* `schwarzian f z`: the value at `z` of the Schwarzian derivative of `f`.
* `CFT.IsQuasiPrimary T ψ r s`: under the action `T` of `SL(2, ℂ)` on fields, `ψ` transforms as
  a quasi-primary field with weights `(r, s)`.
* `CFT.cylinderToPlane`: the exponential map `u ↦ e^{-iu}` taking the cylinder to the plane
  without its origin.
* `CFT.RadialQuantization F S`: a realisation of the correlators of local fields `F` as vacuum
  expectation values of radially ordered operators on `S`.
-/

open scoped MatrixGroups

/-- `w` is a **conformal transformation** of the region `D` of the flat Euclidean plane `ℂ` when
`D` is open, `w` is injective on `D` (hence a coordinate change), and at each point of `D` the real
differential of `w` rescales the metric by a positive factor and keeps the orientation. The
rescaling condition is `ConformalAt` from Mathlib; given it, keeping the orientation amounts to
complex differentiability.

See more: standard textbooks -/
def IsConformalTransformation
    (D : Set ℂ) (w : ℂ → ℂ) : Prop :=
  IsOpen D ∧ Set.InjOn w D ∧ ∀ p ∈ D, ConformalAt w p ∧ DifferentiableAt ℂ w p

/-- The Schwarzian derivative of `f` at `z`, namely `f'''/f' - (3/2) (f''/f')²`. The intended
domain is the set of points where `f' z ≠ 0`; at the others the convention for division by zero
gives the value `0`. -/
noncomputable def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv 3 f z / deriv f z - 3 / 2 * (iteratedDeriv 2 f z / deriv f z) ^ 2

namespace CFT

/-- For a matrix `A = (a b; c d)`, the multiplier `(cx + d)^(-2r) (c̄x̄ + d̄)^(-2s)` in the
transformation law of a quasi-primary field of weights `(r, s)`. We split `cx + d` into modulus
and phase: the modulus is raised to a real power, and the phase to the power `-2(r - s)`. If
`2(r - s)` is an integer, the latter is an integer power and involves no choice of branch. -/
noncomputable def conformalFactor
    (A : SL(2, ℂ)) (r s : ℝ) (x : ℂ) : ℂ :=
  ((‖A 1 0 * x + A 1 1‖ ^
      (-2 * (r + s)) : ℝ) : ℂ) *
    ((A 1 0 * x + A 1 1) / ‖A 1 0 * x + A 1 1‖) ^ ((-2 * (r - s) : ℝ) : ℂ)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Fix a linear action `T` of `SL(2, ℂ)` on fields, and let `ψ` be a field, seen as a function on
the plane. It is **quasi-primary** with real conformal weights `(r, s)` when `r - s` is in
`½ℤ` and, for each matrix `γ = (a b; c d)` and each `x` where `cx + d` does not vanish, acting by
`γ` on the field at `x` gives the field at `(ax + b)/(cx + d)` multiplied by
`conformalFactor γ r s x`.

See more: standard textbooks
Convention: the values of fields may lie in any complex vector space with a linear action; the field is a function of `z` alone, which carries its dependence on `z̄` as well. -/
def IsQuasiPrimary
    (T : Representation ℂ SL(2, ℂ) W)
    (ψ : ℂ → W) (r s : ℝ) : Prop :=
  (∃ n : ℤ, 2 * (r - s) = n) ∧
    ∀ (γ : SL(2, ℂ)) (x : ℂ), γ 1 0 * x + γ 1 1 ≠ 0 →
      T γ (ψ x) =
        conformalFactor γ r s x • ψ ((γ 0 0 * x + γ 0 1) / (γ 1 0 * x + γ 1 1))

/-- The exponential map `z = e^{-iu}`. Its source is the cylinder with coordinate `u = σ + iτ`,
where `σ` is taken modulo `2π`, and its image is the plane with the origin removed.

See more: standard textbooks -/
noncomputable def cylinderToPlane (u : ℂ) : ℂ :=
  Complex.exp (-Complex.I * u)

/-- For a point `x ≠ 0` of the plane, its Euclidean time `τ = log |x|`. -/
noncomputable def radialTime (x : ℂ) : ℝ :=
  Real.log ‖x‖

/-- A **radial quantization** of a theory on the plane whose local fields are `F` and whose
correlation functions are `corr`. It consists of a vacuum in the state space `S` and, for every
field and every point, an operator on `S`. The requirement is that a correlation function at
nonzero points with pairwise different moduli equals the vacuum expectation value of the product
of the corresponding operators, ordered in time as measured by `radialTime`: operators at larger
modulus are placed further left. Here the correlators are part of the data; for the version in
which `corr` is a parameter see `CFT.RadialQuantizationOf`. The convention below writes Φ for `F`
and H for `S`.

See more: standard textbooks
Convention: the CFT enters only through its fields Φ and correlators corr, recorded here; no conformal invariance is asked. The law is asked at zᵢ ≠ 0 of distinct |zᵢ|, where time order is defined, with no fermionic signs. H is a dense domain of the operators; its completion is the Hilbert space. -/
structure RadialQuantization (F : Type*) (S : Type*)
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  /-- The vacuum state, as a vector of `S`. -/
  vacuum : S
  /-- The vacuum vector has length one. -/
  norm_vacuum : ‖vacuum‖ = 1
  /-- The operator on states obtained by inserting a given field at a given point. -/
  op : F → ℂ → Module.End ℂ S
  /-- The correlator of finitely many fields, each listed with its insertion point. -/
  corr : List (F × ℂ) → ℂ
  /-- A correlator is the vacuum expectation value of the radially ordered operator product. -/
  corr_eq : ∀ l : List (F × ℂ), (∀ p ∈ l, p.2 ≠ 0) →
    l.Pairwise (fun p q => radialTime p.2 ≠ radialTime q.2) →
    corr l = inner ℂ vacuum
      (((l.mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2)).map
        (fun p => op p.1 p.2)).prod vacuum)

end CFT
