/-
Models of the thin parts of holomorphic curves near a node.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Models of thin parts

Near a node of hyperbolic type a curve is a part of `z₁ z₂ = -r`, `z₃ = 0`, with its boundary on
`ℝ³`, and near a node of elliptic type it is a part of `z₁² + z₂² = 4 r`, `z₃ = 0`.  In the
coordinate `s` of the curve, scaled to `r = 1`, its tangents are `bandTangent s` and
`holeTangent s`.

The sign of a curve is defined by a rotation `N` of its normal planes that has standard values at
the boundary and at the ends of the thin part.  It does not commute with the Cauchy-Riemann
operator, but does so when a term `W` of order zero is added, and solutions for this operator are
nearly sections over the discs to both sides of the node.

## Main definitions

* `BareCurves.IsTurnModel Ω τ N W e`: a rotation `N` of the planes normal to `τ` with a term `W`.
* `BareCurves.IsBandModel N W e`, `BareCurves.IsHoleModel N W e`: the values at boundary and ends.
* `BareCurves.SplitsBand W`, `BareCurves.SplitsHole W`: solutions over thin parts.

This file contains definitions for lemmas only.
-/

open Complex Metric Set
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Twice the antilinear part of the derivative of `w`, on the vector `1`. -/
def antiDeriv (w : ℂ → Fin 3 → ℂ) (s : ℂ) : Fin 3 → ℂ :=
  fderiv ℝ w s 1 + I • fderiv ℝ w s I

/-- The fields `N s` are rotations by a right angle of planes normal to `τ s`, with the sections `e`
on which they are multiplication by `i`.  With the terms `W` of order zero the Cauchy-Riemann
operator commutes with them, up to multiples of `τ`. -/
structure IsTurnModel (Ω : Set ℂ) (τ : ℂ → Fin 3 → ℂ) (N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))
    (e : ℂ → Fin 3 → ℂ) : Prop where
  contDiffOn_turn : ContDiffOn ℝ ∞ N Ω
  contDiffOn_term : ContDiffOn ℝ ∞ W Ω
  contDiffOn_section : ContDiffOn ℝ ∞ e Ω
  turn_eq_zero_iff : ∀ s ∈ Ω, ∀ v, N s v = 0 ↔ ∃ c : ℂ, v = c • τ s
  turn_cube : ∀ s ∈ Ω, ∀ v, N s (N s (N s v)) = -N s v
  turn_term : ∀ s ∈ Ω, ∀ v, N s (N s (W s v)) = -W s v
  turn_section : ∀ s ∈ Ω, e s ≠ 0 ∧ N s (e s) = I • e s
  commute : ∀ s ∈ Ω, ∀ w : ℂ → Fin 3 → ℂ, DifferentiableAt ℝ w s → ∃ c : ℂ,
    antiDeriv (fun a => N a (w a)) s + W s (N s (w s)) =
      N s (antiDeriv w s + W s (w s)) + c • τ s

/-- The tangent of the hyperbola at `(s, -1 / s, 0)`. -/
def bandTangent (s : ℂ) : Fin 3 → ℂ := ![1, (s ^ 2)⁻¹, 0]

/-- A model of the band: outside of a disc the rotation turns `(-1, 1, 0)` to `(0, 0, 1)`. -/
def IsBandModel (N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (e : ℂ → Fin 3 → ℂ) : Prop :=
  IsTurnModel {s | s ≠ 0 ∧ -1 / 2 < s.im} bandTangent N W e ∧
    ∀ s : ℂ, s ≠ 0 → -1 / 2 < s.im → 1 / 2 ≤ ‖s - I‖ → N s ![-1, 1, 0] = ![0, 0, 1] ∧
      N s ![0, 0, 1] = ![1, -1, 0] ∧ W s = 0 ∧ e s = ![-1, 1, -I]

/-- The tangent of the conic at `(s + 1 / s, -i (s - 1 / s), 0)`. -/
def holeTangent (s : ℂ) : Fin 3 → ℂ := ![1 - (s ^ 2)⁻¹, -I * (1 + (s ^ 2)⁻¹), 0]

/-- A model of the hole: at its end the rotation turns a multiple of `(1, i, 0)` to `(0, 0, 1)`, and
on its boundary circle it turns the radius.  There the section `e` turns once. -/
def IsHoleModel (N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) (e : ℂ → Fin 3 → ℂ) : Prop :=
  IsTurnModel {s | 9 / 10 < ‖s‖} holeTangent N W e ∧
    (∀ s : ℂ, 4 ≤ ‖s‖ → let q : ℂ := 1 + √5 / s + (s ^ 2)⁻¹
      N s (q • ![1, I, 0]) = ![0, 0, 1] ∧ N s ![0, 0, 1] = -(q • ![1, I, 0]) ∧ W s = 0 ∧
        e s = q • ![1, I, 0] - I • ![0, 0, 1]) ∧
    ∀ s : ℂ, ‖s‖ = 1 → ∃ c : ℝ, 0 < c ∧ N s ![s.re, s.im, 0] = (c : ℂ) • ![0, 0, 1] ∧
      N s ![0, 0, 1] = -((c : ℂ)⁻¹ • ![(s.re : ℂ), (s.im : ℂ), 0]) ∧
        e s = s • (![(s.re : ℂ), (s.im : ℂ), 0] - (c * I) • ![0, 0, 1])

/-- **Splitting over a band.**  Over the half annulus `r < ρ ‖a‖`, `‖a‖ < ρ` let `w` solve the
equation with the term `t W`, up to tangent vectors, with real boundary values.  Then `w` is near a
section of the normal planes over the half disc at `a = 0` with a simple pole, and near such a
section over the half disc at `b = 0`, where `a b = -r`.  Both have the same residue `x`, and their
third coordinates differ at the node by `t x / √r`. -/
def SplitsBand (W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ → Fin 3 → ℂ,
    let A : Set ℂ := {a | 0 ≤ a.im ∧ r < ρ * ‖a‖ ∧ ‖a‖ < ρ}
    let φ : ℂ → ℂ := fun a => a * w a 1 - r / a * w a 0
    ContinuousOn w A →
    (∀ a ∈ A, 0 < a.im → DifferentiableAt ℝ w a ∧ ∃ c : ℂ,
      antiDeriv w a + (t / √r : ℂ) • W (a / √r) (w a) = c • bandTangent (a / √r)) →
    (∀ a ∈ A, a.im = 0 → (φ a).im = 0 ∧ (w a 2).im = 0) →
    ∃ (x : ℝ) (f g f' g' : ℂ → ℂ),
      (∀ h ∈ ({f, g, f', g'} : Set (ℂ → ℂ)), DifferentiableOn ℂ h (ball 0 ρ) ∧
        ∀ a ∈ ball (0 : ℂ) ρ, a.im = 0 → (h a).im = 0) ∧
      ((∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → φ a = 0 ∧ w a 2 = 0) → ∀ a ∈ A, φ a = 0 ∧ w a 2 = 0) ∧
      ∀ M : ℝ, (∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → ‖φ a / a‖ ≤ M ∧ ‖w a 2‖ ≤ M) →
        (∀ a ∈ A, 3 / 4 * ρ ≤ ‖r / a‖ → ‖φ a / (r / a)‖ ≤ M ∧ ‖w a 2‖ ≤ M) →
        (∀ a ∈ A, ρ / 2 ≤ ‖a‖ →
          ‖φ a / a - (x / a + f a)‖ ≤ C * √r * M ∧ ‖w a 2 - g a‖ ≤ C * √r * M) ∧
        (∀ a ∈ A, ∀ b, a * b = -r → ρ / 2 ≤ ‖b‖ →
          ‖φ a / b - (x / b + f' b)‖ ≤ C * √r * M ∧ ‖w a 2 - g' b‖ ≤ C * √r * M) ∧
        |(g 0).re - (g' 0).re - t / √r * x| ≤ C * t * M ∧ |x| ≤ C * M ∧
        ∀ a ∈ A, ‖φ a - x‖ ≤ C * (‖a‖ + r / ‖a‖) * M

/-- **Splitting over a hole.**  Over the annulus `√r ≤ ‖a‖ < ρ` let `w` solve the equation with the
term `t W`, up to tangent vectors, with real values on the boundary circle.  Then `w` is near a
section of the normal planes over the disc with a simple pole.  Its residue `x` is real, and the
imaginary part of its third coordinate at the node is `t x / √r`. -/
def SplitsHole (W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ → Fin 3 → ℂ,
    let A : Set ℂ := {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ}
    let φ : ℂ → ℂ := fun a => a * ((w a 0 - I * w a 1) / 2) + r / a * ((w a 0 + I * w a 1) / 2)
    ContinuousOn w A →
    (∀ a ∈ A, √r < ‖a‖ → DifferentiableAt ℝ w a ∧ ∃ c : ℂ,
      antiDeriv w a + (t / √r : ℂ) • W (a / √r) (w a) = c • holeTangent (a / √r)) →
    (∀ a ∈ A, ‖a‖ = √r → (φ a).im = 0 ∧ (w a 2).im = 0) →
    ∃ (x : ℝ) (f g : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 ρ) ∧ DifferentiableOn ℂ g (ball 0 ρ) ∧
      ((∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → φ a = 0 ∧ w a 2 = 0) → ∀ a ∈ A, φ a = 0 ∧ w a 2 = 0) ∧
      ∀ M : ℝ, (∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → ‖φ a / a‖ ≤ M ∧ ‖w a 2‖ ≤ M) →
        (∀ a ∈ A, ρ / 2 ≤ ‖a‖ →
          ‖φ a / a - (x / a + f a)‖ ≤ C * √r * M ∧ ‖w a 2 - g a‖ ≤ C * √r * M) ∧
        |(g 0).im - t / √r * x| ≤ C * t * M ∧ |x| ≤ C * M ∧ ∀ a ∈ A, ‖φ a - x‖ ≤ C * ‖a‖ * M

end BareCurves
