/-
Gradient-like vector fields of adapted Morse functions on two-dimensional bordisms.
-/
import Canon.Lemmas.Bordism.MorseFunction
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Gradient-like vector fields on two-dimensional bordisms

The vocabulary of the flow arguments in the proof that every two-dimensional oriented bordism is
built from discs, caps, pairs of pants and mapping cylinders.

## Main definitions

* `BordismB.stdField ε₁ ε₂`: the vector field `(ε₁ x, ε₂ y) / (2 (x² + y²))` of the plane, the
  gradient of the quadratic form `ε₁ x² + ε₂ y²` divided by the square of its length.
* `BordismB.IsGradientLike W f X`: the vector field `X` is smooth off the critical points of `f`,
  the derivative of `f` along `X` is `1` there, and `X` is the coordinate field of the collars
  near the two ends: it points into the bordism along the in-collar and out of it along the
  out-collar.
* `BordismB.IsMorseChart W f X χ p r ε₁ ε₂`: the chart `χ` around the critical point `p` carries
  `f` to `f p + ε₁ x² + ε₂ y²` on the disc of radius `r`, and `X` to `BordismB.stdField ε₁ ε₂`.
* `BordismB.FlowsTo W f X τ x x'`: the point `x'` is reached from `x` in time `τ ≥ 0` along an
  integral curve of `X` that avoids the critical points of `f`.
* `BordismB.chartSlab f χ p η ζ`: the part of the domain of a Morse chart between the levels
  `f p - η` and `f p + η` on which the product of the two coordinates is less than `ζ`.
* `BordismB.IsElementary W f X χ p a b r ε₁ ε₂ t`: the critical point `p`, with its Morse chart,
  is the only critical point of the adapted Morse function `f` at or below the level `t`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The gradient of the quadratic form `ε₁ x² + ε₂ y²` on the plane, divided by the square of
its length (for `ε₁, ε₂ = ± 1`): the vector `(ε₁ x, ε₂ y) / (2 (x² + y²))` at the point
`x + i y`.  Along its integral curves the quadratic form increases at unit speed. -/
def stdField (ε₁ ε₂ : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * ‖z‖ ^ 2) : ℝ) • ((ε₁ * z.re : ℝ) + (ε₂ * z.im : ℝ) * Complex.I)

/-- A gradient-like vector field of the function `f` on the bordism `W`, normalised and adapted
to the collars: `X` is smooth off the critical points of `f`, the derivative of `f` along `X`
is `1` there, and near the two ends `X` is the coordinate field of the collar, pointing into the
bordism along the in-collar and out of it along the out-collar. -/
structure IsGradientLike (W : BordismB M N) (f : W.carrier → ℝ)
    (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x) : Prop where
  /-- The field is smooth off the critical points of the function. -/
  contMDiffOn : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 2) W.carrier)) (criticalSet W f)ᶜ
  /-- The derivative of the function along the field is one off the critical points. -/
  mfderiv_apply : ∀ x, x ∉ criticalSet W f → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x (X x) = 1
  /-- Near the incoming end the field is the image of the unit field of the half-line under the
  in-collar. -/
  inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    X (W.inCollar p) = mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.inCollar p
      ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) p)
  /-- Near the outgoing end the field is the opposite of the image of the unit field of the
  half-line under the out-collar. -/
  outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    X (W.outCollar p) = -mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar p
      ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 1)) p)

/-- A Morse chart of the function `f` and the field `X` around the critical point `p`: an
orientation-preserving chart `χ` of the bordism `W`, defined on interior points, with values in
the disc of radius `r` of the plane, `χ p = 0`, in which `f` is `f p + ε₁ x² + ε₂ y²` with
signs `ε₁ ≤ ε₂`, and `X` is the field `BordismB.stdField ε₁ ε₂` off the centre. -/
structure IsMorseChart (W : BordismB M N) (f : W.carrier → ℝ)
    (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x) (χ : OpenPartialHomeomorph W.carrier ℂ)
    (p : W.carrier) (r ε₁ ε₂ : ℝ) : Prop where
  /-- The critical point lies in the domain of the chart. -/
  mem_source : p ∈ χ.source
  /-- The chart sends the critical point to the origin. -/
  apply_eq : χ p = 0
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The image of the chart is the open disc of radius `r`. -/
  target_eq : χ.target = Metric.ball (0 : ℂ) r
  /-- The domain of the chart consists of interior points. -/
  not_mem_boundary : ∀ x ∈ χ.source, x ∉ (𝓡∂ 2).boundary W.carrier
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ χ.source
  /-- The inverse of the chart is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target
  /-- The first sign is `1` or `-1`. -/
  sign₁ : ε₁ = 1 ∨ ε₁ = -1
  /-- The second sign is `1` or `-1`. -/
  sign₂ : ε₂ = 1 ∨ ε₂ = -1
  /-- The signs are ordered. -/
  le : ε₁ ≤ ε₂
  /-- In the chart the function is the quadratic form, up to its critical value. -/
  apply_symm : ∀ z ∈ χ.target, f (χ.symm z) = f p + ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2
  /-- The chart preserves orientation, the plane having its standard orientation. -/
  preservesAt : ∀ x ∈ χ.source, W.orientation.PreservesAt PlanarDomain.planeOrientation χ x
  /-- In the chart the field is the standard field of the quadratic form, off the centre. -/
  field_eq : ∀ z ∈ χ.target, z ≠ 0 → X (χ.symm z) = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm z
    (stdField ε₁ ε₂ z : TangentSpace 𝓘(ℝ, ℂ) z)

/-- The point `x'` is reached from the point `x` in time `τ ≥ 0` along the field `X`: there is
an integral curve of `X` on `[0, τ]` from `x` to `x'` which avoids the critical points of
`f`. -/
def FlowsTo (W : BordismB M N) (f : W.carrier → ℝ) (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x)
    (τ : ℝ) (x x' : W.carrier) : Prop :=
  0 ≤ τ ∧ ∃ γ : ℝ → W.carrier, γ 0 = x ∧ γ τ = x' ∧ IsMIntegralCurveOn γ X (Icc 0 τ) ∧
    ∀ s ∈ Icc 0 τ, γ s ∉ criticalSet W f

/-- The slab of a Morse chart: the points of the domain of the chart `χ` around `p` at which
the function differs from its critical value `f p` by at most `η` and the product of the two
coordinates of the chart is less than `ζ` in absolute value.  For a saddle it is a neighbourhood
of the two axes of the chart between the levels `f p - η` and `f p + η`, bounded on its sides by
flow lines of the standard field. -/
def chartSlab {W : BordismB M N} (f : W.carrier → ℝ) (χ : OpenPartialHomeomorph W.carrier ℂ)
    (p : W.carrier) (η ζ : ℝ) : Set W.carrier :=
  {x | x ∈ χ.source ∧ |f x - f p| ≤ η ∧ |(χ x).re * (χ x).im| < ζ}

/-- An elementary Morse datum below the level `t`: an adapted Morse function `f` on `W` with
values in `[a, b]`, a gradient-like field `X` and a Morse chart `χ` of radius `r` and signs
`ε₁, ε₂` around a critical point `p`, which is the only critical point of `f` at or below the
level `t ≤ b`. -/
structure IsElementary (W : BordismB M N) (f : W.carrier → ℝ)
    (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x) (χ : OpenPartialHomeomorph W.carrier ℂ)
    (p : W.carrier) (a b r ε₁ ε₂ t : ℝ) : Prop where
  /-- The function is an adapted Morse function. -/
  isMorseOn : IsMorseOn W f a b
  /-- The field is gradient-like. -/
  isGradientLike : IsGradientLike W f X
  /-- The chart is a Morse chart around the point. -/
  isMorseChart : IsMorseChart W f X χ p r ε₁ ε₂
  /-- The point is critical. -/
  mem_criticalSet : p ∈ criticalSet W f
  /-- The critical value is below the level. -/
  lt : f p < t
  /-- The level is at most the top value. -/
  le : t ≤ b
  /-- There is no other critical point at or below the level. -/
  eq_of_le : ∀ x ∈ criticalSet W f, f x ≤ t → x = p

end BordismB
