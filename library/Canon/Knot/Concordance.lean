/-
Smooth concordance of knots.
-/
import Canon.Knot.Basic

/-!
# Concordance of knots

Two knots in a manifold `M` (in the source, the three-sphere) are concordant when they cobound a
smoothly embedded annulus in `M × [0, 1]`, one knot at each end.  As for parametrized knots, the
annulus is described by a map of the plane that is periodic in its first variable.

## Main definitions

* `Knot.IsConcordance K₀ K₁ F`: the map `F : ℝ × ℝ → M × ℝ` is a concordance from `K₀` to `K₁`.
* `Knot.Concordant K₀ K₁`: the knots `K₀` and `K₁` are concordant.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `F : ℝ × ℝ → M × ℝ` is a concordance from the knot `K₀` to the knot `K₁`: a smooth
embedding of the cylinder `(ℝ / 2π) × ℝ` into `M × ℝ` whose part over `[0, 1]` is an annulus in
`M × [0, 1]` from `K₀` at height `0` to `K₁` at height `1`, continued below by the product
`K₀ × ℝ` and above by the product `K₁ × ℝ`.

* `F` is smooth and has period `2π` in its first variable.
* Below some positive value of `u` it is the product `(t, u) ↦ (K₀ t, u)`, and above some value
  of `u` smaller than `1` it is the product `(t, u) ↦ (K₁ t, u)`.
* For `0 < u < 1` the height of `F (t, u)`, its second component, lies strictly between `0`
  and `1`.
* `F` identifies two points only if they have the same second coordinate and first coordinates
  differing by a multiple of `2π`, and the differential of `F` is injective at every point. -/
def IsConcordance (K₀ K₁ : Link I M 1) (F : ℝ × ℝ → M × ℝ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F ∧
  (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧
  (∃ ε > 0, ∀ t u, u < ε → F (t, u) = (K₀ 0 t, u)) ∧
  (∃ ε > 0, ∀ t u, 1 - ε < u → F (t, u) = (K₁ 0 t, u)) ∧
  (∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∧
  (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
  (∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F p))

/-- Two knots `K₀` and `K₁` in a manifold `M` are (smoothly) concordant: there is a smoothly
embedded annulus in `M × [0, 1]` whose boundary circles are `K₀` in `M × {0}` and `K₁` in
`M × {1}`, with their parametrizations, and whose interior lies in `M × (0, 1)`.

See more: livingston-survey-knot-concordance p.2
Convention: both knots run in the direction of the circle factor, the source's boundary `K₀` and `-K₁`; the annulus is a product near its two ends, the collared form of a proper embedding; the ambient manifold is arbitrary, the source's being the 3-sphere. -/
def Concordant (K₀ K₁ : Link I M 1) : Prop :=
  ∃ F, IsConcordance K₀ K₁ F

end Knot
