/-
Elliptic uniformly degenerate operators of first order.
-/
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Canon.Gauge.NahmPole.Chart

/-!
# Elliptic uniformly degenerate operators

On a manifold with boundary, in a chart with normal coordinate `y`, a uniformly degenerate
operator of first order sends a vector-valued function `u` to `∑ aᵘ (y ∂ᵤ u) + b u`, with
coefficients that extend to `y = 0`.  It is elliptic when the symbol `∑ ξᵤ aᵘ` is invertible for
`ξ ≠ 0`, also at `y = 0`.

## Main definition

* `KapustinWitten.IsEllipticUniformlyDegenerateOn φ L`: this property of the operator `L` in the
  chart `φ`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the chart `φ` of a four-manifold with boundary, with normal coordinate `y`, the operator
`L` from functions with values in `V` to functions with values in `F` is an **elliptic uniformly
degenerate differential operator** of first order.  By default its term of order zero need only be
continuous at `y = 0`, because the operator `y L` at a solution need not have smooth coefficients,
by `KapustinWitten.exists_isNahmPole_not_smooth`: for every compact simple group and principal
triple there is a solution with this Nahm pole, on a compact manifold, at which `y L` has in no
gauge and in no chart at the boundary coefficients even of class `C²`.  In a suitable gauge they are
polyhomogeneous, at every solution, by `KapustinWitten.exists_gauge_polyhomogeneous_coefficients`.

Convention: coefficients smooth up to `y = 0` are the case `k = ∞`; by default `k = 0`, as at a solution with a Nahm pole `b` need only be continuous there; one chart, on a manifold asked in every chart; first order, dimension four; `L` is not looked at where `y = 0`; symbol without the factor `-i`. 

In full: at the points with `y > 0` the operator sends a differentiable `u` to
`∑ aᵘ (y ∂ᵤ u) + b u`, where the `aᵘ` are smooth on the whole chart, up to `y = 0`, and `b` is
smooth where `y > 0` and of class `C^k` up to `y = 0`; and at every point of the chart, those with
`y = 0` included, the symbol `∑ ξᵤ aᵘ` with `ξ ≠ 0` is an invertible map from `V` to `F`.  An
operator which has this form in one chart has it in every smooth chart inside it:
`KapustinWitten.UniformlyDegenerateSanity.isElliptic_change`.
The class `C^k` of `b` is that of the solution: for the linearisation `L` of the Kapustin–Witten
equations at `(A, Φ)` the coefficients of `y L` are of class `C^k` up to `y = 0`, or smooth there,
exactly when `y A` and `y Φ` are, by `KapustinWitten.isEllipticUniformlyDegenerate_iff_contDiffOn`.
On a compact manifold there are always fields with the same pole at which `y L` has smooth
coefficients up to `y = 0`. It has the same indicial roots and elliptic weights there, and the two
operators differ by a compact one on every weighted space, so that both are Fredholm or neither is,
by `KapustinWitten.exists_smooth_comparison_isFredholm`. Along a link the same holds on the doubly
weighted spaces, by `KapustinWitten.exists_smooth_comparison_isFredholm_of_isKnotPole`.

This is the definition of the source: an operator that is given, where `0 < y`, by square matrices
smooth up to `y = 0` is elliptic uniformly degenerate with smooth coefficients exactly when the
matrix polynomial `∑ A_μ (-i k_μ)` is invertible for all `k ≠ 0`, at the points with `y = 0` too, by
`KapustinWitten.isEllipticUniformlyDegenerateOn_iff_isUnit`.

See more: mazzeo-witten-nahm-pole-boundary p.37 -/
def IsEllipticUniformlyDegenerateOn (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (L : (Coord → V) → Coord → F) (k : ℕ∞ω := 0) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧
  ∃ (a : Fin 4 → Coord → V →L[ℝ] F) (b : Coord → V →L[ℝ] F),
    (∀ μ, ContDiffOn ℝ ∞ (a μ) (domain φ)) ∧ ContDiffOn ℝ k b (domain φ) ∧
    ContDiffOn ℝ ∞ b (domain φ ∩ {z | 0 < z 3}) ∧
    (∀ u : Coord → V, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      L u z = ∑ μ, a μ z (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b z (u z)) ∧
    ∀ z ∈ domain φ, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective fun p => ∑ μ, ξ μ • a μ z p

end KapustinWitten

end
