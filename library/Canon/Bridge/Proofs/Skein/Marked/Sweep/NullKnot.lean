/-
Knots made of an arc and a curve low in a collar, spanned by a disc.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Setting
import Canon.Bridge.Proofs.Manifold.TubeDisc

/-!
# Null knots of an arc

A straightened arc and a curve over the wall which runs low in the collar close up to a knot.  A
null knot of the arc is such a knot with a disc in the complement of the other components and of
the segments that join the low curve to the wall.

## Main definitions

* `Skein.MarkedBridge.IsNullKnot`.
-/

noncomputable section

open Set Function Metric Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- On `[δ / 2, 1 - δ / 2]` the knot `g` runs along the arc `i`, and on `[1 - δ / 2, 1]` over the
wall curve `P` at the depth `ρ / δ`, which first descends and finally ascends.  The disc `G`
spans it off the rest, and leaves it straight upwards over the inside of `(a, b)`. -/
structure IsNullKnot (π : ℝ × ℝ → S.carrier) (α : Canon.Skein.StatedTangle S.punctured)
    (i : Fin α.numArcs) (δ : ℝ) (x : α.End → ℝ × ℝ) (a b : ℝ) (P : ℝ → ℝ × ℝ) (ρ : ℝ → ℝ)
    (g : ℝ → S.carrier × ℝ) (G : ℂ → S.carrier × ℝ) : Prop where
  lt_a : 1 - δ / 2 < a
  a_lt_b : a < b
  b_lt : b < 1
  contDiff_wall : ContDiff ℝ ∞ P
  wall_of_le : ∀ u ≤ a, P u = x (i, true)
  wall_of_ge : ∃ k : ℤ, ∀ u, b ≤ u → P u = x (i, false) + ((k : ℝ), 0)
  wall_injective : ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, ∀ k : ℤ, P u = P u' + ((k : ℝ), 0) → u = u'
  wall_height : ∀ u, (P u).2 ∈ Ioo (0 : ℝ) 1
  wall_avoid : ∀ u, ∀ p ∈ collarEnds π α, p.1 ≠ i → ∀ k : ℤ, P u ≠ x p + ((k : ℝ), 0)
  contDiff_depth : ContDiff ℝ ∞ ρ
  depth_of_le : ∀ u ≤ a, ρ u = 1 - u
  depth_of_ge : ∀ u, b ≤ u → ρ u = u - (1 - δ / 2)
  depth_mem : ∀ u ∈ Icc (1 - δ / 2) 1, ρ u ∈ Ioc 0 (δ / 2)
  first_bit : ∃ e > 0, ∀ u ∈ Ioo a (a + e), deriv P u ≠ 0 ∧ deriv ρ u < 0
  last_bit : ∃ e > 0, ∀ u ∈ Ioo (b - e) b, deriv P u ≠ 0 ∧ 0 < deriv ρ u
  contMDiff : ContMDiff 𝓘(ℝ) thickeningModel ∞ g
  periodic : Periodic g (1 - δ / 2)
  injective : ∀ u u', g u = g u' → ∃ k : ℤ, u = u' + k * (1 - δ / 2)
  immersed : ∀ u, Injective (mfderiv 𝓘(ℝ) thickeningModel g u)
  eq_arc : ∀ u ∈ Icc (δ / 2) (1 - δ / 2), g u = arcCurve α i u
  eq_wall : ∀ u ∈ Icc (1 - δ / 2) 1, g u = wallMap π (ρ u / δ) (P u)
  continuousOn : ContinuousOn G (closedBall 0 1)
  rim : ∀ t, G (Canon.Smoothing.turnPoint t) = g (δ / 2 + (1 - δ / 2) * t)
  off_knot : ∀ z ∈ ball (0 : ℂ) 1, G z ∉ range g
  off : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∉ otherSet α i
  off_segment : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ u ∈ Icc a b, ∀ r ∈ Ico 0 (ρ u),
    G z ≠ wallMap π (r / δ) (P u)
  interior : ∀ z ∈ closedBall (0 : ℂ) 1, (𝓡∂ 2).IsInteriorPoint (G z).1
  straight : ∀ uA uB : ℝ, a < uA → uA ≤ uB → uB < b → ∃ c > 0, ∃ d > 0,
    ∀ u ∈ Icc uA uB, ∀ r ∈ Icc (1 - d) 1,
      G (r • Canon.Smoothing.turnPoint ((u - δ / 2) / (1 - δ / 2))) =
        wallMap π ((ρ u + c * (1 - r)) / δ) (P u)

end Skein.MarkedBridge
