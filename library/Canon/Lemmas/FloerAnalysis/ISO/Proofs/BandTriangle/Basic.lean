/-
Definitions and first lemmas: the triangle of three waves.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts

/-!
# The triangle of three waves: definitions and first lemmas
-/

open Set Metric Function HeegaardFloer HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Parameters and continuous arguments of the directions of three curves along the edges of a
triangle, with differences at the vertices between zero and a half turn. -/
structure IsEdgeTurns (φ : OpenPartialHomeomorph S ℂ) (Ψ : ℂ → S) (ca cb cc : Circle → S)
    (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ) : Prop where
  /-- The right edge. -/
  param_a : ∀ t ∈ Icc (-(π / 2)) (π / 2), ca (σa t) = Ψ (Complex.exp (t * Complex.I))
  /-- The upper left edge. -/
  param_c : ∀ t ∈ Icc (π / 2) π, cc (σc t) = Ψ (Complex.exp (t * Complex.I))
  /-- The lower left edge. -/
  param_b : ∀ t ∈ Icc π (3 * π / 2), cb (σb t) = Ψ (Complex.exp (t * Complex.I))
  /-- Continuity on the right edge. -/
  cont_a : ContinuousOn La (Icc (-(π / 2)) (π / 2))
  /-- Continuity on the upper left edge. -/
  cont_c : ContinuousOn Lc (Icc (π / 2) π)
  /-- Continuity on the lower left edge. -/
  cont_b : ContinuousOn Lb (Icc π (3 * π / 2))
  /-- The direction on the right edge. -/
  turn_a : ∀ t ∈ Icc (-(π / 2)) (π / 2),
    turn (chartVelocity φ ca (σa t)) = Complex.exp ((2 * La t : ℝ) * Complex.I)
  /-- The direction on the upper left edge. -/
  turn_c : ∀ t ∈ Icc (π / 2) π,
    turn (chartVelocity φ cc (σc t)) = Complex.exp ((2 * Lc t : ℝ) * Complex.I)
  /-- The direction on the lower left edge. -/
  turn_b : ∀ t ∈ Icc π (3 * π / 2),
    turn (chartVelocity φ cb (σb t)) = Complex.exp ((2 * Lb t : ℝ) * Complex.I)
  /-- The vertex of the first and second curve. -/
  vertex_x : Lb (3 * π / 2) - La (-(π / 2)) ∈ Ioo 0 π
  /-- The vertex of the second and third curve. -/
  vertex_y : Lc π - Lb π ∈ Ioo 0 π
  /-- The vertex of the first and third curve. -/
  vertex_v : Lc (π / 2) - La (π / 2) ∈ Ioo 0 π

end FloerAnalysis.Isotopy

end
