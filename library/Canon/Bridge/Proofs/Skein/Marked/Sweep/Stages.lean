/-
The data which fix the stages of the sweep of an arc.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Setting
import Canon.Bridge.Proofs.Manifold.TubeDisc

/-!
# Stages of the sweep

An arc with a null knot is first slid along the wall until it rises over two marks, then swept
across the sweep disc.  The marks lie next to the ends of the arc on their edges.  The corner
curves are the two halves of the circle, flattened onto the axis above and below the marks.

## Main definitions

* `Skein.MarkedBridge.IsMarks`: two admissible marks on the wall curve.
* `Skein.MarkedBridge.IsCorner`: the corner curves and the parameter of the slid arc.
* `Skein.MarkedBridge.slideCurve`: the slid arc.
-/

noncomputable section

open Set Canon Canon.Skein Canon.Smoothing
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- The boundary edge, between marked points, of an end of the arc `i`. -/
def endEdge (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs) (b : Bool) :
    Set S.carrier :=
  connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
    ((α.endPoint (i, b)).proj.1 : S.carrier)

/-- Two marks `sA < sB` on the wall curve `P`.  Up to `sA` the depth `ρ` falls and the foot stays
on the edge of the last end; from `sB` on it rises and the foot stays on the edge of the first.
The heights of the feet are free of those of the other ends. -/
structure IsMarks (π : ℝ × ℝ → S.carrier) (α : Canon.Skein.StatedTangle S.punctured)
    (i : Fin α.numArcs) (a b : ℝ) (P : ℝ → ℝ × ℝ) (ρ : ℝ → ℝ) (sA sB : ℝ) : Prop where
  a_lt : a < sA
  lt : sA < sB
  lt_b : sB < b
  deriv_first : deriv P sA ≠ 0
  deriv_last : deriv P sB ≠ 0
  descend : ∀ u ≤ sA, deriv ρ u < 0
  ascend : ∀ u, sB ≤ u → 0 < deriv ρ u
  edge_first : ∀ u ≤ sA, (wallMap π 0 (P u)).1 ∈ endEdge α i true
  edge_last : ∀ u, sB ≤ u → (wallMap π 0 (P u)).1 ∈ endEdge α i false
  height_first : ∀ u ≤ sA, ∀ q : α.End, q.1 ≠ i →
    ((α.endPoint q).proj.1 : S.carrier) ∈ endEdge α i true → (P u).2 ≠ (α.endPoint q).proj.2
  height_last : ∀ u, sB ≤ u → ∀ q : α.End, q.1 ≠ i →
    ((α.endPoint q).proj.1 : S.carrier) ∈ endEdge α i false → (P u).2 ≠ (α.endPoint q).proj.2
  height_ne : endEdge α i true = endEdge α i false →
    ∀ u ≤ sA, ∀ v, sB ≤ v → (P u).2 ≠ (P v).2

/-- At the time `τ` the height is `y τ`, and `(±w τ, y τ)` are the points at radius `R τ` and
turns `tR τ`, `tL τ`.  The slid arc has then reached the time `ψ τ` of the arc: near the ends this
is its depth below the marks. -/
structure IsCorner (δ : ℝ) (χ ρ : ℝ → ℝ) (a b sA sB κ d : ℝ)
    (y w R tL tR ψ : ℝ → ℝ) : Prop where
  height_eq : ∀ τ, y τ = 1 + ρ sB / κ - (2 + (ρ sA + ρ sB) / κ) * τ
  contDiff_width : ContDiff ℝ ∞ w
  width_nonneg : ∀ τ, 0 ≤ w τ
  width_le : ∀ τ, |y τ| ≤ 1 → w τ ^ 2 + y τ ^ 2 ≤ 1
  width_eq_zero : ∀ τ, 1 ≤ |y τ| → w τ = 0
  contDiff_left : ContDiff ℝ ∞ tL
  polar_left : ∀ τ, R τ • turnPoint (tL τ) = ⟨-w τ, y τ⟩
  polar_right : ∀ τ, R τ • turnPoint (tR τ) = ⟨w τ, y τ⟩
  left_mem : ∀ τ, tL τ ∈ Icc (-3 / 4) (-1 / 4)
  right_mem : ∀ τ, tR τ ∈ Icc (-1 / 4) (1 / 4)
  top : ∀ τ, 1 ≤ y τ → tR τ = 1 / 4 ∧ tL τ = -3 / 4
  bottom : ∀ τ, y τ ≤ -1 → tR τ = -1 / 4 ∧ tL τ = -1 / 4
  mark : ∀ τ ∈ Icc (0 : ℝ) 1, R τ ≠ 1 → 2 / 3 ≤ R τ ∧
    ((|tR τ - 1 / 4| < d ∧ |tL τ + 3 / 4| < d ∧ ψ τ < δ) ∨
      (|tR τ + 1 / 4| < d ∧ |tL τ + 1 / 4| < d ∧ 1 - δ < ψ τ))
  contDiff_param : ContDiff ℝ ∞ ψ
  param_zero : ψ 0 = 0
  param_one : ψ 1 = 1
  deriv_param : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < deriv ψ τ
  first : ∀ τ ∈ Icc (0 : ℝ) 1, ψ τ < δ → sB ≤ χ (tL τ) + (1 - δ / 2) ∧
    ψ τ = ρ (χ (tL τ) + (1 - δ / 2)) + κ * (1 - R τ) ∧
    (3 * δ / 4 < ψ τ → b ≤ χ (tL τ) + (1 - δ / 2))
  last : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - δ < ψ τ → χ (tL τ) ≤ sA ∧
    1 - ψ τ = ρ (χ (tL τ)) + κ * (1 - R τ) ∧ (ψ τ < 1 - 3 * δ / 4 → χ (tL τ) ≤ a)
  middle : ∀ τ ∈ Icc (0 : ℝ) 1, ψ τ ∈ Icc δ (1 - δ) → R τ = 1 ∧ ψ τ = χ (tL τ)

/-- The arc slid along the wall until it rises over the marks. -/
def slideCurve (π : ℝ × ℝ → S.carrier) (α : Canon.Skein.StatedTangle S.punctured)
    (i : Fin α.numArcs) (δ : ℝ) (P : ℝ → ℝ × ℝ) (χ tL ψ : ℝ → ℝ) (τ : ℝ) : S.carrier × ℝ :=
  if ψ τ < δ then wallMap π (ψ τ / δ) (P (χ (tL τ) + (1 - δ / 2)))
  else if 1 - δ < ψ τ then wallMap π ((1 - ψ τ) / δ) (P (χ (tL τ)))
  else arcCurve α i (ψ τ)

end Skein.MarkedBridge
