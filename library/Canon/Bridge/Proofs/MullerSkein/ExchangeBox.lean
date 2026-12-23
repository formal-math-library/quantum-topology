import Canon.Bridge.Proofs.MullerSkein.LiftHeight
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.Wall.StrandParam
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Skein.Stated

/-!
# A box at two ends of a link over one marked point

For two ends at one marked point, an oriented half-disc chart at that point in which the two
curves leave along the lines `y = -x` and `y = x`, over which the first coordinate is nearly
linear, and in which all other points of the link have heights far from those of the two ends.

## Main definitions

* `Canon.MarkedSurface.ExchangeBox L h a b`: the chart with the two windows.
* `Canon.MarkedSurface.BoxPicture`: two ribbons over graphs `y = x G x` in the box.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A chart at two ends `a`, `b` of a link over one marked point, for the heights `h`: the curves
are the lines of slope `-1` and `1` over the windows, and every other point over the box has a
height of absolute value at least `5`, those of the windows at most `2`. -/
structure ExchangeBox (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (a b : L.ends) where
  /-- The chart. -/
  chart : EuclideanHalfSpace 2 → S.carrier
  contMDiff_chart : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ chart
  preserves_chart : _root_.Skein.halfPlaneOrientation.Preserves
    (_root_.Manifold.Orientation.ofOther S.orientation) chart
  injective_chart : Function.Injective chart
  mem_boundary_iff : ∀ x, chart x ∈ (𝓡∂ 2).boundary S.carrier ↔ x.1 0 = 0
  /-- The length of the window at the end `a` (`false`) and at the end `b` (`true`). -/
  len : Bool → ℝ
  len_mem : ∀ k, len k ∈ Ioc (0 : ℝ) (1 / 3)
  /-- The first coordinate over the window. -/
  reach : Bool → ℝ → ℝ
  contDiffOn_reach : ∀ k, ContDiffOn ℝ ∞ (reach k) (Icc 0 (len k))
  reach_zero : ∀ k, reach k 0 = 0
  reach_len : ∀ k, reach k (len k) = 4
  derivWithin_reach : ∀ k, ∀ τ ∈ Icc 0 (len k),
    18 / 5 ≤ len k * derivWithin (reach k) (Icc 0 (len k)) τ
  curve_eq : ∀ k, ∀ τ ∈ Icc 0 (len k),
    L.curve (cond k b a).1.1 (_root_.Skein.KRel.fromEnd (cond k b a).1.2 τ) =
      chart (_root_.Skein.HalfPlaneBand.pt (reach k τ) (cond k (1 : ℝ) (-1) * reach k τ))
  height_window : ∀ k, ∀ τ ∈ Icc 0 (len k),
    |h (cond k b a).1.1 (_root_.Skein.KRel.fromEnd (cond k b a).1.2 τ)| ≤ 2
  height_other : ∀ i, ∀ t ∈ paramDomain (L.isArc i),
    L.curve i t ∈ chart '' {x | x.1 0 ≤ 4 ∧ |x.1 1| ≤ 8} →
    (∃ k, i = (cond k b a).1.1 ∧
      ∃ τ ∈ Icc 0 (len k), t = _root_.Skein.KRel.fromEnd (cond k b a).1.2 τ) ∨ 5 ≤ |h i t|

/-- Two ribbons in the box over the graphs `y = x G x`, at the heights `Z x` in the unit of a
quarter of the width: the lines of slope `∓ 1` at height `0` for `x ≥ 29 / 10`, and where the
graphs meet the heights are more than a width apart. -/
structure BoxPicture where
  /-- The slopes. -/
  slope : Bool → ℝ → ℝ
  /-- The heights. -/
  height : Bool → ℝ → ℝ
  contDiff_slope : ∀ k, ContDiff ℝ ∞ (slope k)
  contDiff_height : ∀ k, ContDiff ℝ ∞ (height k)
  slope_far : ∀ k, ∀ x : ℝ, 29 / 10 ≤ x → slope k x = cond k (1 : ℝ) (-1)
  height_far : ∀ k, ∀ x : ℝ, 29 / 10 ≤ x → height k x = 0
  abs_slope_le : ∀ k x, |slope k x| ≤ 3 / 2
  abs_height_le : ∀ k x, |height k x| ≤ 2
  separated : ∀ x ∈ Icc (0 : ℝ) 4, x = 0 ∨ slope false x = slope true x →
    1 / 2 < |height false x - height true x|

/-- The two ribbons of a picture over `x ≤ 3`, in the thickened half-plane. -/
def BoxPicture.ribbons (P : BoxPicture) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | p.1.1 0 ≤ 3 ∧
    ∃ k, p.1.1 1 = p.1.1 0 * P.slope k (p.1.1 0) ∧ |p.2 - P.height k (p.1.1 0)| ≤ 1 / 4}

end Canon.MarkedSurface

end
