/-
Local models of framed curves of a marked surface in a vertical chart.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Skein.Algebra
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Columns
import Canon.Bridge.Proofs.Skein.Marked.Setting

/-!
# Local models of framed curves in vertical charts

A vertical chart is a positive embedding of space in `F × ℝ` which keeps the vertical direction.

## Main definitions and results

* `Skein.MarkedBridge.IsVerticalChart`: the charts.
* `Skein.MarkedBridge.columnChart`: the chart of a column of the punctured surface.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open Canon Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A positive embedding of space in the thickened surface which carries the vertical to positive
multiples of the vertical. -/
def IsVerticalChart (o : Manifold.Orientation (𝓡∂ 2) F) (Φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) :
    Prop :=
  IsPositiveEmbedding (thickenedOrientation o).toOther Φ ∧
    ∀ p, ∃ d > (0 : ℝ), (mfderiv (𝓡 3) thickeningModel Φ p vertical : Vec3) = (0, d)

/-- The framed points of a system of curves. -/
def MarkedCurves.support {B : Set F} (T : MarkedCurves F B) : Set (FramedPoint F) :=
  (⋃ i, range (T.loop i)) ∪ ⋃ i, T.arc i '' Icc 0 1

/-- The vertical chart of a column over an open subset: heights are squeezed into the column and
then spread over the line by the inverse of the sigmoid. -/
def columnChart {U : TopologicalSpace.Opens F} (ψ : EuclideanSpace ℝ (Fin 2) → U) (c r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  ((ψ (planePoint p) : F),
    Real.log ((c + r * StatedClosed.squeeze (p 2)) / (1 - (c + r * StatedClosed.squeeze (p 2)))))

end Skein.MarkedBridge
