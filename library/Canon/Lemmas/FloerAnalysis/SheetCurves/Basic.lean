/-
Holomorphic curves in the product of the plane with a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.Analytic.Order

/-!
# Curves over a part of the plane

A holomorphic curve in the product of the plane with a Riemann surface is near each point the set of
zeros of a holomorphic function of two variables. It is given by the orders of these zeros along the
surface. The order is infinite on a component of the curve that is a copy of the surface.

## Main definition

* `FloerAnalysis.IsSheetCurveAt N q`: near `q` the function `N` gives the orders of such a curve.
-/

open Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Near the point `q` of the product of the plane with the surface `S` there is a holomorphic
function, not zero everywhere, whose orders along the surface are the numbers `N σ p`. -/
def IsSheetCurveAt (N : ℂ → S → ℕ∞) (q : ℂ × S) : Prop :=
  ∃ κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, q.2 ∈ κ.source ∧ ∃ f : ℂ × ℂ → ℂ,
    AnalyticAt ℂ f (q.1, κ q.2) ∧ (∃ᶠ x in 𝓝 (q.1, κ q.2), f x ≠ 0) ∧
      ∀ᶠ x in 𝓝 (q.1, κ q.2), N x.1 (κ.symm x.2) = analyticOrderAt (fun w => f (x.1, w)) x.2

end FloerAnalysis
