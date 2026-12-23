/-
Charts of balls that hold or miss the coupons of a graph.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Gluing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGraph

/-!
# Charts of balls beside a graph

A positive chart of a ball with each coupon of a graph inside it or off it.

## Main definitions

* `DGGPR.SphereSum.IsBallChart`: a chart in whose ball of radius four each coupon lies or not.
-/

noncomputable section

open Set Function Metric Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A positive chart of a ball that holds each coupon of the graph `T` in its interior or
misses it. -/
structure IsBallChart {Y : Canon.ClosedOrientedManifold 3}
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Y.carrier) (φ : E3 → Y.carrier) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ
  /-- It is injective. -/
  injective : Injective φ
  /-- It keeps orientation. -/
  positive : IsOrientationPreserving (standardOrientation 3) Y.orientation φ
  /-- No coupon meets the boundary of the ball. -/
  coupons : ∀ q, T.1.coupon q '' Icc 0 1 ⊆ φ '' ball 0 4 ∨
    Disjoint (T.1.coupon q '' Icc 0 1) (φ '' closedBall 0 4)

end DGGPR.SphereSum

end
