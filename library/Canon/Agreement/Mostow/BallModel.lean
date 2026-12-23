import Canon.Geometry.Hyperbolic.Model
import Canon.Geometry.Hyperbolic.PoincareBall.LimitSet

/-!
# The Poincaré ball model of the agreements

The metric, the distance and the isometry group of the Poincaré ball of curvature `-1` are
`PoincareBall.riemannianMetric`, `PoincareBall.hyperbolicDist` and `PoincareBall.isometryGroup` of
the library; the names of this file abbreviate them, reducibly, on the open unit ball
`Metric.ball 0 1` of `ℝⁿ`.
-/

noncomputable section

namespace RefAgreement.Mostow

/-- The metric of curvature `-1` of the Poincaré ball at the point `x`: the bilinear form
`(v, w) ↦ 4 ⟨v, w⟩ / (1 - |x|²)²` on `ℝⁿ`, the library's `PoincareBall.riemannianMetric`.

See more: standard textbooks
Convention: the Poincaré ball has curvature -1, so its metric carries the factor 4. -/
abbrev poincareMetric (n : ℕ) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PoincareBall.riemannianMetric n x

/-- The distance of curvature `-1` of two points of the Poincaré ball,
`arcosh (1 + 2 |u - v|² / ((1 - |u|²) (1 - |v|²)))`, the library's `PoincareBall.hyperbolicDist`.

See more: standard textbooks
Convention: the distance is given by its closed formula, in curvature -1. -/
abbrev poincareDist (n : ℕ) (u v : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  PoincareBall.hyperbolicDist u v

/-- The group of isometries of the Poincaré ball of `ℝⁿ`: the bijections of the open unit ball that
preserve the distance of curvature `-1`, the library's `PoincareBall.isometryGroup`.

See more: standard textbooks
Convention: isometries are bijections preserving the distance, orientation-reversing ones included. -/
abbrev poincareIsometryGroup (n : ℕ) :
    Subgroup (Equiv.Perm (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  PoincareBall.isometryGroup (EuclideanSpace ℝ (Fin n))

end RefAgreement.Mostow

end
