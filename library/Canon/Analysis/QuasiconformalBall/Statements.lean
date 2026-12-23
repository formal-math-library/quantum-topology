/-
Quasiconformal homeomorphisms of a ball and their boundary maps: statements.
-/
import Canon.Topology.MetricSpace.LinearDilatation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Boundary values of quasiconformal homeomorphisms of balls

Balls and spheres are subspaces of Euclidean space with the restricted distance.
-/

open MeasureTheory Metric

namespace Quasiconformal

/-- The boundary homeomorphism.  In every dimension, a quasiconformal homeomorphism of an open
ball of positive radius onto itself extends to a homeomorphism of the closed ball onto itself.

Catalogue: qt-thm-w-ref-add-boundaryhomeomorphism -/
theorem exists_homeomorph_closedBall_extension (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : 0 < r) (φ : ball c r ≃ₜ ball c r) (hφ : IsQuasiconformal φ) :
    ∃ Φ : closedBall c r ≃ₜ closedBall c r, ∀ x : ball c r,
      (Φ ⟨x, ball_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = φ x :=
  sorry

/-- The boundary map is quasiconformal.  For `n ≥ 2` and a real number `K` there is a real number
`K'` such that, for every centre and positive radius, if a homeomorphism of the closed ball
restricts to `φ` on the open ball and to `ψ` on the sphere, and `φ` is `K`-quasiconformal for
Lebesgue measure, then `ψ` is quasiconformal, and `K'`-quasiconformal for the Hausdorff measure
of dimension `n - 1` on the sphere.

Catalogue: qt-thm-w-ref-add-boundaryquasiconformal -/
theorem exists_forall_boundary_isQuasiconformalWith (n : ℕ) (hn : 2 ≤ n) (K : ℝ) :
    ∃ K' : ℝ, ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (φ : ball c r ≃ₜ ball c r) (Φ : closedBall c r ≃ₜ closedBall c r)
        (ψ : sphere c r ≃ₜ sphere c r),
        (∀ x : ball c r,
          (Φ ⟨x, ball_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = φ x) →
        (∀ x : sphere c r,
          (Φ ⟨x, sphere_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin n)) = ψ x) →
        IsQuasiconformalWith φ K
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) →
        IsQuasiconformal ψ ∧
          IsQuasiconformalWith ψ K' (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)) :=
  sorry

end Quasiconformal
