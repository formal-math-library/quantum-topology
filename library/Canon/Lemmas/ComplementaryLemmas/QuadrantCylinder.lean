import Canon.Lemmas.ComplementaryLemmas.QuadrantModels
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Sphere

/-!
# Products with a circle and with the interval, with charts in quadrants

The sphere and the interval `[0, 1]`, with their usual smooth structures and orientations, have
charts in quadrants (`ComplementaryLemmas.OverQuadrant`).  For a manifold `D` of dimension `4` with
boundary, such as the closed ball, so have the product `D × S¹` and the cylinder `D × S¹ × [0, 1]`
over it, a manifold with corners of dimension `6`.

## Main definitions and results

* `ComplementaryLemmas.QuadrantSphere n`, `ComplementaryLemmas.QuadrantInterval`: the sphere and the interval.
* `ComplementaryLemmas.CircleProduct D`, `ComplementaryLemmas.CircleCylinder D`: the manifolds `D × S¹` and
  `D × S¹ × [0, 1]`.
* `ComplementaryLemmas.CircleCylinder.mk_mem_boundary_iff`: the boundary of the cylinder.
* `ComplementaryLemmas.CircleCylinder.orientation`: the orientation of the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module

noncomputable section

namespace ComplementaryLemmas

/-- The unit sphere of `ℝⁿ⁺¹`, with charts in the quadrant of dimension `n`. -/
abbrev QuadrantSphere (n : ℕ) [NeZero n] : Type :=
  OverQuadrant n (OverHalfSpace n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- The interval `[0, 1]`, with charts in the half-line. -/
abbrev QuadrantInterval : Type :=
  OverQuadrant 1 (Icc (0 : ℝ) 1)

/-- The boundary of the interval is `{0, 1}`. -/
theorem mk_mem_boundary_interval_iff (t : Icc (0 : ℝ) 1) :
    OverQuadrant.mk 1 t ∈ (modelWithCornersEuclideanQuadrant 1).boundary QuadrantInterval ↔
      t = 0 ∨ t = 1 := by
  rw [OverQuadrant.mk_mem_boundary_iff, boundary_Icc]
  rfl

variable (D : Type) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 4) D]

/-! ### The product with the circle -/

/-- The manifold `D × S¹`, with charts in the quadrant of dimension `5`. -/
def CircleProduct : Type :=
  QuadrantProduct 4 1 (OverQuadrant 4 D) (QuadrantSphere 1)

namespace CircleProduct

instance : TopologicalSpace (CircleProduct D) :=
  inferInstanceAs (TopologicalSpace (QuadrantProduct 4 1 (OverQuadrant 4 D) (QuadrantSphere 1)))

instance : ChartedSpace (EuclideanQuadrant 5) (CircleProduct D) :=
  inferInstanceAs (ChartedSpace (EuclideanQuadrant (4 + 1))
    (QuadrantProduct 4 1 (OverQuadrant 4 D) (QuadrantSphere 1)))

instance [IsManifold (𝓡∂ 4) ∞ D] :
    IsManifold (modelWithCornersEuclideanQuadrant 5) ∞ (CircleProduct D) :=
  inferInstanceAs (IsManifold (modelWithCornersEuclideanQuadrant (4 + 1)) ∞
    (QuadrantProduct 4 1 (OverQuadrant 4 D) (QuadrantSphere 1)))

instance [CompactSpace D] : CompactSpace (CircleProduct D) :=
  inferInstanceAs (CompactSpace (QuadrantProduct 4 1 (OverQuadrant 4 D) (QuadrantSphere 1)))

instance [T2Space D] : T2Space (CircleProduct D) :=
  inferInstanceAs (T2Space (QuadrantProduct 4 1 (OverQuadrant 4 D) (QuadrantSphere 1)))

variable {D}

/-- The point `(x, s)` of `D × S¹`. -/
def mk (x : D) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : CircleProduct D :=
  QuadrantProduct.mk 4 1 (OverQuadrant.mk 4 x) (OverQuadrant.mk 1 (ModelChange.equiv _ _ _ s))

/-- The boundary of `D × S¹` is `∂D × S¹`. -/
theorem mk_mem_boundary_iff [IsManifold (𝓡∂ 4) ∞ D] (x : D)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    mk x s ∈ (modelWithCornersEuclideanQuadrant 5).boundary (CircleProduct D) ↔
      x ∈ (𝓡∂ 4).boundary D := by
  refine (QuadrantProduct.mk_mem_boundary_iff 4 1 _ _).trans ?_
  rw [OverQuadrant.mk_mem_boundary_iff,
    ModelWithCorners.Boundaryless.boundary_eq_empty (M := QuadrantSphere 1)]
  simp

/-- The orientation of `D × S¹`, first factor first. -/
def orientation [IsManifold (𝓡∂ 4) ∞ D] (o : Manifold.Orientation (𝓡∂ 4) D) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant 5) (CircleProduct D) :=
  QuadrantProduct.orientation (OverQuadrant.orientation 4 o)
    (OverQuadrant.orientation 1 (OverHalfSpace.orientation 1 (sphereOrientation 1)))

end CircleProduct

/-! ### The cylinder -/

/-- The manifold `D × S¹ × [0, 1]`, with charts in the quadrant of dimension `6`. -/
def CircleCylinder : Type :=
  QuadrantProduct 5 1 (CircleProduct D) QuadrantInterval

namespace CircleCylinder

instance : TopologicalSpace (CircleCylinder D) :=
  inferInstanceAs (TopologicalSpace (QuadrantProduct 5 1 (CircleProduct D) QuadrantInterval))

instance : ChartedSpace (EuclideanQuadrant 6) (CircleCylinder D) :=
  inferInstanceAs (ChartedSpace (EuclideanQuadrant (5 + 1))
    (QuadrantProduct 5 1 (CircleProduct D) QuadrantInterval))

instance [IsManifold (𝓡∂ 4) ∞ D] :
    IsManifold (modelWithCornersEuclideanQuadrant 6) ∞ (CircleCylinder D) :=
  inferInstanceAs (IsManifold (modelWithCornersEuclideanQuadrant (5 + 1)) ∞
    (QuadrantProduct 5 1 (CircleProduct D) QuadrantInterval))

instance [CompactSpace D] : CompactSpace (CircleCylinder D) :=
  inferInstanceAs (CompactSpace (QuadrantProduct 5 1 (CircleProduct D) QuadrantInterval))

instance [T2Space D] : T2Space (CircleCylinder D) :=
  inferInstanceAs (T2Space (QuadrantProduct 5 1 (CircleProduct D) QuadrantInterval))

variable {D}

/-- The point `(p, t)` of `D × S¹ × [0, 1]`. -/
def mk (p : CircleProduct D) (t : Icc (0 : ℝ) 1) : CircleCylinder D :=
  QuadrantProduct.mk 5 1 p (OverQuadrant.mk 1 t)

/-- The boundary of `D × S¹ × [0, 1]` consists of `∂D × S¹ × [0, 1]` and the two ends. -/
theorem mk_mem_boundary_iff [IsManifold (𝓡∂ 4) ∞ D] (x : D)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : Icc (0 : ℝ) 1) :
    mk (CircleProduct.mk x s) t ∈
        (modelWithCornersEuclideanQuadrant 6).boundary (CircleCylinder D) ↔
      x ∈ (𝓡∂ 4).boundary D ∨ t = 0 ∨ t = 1 := by
  refine (QuadrantProduct.mk_mem_boundary_iff 5 1 _ _).trans ?_
  rw [CircleProduct.mk_mem_boundary_iff, mk_mem_boundary_interval_iff]

/-- The orientation of `D × S¹ × [0, 1]`, the manifold `D` first and the interval last. -/
def orientation [IsManifold (𝓡∂ 4) ∞ D] (o : Manifold.Orientation (𝓡∂ 4) D) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant 6) (CircleCylinder D) :=
  QuadrantProduct.orientation (CircleProduct.orientation o)
    (OverQuadrant.orientation 1 (Orientation.icc 0 1))

end CircleCylinder

end ComplementaryLemmas
