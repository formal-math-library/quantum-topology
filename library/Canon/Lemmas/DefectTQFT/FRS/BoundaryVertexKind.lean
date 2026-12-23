/-
The fragment at a vertex on the boundary of a world sheet.
-/
import Canon.DefectTQFT.FRS.Network

/-!
# The fragment at a boundary vertex

A vertex on a boundary segment of a world sheet is named by a point of the segment.  The fragment
of the ribbon graph placed there is the same for all points of the segment.

## Main results

* `DefectTQFT.FRS.CouponKind.morphism_boundaryVertex_eq`
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

namespace DefectTQFT.FRS.CouponKind

universe w v u

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The morphism at a vertex on a boundary segment does not depend on the point of the segment that
names the vertex. -/
theorem morphism_boundaryVertex_eq {x y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)}
    (h : y ∈ connectedComponent x) :
    (boundaryVertex x : CouponKind X).morphism = (boundaryVertex y : CouponKind X).morphism := by
  rw [morphism, morphism, X.isLocallyConstant_segmentLabel.apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent h]

end DefectTQFT.FRS.CouponKind
