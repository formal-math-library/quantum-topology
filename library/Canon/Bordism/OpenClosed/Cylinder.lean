/-
The cylinder over a compact oriented one-manifold.
-/
import Canon.Bordism.CylinderCollar
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Manifold.Orientation.Interval

/-!
# The cylinder

The cylinder `[0, 1] × X` over a compact oriented one-manifold `X` is an open-closed cobordism
from `X` to itself; its free boundary is `[0, 1] × ∂X`. Over a circle it is the annulus, over an
interval the strip.

## Main definitions

* `OpenClosedBordism.cylinder X`: the cylinder `[0, 1] × X`.

## Main results

* `OpenClosedBordism.mem_boundary_of_isCornerPoint`: at a corner of a product both coordinates
  are boundary points.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace OpenClosedBordism

/-- At a corner of a product of two one-manifolds with boundary both coordinates are boundary
points. -/
theorem mem_boundary_of_isCornerPoint {A B : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 1) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace 1) B] {p : A × B} (hp : IsCornerPoint p) :
    p.1 ∈ (𝓡∂ 1).boundary A ∧ p.2 ∈ (𝓡∂ 1).boundary B := by
  have h : (extChartAt (𝓡∂ 1) p.1 p.1, extChartAt (𝓡∂ 1) p.2 p.2) = (0, 0) := by
    have := hp
    rw [IsCornerPoint, extChartAt_prod] at this
    exact this
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier (range (𝓡∂ 1)) := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    simp
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨ModelWithCorners.isBoundaryPoint_iff.2 (h₁ ▸ h0),
    ModelWithCorners.isBoundaryPoint_iff.2 (h₂ ▸ h0)⟩

/-- The cylinder over a compact oriented one-manifold `X`: the product `[0, 1] × X`, segment
first, with the product orientation; the incoming end is `{0} × X` and the outgoing end is
`{1} × X`; the standard collars show that they are faces.

See more: lauda-pfeiffer-open-closed-strings p.16
Convention: one boundary label, as in `2Cob^ext`, so the free boundary carries no colours. -/
def cylinder (X : CompactOrientedCurve) : OpenClosedBordism X X where
  carrier := Icc (0 : ℝ) 1 × X.carrier
  orientation := (Manifold.Orientation.icc 0 1).prod X.orientation
  inEnd x := BordismB.cylinderInCollar X.carrier (halfLineMk 0, x)
  outEnd y := BordismB.cylinderOutCollar X.carrier (halfLineMk 0, y)
  exists_collars :=
    ⟨BordismB.cylinderInCollar X.carrier, BordismB.cylinderOutCollar X.carrier,
      ⟨BordismB.isLocalDiffeomorph_cylinderInCollar, BordismB.injective_cylinderInCollar,
        BordismB.preserves_cylinderInCollar X.orientation, fun _ => rfl⟩,
      ⟨BordismB.isLocalDiffeomorph_cylinderOutCollar, BordismB.injective_cylinderOutCollar,
        BordismB.reverses_cylinderOutCollar X.orientation, fun _ => rfl⟩,
      BordismB.disjoint_range_cylinderCollars⟩
  corner_mem w hw := by
    obtain ⟨ht, hx⟩ := mem_boundary_of_isCornerPoint hw
    have hz : halfLineCoord (halfLineMk 0) = 0 := by simp
    rw [boundary_Icc] at ht
    rcases ht with h | h
    · refine Or.inl ⟨w.2, hx, Prod.ext (Subtype.ext ?_) rfl⟩
      rw [(BordismB.cylinderInCollar_fst_eq_zero_iff _).2 hz, h]
      rfl
    · refine Or.inr ⟨w.2, hx, Prod.ext (Subtype.ext ?_) rfl⟩
      rw [(BordismB.cylinderOutCollar_fst_eq_one_iff _).2 hz, h]
      rfl

end OpenClosedBordism
