import Canon.BlobComplex.CylinderBoundary
import Canon.BlobComplex.Cylinder.Sanity
import Canon.Lemmas.ChainFactorization.Blob.MapModel
import Canon.Lemmas.ChainFactorization.Gluing.Cylinder

/-!
# Tests for the boundary of a cylinder and boundary values

* The ends and the side cover the boundary and meet over the boundary of the base only.
* In maps to `T` the field on the side is constant along the interval.
-/

noncomputable section

open Set Topology

namespace BlobComplex.CylinderBoundarySanity

open ManifoldSanity MapModel CylinderSanity

variable {k n : ℕ} {s t : ℝ}

/-- The side of the cylinder on a point is empty, that on the interval is not. -/
theorem side_point_and_interval (h : s < t) :
    IsEmpty (point.side h) ∧ Nonempty (interval.side h) :=
  ⟨inferInstanceAs (IsEmpty (↥point.rim × Icc s t)),
    ⟨(⟨((0 : unitInterval) : interval), (mem_rim_interval_iff 0).2 (Or.inl rfl)⟩,
      ⟨s, left_mem_Icc.2 h.le⟩)⟩⟩

/-- The ends and the side cover the boundary. -/
theorem parts_cover (Y : Manifold k) (h : s < t) : Function.Surjective (Y.cylinderParts h) :=
  Y.cylinderParts_surjective h

/-- An end meets the side only over the boundary points of `Y`. -/
theorem end_eq_side (Y : Manifold k) (h : s < t) (y : Y) (q : Y.side h)
    (he : Y.cylinderParts h (Sum.inl (Sum.inl y)) = Y.cylinderParts h (Sum.inr q)) :
    y ∈ Y.rim ∧ (q.2 : ℝ) = s := by
  have he := congrArg Subtype.val he
  have h₁ : y = q.1.1 := congrArg Prod.fst he
  exact ⟨h₁ ▸ q.1.2,
    (congrArg (fun p : Y × Icc s t => (p.2 : ℝ)) he).symm⟩

variable (T : Type) [TopologicalSpace T]

/-- The field on the side has at every level the value at the boundary point. -/
theorem sideField_apply (h : s < t) (d : (maps 1 T).BoundaryValue interval)
    (q : interval.side h) :
    ((maps 1 T).sideField interval le_rfl d h).1 q = d.1 q.1 :=
  rfl

end BlobComplex.CylinderBoundarySanity

end
