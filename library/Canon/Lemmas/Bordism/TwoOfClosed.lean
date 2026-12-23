/-
Closed manifolds as bordisms between bordisms without points.
-/
import Canon.Bordism.TwoBordism

/-!
# Closed manifolds as bordisms between bordisms without points

A bordism without points is a bordism between empty manifolds, and a closed manifold is a
bordism between such bordisms.

## Main definition

* `BordismB.TwoBordism.ofClosed S T X o`: a compact oriented manifold `X` without boundary as
  a bordism between the bordisms without points `S` and `T`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The cylinder over a manifold without points has no points. -/
theorem isEmpty_cylinder_carrier (M : ClosedOrientedManifold m) [IsEmpty M.carrier] :
    IsEmpty (cylinder M).carrier :=
  Function.isEmpty (cylinderDiffeomorph M)

namespace TwoBordism

variable [IsEmpty M.carrier] [IsEmpty N.carrier]

/-- A compact Hausdorff oriented manifold `X` without boundary, charted over
`[0, ∞) × ([0, ∞) × ℝ^m)`, as a bordism between two bordisms `S` and `T` without points.  All
four collars are the empty map. -/
def ofClosed (S T : BordismB M N) [IsEmpty S.carrier] [IsEmpty T.carrier] (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ X]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X]
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X) : TwoBordism S T :=
  haveI := isEmpty_cylinder_carrier M
  haveI := isEmpty_cylinder_carrier N
  { carrier := X
    orientation := o
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := fun p => isEmptyElim p.2
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar := fun p => isEmptyElim p.2
    injective_targetCollar := fun p => isEmptyElim p.2
    reverses_targetCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      refine (Set.eq_empty_of_forall_notMem ?_).symm
      rintro _ ((⟨p, -⟩ | ⟨p, -⟩) | (⟨p, -⟩ | ⟨p, -⟩)) <;> exact isEmptyElim p.2 }

end TwoBordism

end BordismB
