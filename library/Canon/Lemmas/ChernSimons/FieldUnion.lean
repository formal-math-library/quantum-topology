/-
Disjoint unions of product fields, and non-isomorphic product fields.
-/
import Canon.Lemmas.ChernSimons.FieldCircleCut

/-!
# Disjoint unions of product fields

The two inclusions exhibit the product field on `M ⊔ N` as the disjoint union of those on `M` and
`N`; one inclusion and the map of the empty field do not, as they miss `N`. The product fields on
`S¹ × M` and on `[0, 1] × M` are not isomorphic.

## Main results

* `ChernSimons.UnitsProduct.isUnion_surfaceHom`, `ChernSimons.UnitsProduct.not_isUnion_missing`
* `ChernSimons.UnitsProduct.isEmpty_iso_cylinderField_circleField`
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UnitsProduct

attribute [local instance] PrincipalBundle.rightMulAction

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  (M N : BordismB.ClosedOrientedManifold 2)

/-- The inclusion of the first part of a disjoint union. -/
@[reducible] def inlHom : SurfaceField.Hom (surfaceField R M) (surfaceField R (M.sum N)) :=
  surfaceHom R ContMDiff.inl Sum.inl_injective (Manifold.Orientation.preserves_inl _ _)

/-- The inclusion of the second part of a disjoint union. -/
@[reducible] def inrHom : SurfaceField.Hom (surfaceField R N) (surfaceField R (M.sum N)) :=
  surfaceHom R ContMDiff.inr Sum.inr_injective (Manifold.Orientation.preserves_inr _ _)

/-- The map of the empty field. -/
@[reducible] def emptyHom :
    SurfaceField.Hom (surfaceField R (BordismB.ClosedOrientedManifold.empty 2))
      (surfaceField R (M.sum N)) :=
  surfaceHom R (M := BordismB.ClosedOrientedManifold.empty 2) (f := fun x => isEmptyElim x)
    (fun x => isEmptyElim x) (fun x => isEmptyElim x) fun x => isEmptyElim x

/-- The two inclusions make a disjoint union. -/
theorem isUnion_surfaceHom : SurfaceField.IsUnion (inlHom R M N) (inrHom R M N) :=
  Set.isCompl_range_inl_range_inr

/-- An inclusion with the map of the empty field has disjoint images but is no disjoint union
when the other part is not empty. -/
theorem not_isUnion_missing [Nonempty N.carrier] :
    ¬ SurfaceField.IsUnion (inlHom R M N) (emptyHom R M N) := fun h => by
  obtain ⟨y⟩ := ‹Nonempty N.carrier›
  rcases h.codisjoint.top_le (mem_univ (Sum.inr y : (M.sum N).carrier)) with ⟨x, hx⟩ | ⟨x, -⟩
  · exact Sum.inl_ne_inr hx
  · exact isEmptyElim x

/-- The fields on the cylinder and on the circle times a non-empty surface are not isomorphic:
only one of them has a boundary. -/
theorem isEmpty_iso_cylinderField_circleField [Nonempty M.carrier] :
    IsEmpty (ThreeManifoldField.Iso (cylinderField R M) (circleField R M)) :=
  ⟨fun h => isEmptyElim (h.boundary.base (Sum.inl (Classical.arbitrary M.carrier)))⟩

end ChernSimons.UnitsProduct
