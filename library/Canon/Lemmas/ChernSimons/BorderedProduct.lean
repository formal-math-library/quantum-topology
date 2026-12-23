/-
Product bordered fields of a group of units: the annulus, and the torus cut along a circle.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.Bordism.CylinderTorus
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.Gauge.ProductUnitsBundle

/-!
# Product bordered fields

For a group of units the product connection on the cylinder over a circle, with the section that
is one on both boundary circles, is a bordered field. It is the product field on the torus cut
along `{1} × S¹` with the section one over that circle. On closed surfaces the isomorphisms of
fields and of bordered fields correspond, identities and composites included.

## Main results

* `ChernSimons.UnitsProduct.annulusField`, `ChernSimons.UnitsProduct.torusCut`
* `ChernSimons.UnitsProduct.isEmpty_iso_annulusField_torusField`
* `ChernSimons.SurfaceField.Iso.bijective_toBordered`
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace UnitsProduct

attribute [local instance] PrincipalBundle.rightMulAction

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

open BordismB.CylinderTorus (cylinderBend)

/-- The product field on the annulus, with the section that is one on both circles. -/
@[reducible] def annulusField : BorderedField 𝓘(ℝ, R) Rˣ where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanHalfSpace 2
  IY := 𝓡∂ 2
  carrier := cylinderBend.carrier
  finrank_eq := finrank_euclideanSpace_fin
  orientation := cylinderBend.orientation
  circles := BordismB.circle.sum BordismB.circle.reverse
  incl := cylinderBend.outEnd
  contMDiff_incl := cylinderBend.contMDiff_outEnd
  isBoundary := cylinderBend.isBoundary_outEnd_of_empty
  EQ := EuclideanSpace ℝ (Fin 2) × R
  HQ := ModelProd (EuclideanHalfSpace 2) R
  IQ := (𝓡∂ 2).prod 𝓘(ℝ, R)
  bundle := PrincipalBundle.productUnits cylinderBend.carrier R
  isSmooth := PrincipalBundle.isSmooth_productUnits cylinderBend.carrier R (𝓡∂ 2)
  connection := PrincipalBundle.productUnitsForm cylinderBend.carrier R (𝓡∂ 2)
  isConnection := PrincipalBundle.isConnection_productUnitsForm (𝓡∂ 2)
  boundarySection x := (cylinderBend.outEnd x, 1)
  contMDiff_boundarySection := cylinderBend.contMDiff_outEnd.prodMk contMDiff_const
  proj_boundarySection _ := rfl

/-- The product field on the torus, with no boundary. -/
@[reducible] def torusField : BorderedField 𝓘(ℝ, R) Rˣ where
  EY := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  HY := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  IY := (𝓡 1).prod (𝓡 1)
  carrier := Circle × Circle
  finrank_eq := by simp
  orientation := Surface.circleOrientation.prod Surface.circleOrientation
  circles := BordismB.ClosedOrientedManifold.empty 1
  incl x := isEmptyElim x
  contMDiff_incl x := isEmptyElim x
  isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
    by rw [range_eq_empty, ModelWithCorners.Boundaryless.boundary_eq_empty],
    fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
  EQ := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × R
  HQ := ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) R
  IQ := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, R)
  bundle := PrincipalBundle.productUnits (Circle × Circle) R
  isSmooth := PrincipalBundle.isSmooth_productUnits (Circle × Circle) R ((𝓡 1).prod (𝓡 1))
  connection := PrincipalBundle.productUnitsForm (Circle × Circle) R ((𝓡 1).prod (𝓡 1))
  isConnection := PrincipalBundle.isConnection_productUnitsForm ((𝓡 1).prod (𝓡 1))
  boundarySection x := isEmptyElim x
  contMDiff_boundarySection x := isEmptyElim x
  proj_boundarySection x := isEmptyElim x

/-- The torus cut along a circle with the section one over it is the annulus. -/
@[reducible] def torusCut : (torusField R).Cut where
  curve := BordismB.circle
  embedding := BordismB.CylinderTorus.embedding
  curveSection x := (BordismB.CylinderTorus.embedding x, 1)
  contMDiff_curveSection := (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
  proj_curveSection _ := rfl
  cut := annulusField R
  glue := BordismB.CylinderTorus.glue
  preserves := BordismB.CylinderTorus.preserves_glue
  glueMap := Prod.map BordismB.CylinderTorus.glue id
  glueMap_mem := PrincipalBundle.prodMap_pullback_productUnitsForm (𝓡∂ 2) ((𝓡 1).prod (𝓡 1))
    BordismB.CylinderTorus.contMDiff_glue
  proj_glueMap _ := rfl
  plus := Sum.inl
  minus := Sum.inr
  preserves_plus := Manifold.Orientation.preserves_inl _ _
  reverses_minus := by
    have h := Manifold.Orientation.preserves_neg_neg_iff.2
      (Manifold.Orientation.preserves_inr BordismB.circle.orientation
        (-BordismB.circle.orientation))
    rwa [Manifold.Orientation.neg_neg] at h
  isCutAlong := BordismB.CylinderTorus.isCutAlong_glue
  glueMap_boundarySection := by
    rintro _ ⟨x, rfl⟩
    rcases x with x | x
    · exact Or.inr ⟨x, Prod.ext
        ((congrFun BordismB.CylinderTorus.isCutAlong_glue.2.2.2.2.2.2.1.1 x).symm) rfl⟩
    · exact Or.inr ⟨x, Prod.ext
        ((congrFun BordismB.CylinderTorus.isCutAlong_glue.2.2.2.2.2.2.1.2.1 x).symm) rfl⟩

/-- The annulus and the torus give fields that are not isomorphic. -/
theorem isEmpty_iso_annulusField_torusField :
    IsEmpty ((annulusField R).Iso (torusField R)) :=
  ⟨fun h => by
    have hmem : h.map ((annulusField R).boundarySection (Sum.inl (1 : Circle))) ∈
        range (torusField R).boundarySection :=
      h.image_boundarySection ▸ mem_image_of_mem h.map ⟨_, rfl⟩
    obtain ⟨x, -⟩ := hmem
    exact isEmptyElim x⟩

end UnitsProduct

namespace SurfaceField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The isomorphisms of fields on closed surfaces are exactly those of bordered fields. -/
theorem Iso.bijective_toBordered (S' S : SurfaceField I G) :
    Bijective (Iso.toBordered : Iso S' S → BorderedField.Iso S'.toBordered S.toBordered) := by
  refine ⟨fun h k e => ?_, fun h => ⟨⟨h.base, h.preserves, h.map, h.mem_connectionMaps,
    h.proj_map⟩, rfl⟩⟩
  cases h
  cases k
  cases e
  rfl

/-- The identity of a field gives the identity of its bordered field. -/
theorem Iso.toBordered_refl (S : SurfaceField I G) :
    (Iso.refl S).toBordered.map = id ∧ ⇑(Iso.refl S).toBordered.base = id :=
  ⟨rfl, rfl⟩

/-- A composite of isomorphisms of fields gives the composite maps of bordered fields. -/
theorem Iso.toBordered_trans {S'' S' S : SurfaceField I G} (h : Iso S'' S') (k : Iso S' S) :
    (h.trans k).toBordered.map = k.toBordered.map ∘ h.toBordered.map ∧
      ⇑(h.trans k).toBordered.base = k.toBordered.base ∘ h.toBordered.base :=
  ⟨rfl, rfl⟩

end SurfaceField

end ChernSimons
