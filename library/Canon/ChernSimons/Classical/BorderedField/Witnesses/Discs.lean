/-
Product bordered fields on one disc and on two.
-/
import Canon.Lemmas.ChernSimons.TrivialisedFields
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.Models.ClosedBallBoundary

/-!
# Product fields on discs

For any Lie group the product connection on a disc with the section one over its circle is a
bordered field, and that on two discs is the disjoint union of the two copies.

## Main results

* `ChernSimons.TrivialisedFields.disc`, `ChernSimons.TrivialisedFields.discs`
* `ChernSimons.TrivialisedFields.leftDisc`, `ChernSimons.TrivialisedFields.rightDisc`
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialisedFields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

attribute [local instance] PrincipalBundle.rightMulAction

/-- The closed disc is a manifold of class one. -/
theorem isManifold_one_closedBall : IsManifold (𝓡∂ 2) 1 (Manifold.ClosedBall 2) :=
  IsManifold.of_le (n := ∞) (by simp)

attribute [local instance] isManifold_one_closedBall

/-- The circle as the boundary of the disc. -/
abbrev rim : BordismB.ClosedOrientedManifold 1 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  orientation := Manifold.sphereOrientation 1

/-- The product field on the disc with the section one over its circle. -/
@[reducible] def disc : BorderedField I G where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanHalfSpace 2
  IY := 𝓡∂ 2
  carrier := Manifold.ClosedBall 2
  finrank_eq := finrank_euclideanSpace_fin
  orientation := Manifold.ClosedBall.orientation 2
  circles := rim
  incl := Manifold.ClosedBall.sphereInclusion 1
  contMDiff_incl := Manifold.ClosedBall.contMDiff_sphereInclusion 1
  isBoundary := Manifold.ClosedBall.isBoundary_sphereInclusion 1
  EQ := EuclideanSpace ℝ (Fin 2) × E
  HQ := ModelProd (EuclideanHalfSpace 2) H
  IQ := (𝓡∂ 2).prod I
  bundle := product G (Manifold.ClosedBall 2)
  isSmooth := isSmooth_product I G (𝓡∂ 2)
  connection := form I (𝓡∂ 2) fun _ => (1 : G)
  isConnection := isConnection_form I (𝓡∂ 2) contMDiff_const
  boundarySection x := (Manifold.ClosedBall.sphereInclusion 1 x, 1)
  contMDiff_boundarySection :=
    (Manifold.ClosedBall.contMDiff_sphereInclusion 1).prodMk contMDiff_const
  proj_boundarySection _ := rfl

/-- The product field on two discs with the section one over their circles. -/
@[reducible] def discs : BorderedField I G where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanHalfSpace 2
  IY := 𝓡∂ 2
  carrier := Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2
  finrank_eq := finrank_euclideanSpace_fin
  orientation := (Manifold.ClosedBall.orientation 2).sum (Manifold.ClosedBall.orientation 2)
  circles := rim.sum rim
  incl := Sum.map (Manifold.ClosedBall.sphereInclusion 1) (Manifold.ClosedBall.sphereInclusion 1)
  contMDiff_incl := (Manifold.ClosedBall.contMDiff_sphereInclusion 1).sumMap
    (Manifold.ClosedBall.contMDiff_sphereInclusion 1)
  isBoundary := Manifold.Orientation.IsBoundary.sumMap (m := 2)
    (Manifold.ClosedBall.isBoundary_sphereInclusion 1)
    (Manifold.ClosedBall.isBoundary_sphereInclusion 1)
  EQ := EuclideanSpace ℝ (Fin 2) × E
  HQ := ModelProd (EuclideanHalfSpace 2) H
  IQ := (𝓡∂ 2).prod I
  bundle := product G (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2)
  isSmooth := isSmooth_product I G (𝓡∂ 2)
  connection := form I (𝓡∂ 2) fun _ => (1 : G)
  isConnection := isConnection_form I (𝓡∂ 2) contMDiff_const
  boundarySection x :=
    (Sum.map (Manifold.ClosedBall.sphereInclusion 1) (Manifold.ClosedBall.sphereInclusion 1) x, 1)
  contMDiff_boundarySection := ((Manifold.ClosedBall.contMDiff_sphereInclusion 1).sumMap
    (Manifold.ClosedBall.contMDiff_sphereInclusion 1)).prodMk contMDiff_const
  proj_boundarySection _ := rfl

/-- The inclusion of the first disc. -/
@[reducible] def leftDisc : (disc I G).Hom (discs I G) where
  base := Sum.inl
  contMDiff_base := ContMDiff.inl
  injective_base := Sum.inl_injective
  preserves := Manifold.Orientation.preserves_inl _ _
  map := Prod.map Sum.inl id
  mem_connectionMaps := mem_connectionMaps I (𝓡∂ 2) (𝓡∂ 2)
    (u := fun _ => (1 : G)) (v := fun _ => (1 : G)) contMDiff_const
    (ContMDiff.inl.prodMap contMDiff_id) (fun _ _ => rfl) fun _ => rfl
  proj_map _ := rfl
  map_boundarySection x := ⟨Sum.inl x, rfl, rfl⟩

/-- The inclusion of the second disc. -/
@[reducible] def rightDisc : (disc I G).Hom (discs I G) where
  base := Sum.inr
  contMDiff_base := ContMDiff.inr
  injective_base := Sum.inr_injective
  preserves := Manifold.Orientation.preserves_inr _ _
  map := Prod.map Sum.inr id
  mem_connectionMaps := mem_connectionMaps I (𝓡∂ 2) (𝓡∂ 2)
    (u := fun _ => (1 : G)) (v := fun _ => (1 : G)) contMDiff_const
    (ContMDiff.inr.prodMap contMDiff_id) (fun _ _ => rfl) fun _ => rfl
  proj_map _ := rfl
  map_boundarySection x := ⟨Sum.inr x, rfl, rfl⟩

end ChernSimons.TrivialisedFields

end
