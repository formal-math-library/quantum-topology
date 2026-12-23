import Canon.DerivedGeometry.CechPrestack
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPointsFibration
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The image of an atlas

A point of a prestack is joined by a path to the affine of a point `v i` exactly when `v i` maps
to it.  So the paths that end in the disjoint union of the affines of a family of points start at
the points under a member of the family.

## Main results

* `DerivedGeometry.Prestack.imageVertices_pathReplacement_atlasPoints`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type (u + 1)} (v : ι → Y.points _⦋0⦌)

variable {v} in
/-- The value at a point of the affine of `v i` of the map of an atlas. -/
private theorem atlasPoints_proj_app (i : ι) (s : (Spec (Y.proj.app _ (v i))).points _⦋0⦌) :
    (Hom.points (atlasPoints.proj v)).app (op ⦋0⦌) (Sigma.mk i s) =
      (Hom.points (mapOfPoint (v i))).app _ s :=
  rfl

/-- **The points joined to the affines of a family** are those under a member of the family. -/
theorem imageVertices_pathReplacement_atlasPoints :
    imageVertices (Hom.points (pathReplacement.proj (atlasPoints.proj v))) =
      imageVertices (sliceUnion.proj v) := by
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hv := leftFibrations_atlasPoints v
  have hid (i : ι) : (Hom.points (mapOfPoint (v i))).app _ (Spec.identityPoint _) = v i :=
    (exists_map_spec (v i)).choose_spec
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    obtain ⟨e, -⟩ := (leftFibrations.areNaturallyEquivalent_of_homotopy Y.2
      (pathFibreProduct.homotopy (𝟙 Y : Y ⟶ Y).hom (atlasPoints.proj v).hom)
      (fibreProduct.homotopy_proj _ _) (pathFibreProduct.ι₀_homotopy _ _)
      (pathFibreProduct.ι₁_homotopy _ _)).symm.exists_edge w
    refine imageVertices_of_edge hv e ?_
    change (Hom.points (atlasPoints.proj v)).app _
      ((Hom.points (fibreProduct.snd (𝟙 Y) (atlasPoints.proj v))).app _ w) ∈ _
    generalize (Hom.points (fibreProduct.snd (𝟙 Y) (atlasPoints.proj v))).app _ w = x
    obtain ⟨i, s⟩ : Σ i, (Spec (Y.proj.app _ (v i))).points _⦋0⦌ := x
    obtain ⟨a⟩ := (HomInitial.isStronglyInitial_identity (Y.proj.app _ (v i))).nonempty_edge s
    refine imageVertices_of_edge hv (a.map (Hom.points (mapOfPoint (v i)))) ?_
    exact ⟨⟨i, altSlice.edgeVertex (v i) (SSet.Edge.id _)⟩,
      (forget_app_edgeVertex _).trans (hid i).symm⟩
  · rintro _ ⟨⟨i, w⟩, rfl⟩
    let x : (atlasPoints v).points _⦋0⦌ := Sigma.mk i (Spec.identityPoint (Y.proj.app _ (v i)))
    refine imageVertices_of_edge (leftFibrations_pathReplacement_proj _) (slicePointEdge w)
      ⟨(Hom.points (pathReplacement.incl (atlasPoints.proj v))).app _ x, ?_⟩
    exact (congrArg (fun m : atlasPoints v ⟶ Y => (Hom.points m).app (op ⦋0⦌) x)
      (pathReplacement.incl_proj (atlasPoints.proj v))).trans
        ((atlasPoints_proj_app i _).trans (hid i))

end DerivedGeometry.Prestack
