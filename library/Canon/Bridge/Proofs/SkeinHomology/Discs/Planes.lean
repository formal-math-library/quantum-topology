/-
The planes of a union of smooth discs as embedded planes of the surface.
-/
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.DiscReading
import Canon.Bridge.Proofs.SkeinHomology.Points.PlaneFrames
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyPoints

/-!
# The planes of a union of smooth discs

Finitely many planes make up a union of smooth discs of a surface with an oriented atlas. Read as
maps of the plane of the atlas they are disjoint embedded planes that cover it.

## Main results

* `RibbonGraphB.exists_planes_discUnion`: the planes of a union of smooth discs.
-/

open CategoryTheory Set TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The range of a plane is the range of its embedded plane. -/
theorem range_embeddedPlane_eq {S : Surface.{w + 1} false}
    (f : Surface.plane.{w + 1} false ⟶ S) :
    range (embeddedPlane f) = range (Surface.Hom.toContinuousMap f) :=
  Subset.antisymm (range_subset_iff.2 fun z => ⟨ModelDisk.ofPlane (planePoint z), rfl⟩)
    (range_subset_iff.2 fun x => ⟨planePoint.symm (ModelDisk.toPlane x), by
      exact congrArg (Surface.Hom.toContinuousMap f) ((congrArg ModelDisk.ofPlane
      (planePoint.apply_symm_apply _)).trans (ModelDisk.ofPlane_toPlane x))⟩)

/-- **The planes of a union of smooth discs** are disjoint embedded planes of the surface that
make it up. -/
theorem exists_planes_discUnion (V : SmoothDiscs (surfaceCopy M)) :
    ∃ (n : ℕ) (ι : (unionModel.obj n).1 ≅ (discUnion V).1) (y : TamePlanes (discUnion V).1 n),
      (smoothUnionModel (discUnion V).1).map n y = ι.hom ∧
        PlaneEmbedding.PairwiseDisjoint (fun i =>
          planeEmbedding (y.planes.1 i ≫ (smoothDiscsRepresentatives (surfaceCopy M)).incl V)) ∧
        (∀ i, (planeEmbedding
          (y.planes.1 i ≫ (smoothDiscsRepresentatives (surfaceCopy M)).incl V)).range ≤
            discOpens V) ∧
        (discOpens V : Set M) ⊆ ⋃ i, ((planeEmbedding
          (y.planes.1 i ≫ (smoothDiscsRepresentatives (surfaceCopy M)).incl V)).range : Set M) := by
  obtain ⟨n, ⟨ι⟩⟩ := exists_iso_planesUnion (discUnion V).2
  let g : PlanesInto (discUnion V).1 n := unionPlanes ι.hom
  refine ⟨n, ι, ⟨g⟩, unionPlanesHomeomorph.symm_apply_apply ι.hom, fun i j hij => ?_, fun i => ?_,
    fun p hp => ?_⟩
  · refine disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ => ?_
    have h : surfacePoint (embeddedPlane _ (planeCoord a)) =
        surfacePoint (embeddedPlane _ (planeCoord b)) := ha.trans hb.symm
    have h' := (ULift.down_injective h :)
    simp only [embeddedPlane_comp] at h'
    refine disjoint_left.1 (g.2 hij) ((range_embeddedPlane_eq (g.1 i)).subset (mem_range_self _))
      ((range_embeddedPlane_eq (g.1 j)).subset ⟨planeCoord b, (Surface.Hom.injective
        ((smoothDiscsRepresentatives (surfaceCopy M)).incl V) h').symm⟩)
  · rintro _ ⟨a, rfl⟩
    show surfacePoint (embeddedPlane _ (planeCoord a)) ∈ discOpens V
    rw [embeddedPlane_comp]
    exact (embeddedPlane (g.1 i) (planeCoord a)).2
  · obtain ⟨y, hy⟩ : ∃ y : (discUnion V).1,
        (Subtype.val y : orientedSurface.{w + 1} M) =
        (surfaceCopy M).symm p :=
      ⟨⟨(surfaceCopy M).symm p, hp⟩, rfl⟩
    obtain ⟨i, x, hx⟩ := (isCover_unionIncl n).exists_eq (Surface.Hom.toContinuousMap ι.inv y)
    have hmem : y ∈ range (embeddedPlane (g.1 i)) := by
      rw [range_embeddedPlane_eq]
      refine ⟨x, ?_⟩
      show Surface.Hom.toContinuousMap (unionIncl n i ≫ ι.hom) x = y
      rw [Surface.Hom.toContinuousMap_comp, ContinuousMap.comp_apply, hx]
      exact congrArg (fun h => Surface.Hom.toContinuousMap h y) ι.inv_hom_id
    obtain ⟨z, hz⟩ := hmem
    refine mem_iUnion.2 ⟨i, planeCoord.symm z, ?_⟩
    show surfacePoint (embeddedPlane _ (planeCoord (planeCoord.symm z))) = p
    rw [planeCoord.apply_symm_apply, embeddedPlane_comp, hz]
    exact (congrArg surfacePoint hy).trans ((surfaceCopy M).apply_symm_apply p)

end RibbonGraphB

end
