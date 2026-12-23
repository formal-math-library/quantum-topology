/-
Embedded planes in a chart as families of maps of the coordinate.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneFamilies
import Canon.Bridge.Proofs.FactorizationHomology.Cover.DiscRegions
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.RoundFamilies
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.TameSystem

/-!
# Embedded planes in a chart

Read in an embedded plane containing them, single planes in a region form tame families of maps
of the coordinate into the region's preimage, and such families give continuous families of planes.

## Main definitions

* `FactorizationHomology.Bridge.planesIn`: the single planes whose discs lie in a region.
* `FactorizationHomology.Bridge.intoRegion`: a family of maps as a family of planes.

## Main results

* `FactorizationHomology.Bridge.isTameInto_planeRead`.
-/

open Set CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M : Surface.{u} false}

theorem planesInto_ext {r : ℕ} {g g' : PlanesInto M r}
    (h : ∀ i z, embeddedPlane (g.1 i) z = embeddedPlane (g'.1 i) z) : g = g' := by
  refine Subtype.ext (funext fun i => Subtype.ext (ContinuousMap.ext fun x => ?_))
  have hx : x = ModelDisk.ofPlane (planePoint (planePoint.symm (ModelDisk.toPlane x))) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (ModelDisk.ofPlane_toPlane x).symm
  rw [hx]
  exact h i _

theorem range_toContinuousMap (f : Surface.plane.{u} false ⟶ M) :
    range (Surface.Hom.toContinuousMap f) = range (embeddedPlane f) := by
  refine subset_antisymm ?_ (range_subset_iff.2 fun z => mem_range_self _)
  rintro _ ⟨x, rfl⟩
  refine ⟨planePoint.symm (ModelDisk.toPlane x), ?_⟩
  rw [embeddedPlane, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun y => Surface.Hom.toContinuousMap f y) (ModelDisk.ofPlane_toPlane x)

/-- An embedded plane in another, read in it, is an embedding of the plane. -/
theorem isPlaneEmbedding_planeRead {χ g : Surface.plane.{u} false ⟶ M}
    (h : range (embeddedPlane g) ⊆ range (embeddedPlane χ)) :
    IsPlaneEmbedding (planeRead χ g) := by
  obtain ⟨k, hk⟩ := Surface.exists_comp_eq_of_range_subset χ g
    (by rwa [range_toContinuousMap, range_toContinuousMap])
  have e : planeRead χ g = planeComplexMap k := funext fun z => by
    rw [planeRead, Function.comp_apply, ← hk, embeddedPlane_comp]
    refine (congrArg (embeddedPlaneChart χ) ?_).trans (embeddedPlaneChart_apply χ _)
    show Surface.Hom.toContinuousMap χ (Surface.Hom.toContinuousMap k _) =
      Surface.Hom.toContinuousMap χ (ModelDisk.ofPlane _)
    refine congrArg _ ?_
    rw [planeComplexMap]
    exact (ModelDisk.ofPlane_toPlane _).symm.trans
      (congrArg ModelDisk.ofPlane (planeCoords.apply_symm_apply _).symm)
  rw [e]
  exact isPlaneEmbedding_planeComplexMap k

variable [BoundarylessManifold M.corners M]

variable (M) in
/-- The single embedded planes whose discs lie in a region. -/
abbrev planesIn (V : Set M) : Set (TamePlanes M 1) :=
  (DiscSystem.smoothMap M).toMap 1 ⁻¹' discsIn (surfaceOrientation M) fun _ => V

theorem embeddedPlane_mem_of_planesIn {V : Set M} {g : TamePlanes M 1} (hg : g ∈ planesIn M V)
    (v : ℂ) : embeddedPlane (g.planes.1 0) v ∈ V := by
  have h := hg 0 (spreadDisc.symm v)
  change embeddedPlane (g.planes.1 0) (spreadDisc (spreadDisc.symm v)) ∈ V at h
  rwa [spreadDisc.apply_symm_apply] at h

variable (χ : Surface.plane.{u} false ⟶ M) {V : Set M} (hV : V ⊆ range (embeddedPlane χ))

include hV in
/-- Planes in a region of a chart, read in it, are a tame family. -/
theorem isTameInto_planeRead :
    IsTameInto (embeddedPlane χ ⁻¹' V)
      fun g : planesIn M V => planeRead χ (g.1.planes.1 0) where
  embedding g := isPlaneEmbedding_planeRead
    (range_subset_iff.2 fun v => hV (embeddedPlane_mem_of_planesIn g.2 v))
  mem g v := by
    have h := embeddedPlane_mem_of_planesIn g.2 v
    show embeddedPlane χ (planeRead χ (g.1.planes.1 0) v) ∈ V
    rwa [embeddedPlane_planeRead (hV h)]
  continuous := (TamePlanes.continuousOn_planeRead
    (TamePlanes.continuous_planes.comp continuous_subtype_val) χ 0).comp_continuous continuous_id
      fun q => hV (embeddedPlane_mem_of_planesIn q.1.2 q.2)
  continuous_fderiv := (TamePlanes.continuousOn_fderiv_planeRead continuous_subtype_val χ 0
    ).comp_continuous continuous_id fun q => hV (embeddedPlane_mem_of_planesIn q.1.2 q.2)

variable {T : Type*} [TopologicalSpace T] {f : T → ℂ → ℂ}

/-- A single plane in the plane from a map of the coordinate. -/
abbrev singleEmbedding (g : ℂ → ℂ) (hg : IsPlaneEmbedding g) : PlanesEmbedding 1 1 :=
  ofComplex (fun _ => g) (fun _ => hg) fun _ _ h => absurd h (by omega)

theorem isTame_singleEmbedding {W : Set ℂ} (hf : IsTameInto W f) :
    IsTame fun t => singleEmbedding (f t) (hf.embedding t) where
  index_eq _ _ _ := rfl
  continuous_map i := by simpa only [complexMap_ofComplex] using hf.continuous
  continuous_fderiv i := by simpa only [complexMap_ofComplex] using hf.continuous_fderiv

omit [BoundarylessManifold M.corners M] in
theorem embeddedPlane_precomp_single (g : ℂ → ℂ) (hg : IsPlaneEmbedding g) (v : ℂ) :
    embeddedPlane (((⟨singlePlane χ⟩ : TamePlanes M 1).precomp
      (singleEmbedding g hg)).planes.1 0) v = embeddedPlane χ (g v) := by
  rw [TamePlanes.precomp, embeddedPlane_precomp, complexMap_ofComplex]
  rfl

/-- A tame family of maps into the preimage of a region, as a family of planes in it. -/
def intoRegion (hf : IsTameInto (embeddedPlane χ ⁻¹' V) f) : C(T, planesIn M V) where
  toFun t := ⟨(⟨singlePlane χ⟩ : TamePlanes M 1).precomp
    (singleEmbedding (f t) (hf.embedding t)), fun i z => by
      rw [Subsingleton.elim i 0]
      show embeddedPlane (((⟨singlePlane χ⟩ : TamePlanes M 1).precomp
        (singleEmbedding (f t) (hf.embedding t))).planes.1 0) (spreadDisc z) ∈ V
      rw [embeddedPlane_precomp_single]
      exact hf.mem t _⟩
  continuous_toFun :=
    (TamePlanes.continuous_precomp continuous_const (isTame_singleEmbedding hf)).subtype_mk _

theorem embeddedPlane_intoRegion (hf : IsTameInto (embeddedPlane χ ⁻¹' V) f) (t : T) (v : ℂ) :
    embeddedPlane ((intoRegion χ hf t).1.planes.1 0) v = embeddedPlane χ (f t v) :=
  embeddedPlane_precomp_single χ _ _ v

theorem planesIn_ext {g g' : planesIn M V}
    (h : ∀ v, embeddedPlane (g.1.planes.1 0) v = embeddedPlane (g'.1.planes.1 0) v) : g = g' :=
  Subtype.ext (TamePlanes.ext (planesInto_ext fun i v => by rw [Subsingleton.elim i 0]; exact h v))

end FactorizationHomology.Bridge

end
