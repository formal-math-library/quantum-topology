/-
The regions of the sphere that meet at a crossing of a link diagram.
-/
import Canon.Lemmas.Checks.Diagram.NugatoryRegions
import Canon.Lemmas.Diagram.ClosestPair
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Nugatory crossings and the regions of the sphere

Kindred draws a link diagram on the sphere and calls a crossing nugatory if fewer than four regions,
the connected components of the complement of the diagram, are incident to it.  These regions
correspond to those of the plane, so that this is the test with the cycles of the face permutation,
also for diagrams in several pieces.

## Main statements

* `Checks.DiagramRegions.ncard_regionsAt_image`: the regions of the sphere and of the plane.
* `Checks.DiagramRegions.isNugatory_iff`: the nugatory crossings.
* `Checks.DiagramRegions.isReduced_iff`: the reduced diagrams.
-/

open Diagram Metric Set
open scoped EuclideanSpace Manifold

noncomputable section

namespace Checks.DiagramRegions

open NugatoryRegions (regionsAt)

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The sphere of directions in space. -/
abbrev Sphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {f : Plane → Sphere} {v : Sphere} {K : Set Plane}

/-- The regions of the plane off a compact set are the regions of the sphere without the point at
infinity. -/
theorem preimage_connectedComponentIn (hf : Topology.IsOpenEmbedding f) (hv : range f = {v}ᶜ)
    (hK : IsCompact K) {y : Plane} (hy : y ∉ K) :
    f ⁻¹' connectedComponentIn (f '' K)ᶜ (f y) = connectedComponentIn Kᶜ y := by
  have hfy : f y ∈ (f '' K)ᶜ := fun h => hy (hf.injective.mem_set_image.1 h)
  have hfv : ∀ q, f q ∉ ({v} : Set Sphere) := fun q => hv.subset (mem_range_self q)
  refine Subset.antisymm ?_ ?_
  · have : LocallyConnectedSpace Sphere := ChartedSpace.locallyConnectedSpace Plane _
    have hC := Manifold.isPreconnected_diff_finite (I := 𝓡 2)
      (Module.lt_rank_of_lt_finrank (by simp))
      ((hK.image hf.continuous).isClosed.isOpen_compl.connectedComponentIn (x := f y))
      isPreconnected_connectedComponentIn
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton v)
    refine fun q hq => (hC.preimage_of_isOpenMap hf.injective hf.isOpenMap fun p hp =>
      hv ▸ hp.2).subset_connectedComponentIn ⟨mem_connectedComponentIn hfy, hfv y⟩
        (fun p hp hpK => connectedComponentIn_subset _ _ hp.1 ⟨p, hpK, rfl⟩) ⟨hq, hfv q⟩
  · refine image_subset_iff.1 ((isPreconnected_connectedComponentIn.image f
      hf.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem f (mem_connectedComponentIn hy)) ?_)
    rintro _ ⟨q, hq, rfl⟩ hqK
    exact connectedComponentIn_subset _ _ hq (hf.injective.mem_set_image.1 hqK)

/-- As many regions are incident to a point of the sphere as to the point of the plane. -/
theorem ncard_regionsAt_image (hf : Topology.IsOpenEmbedding f) (hv : range f = {v}ᶜ)
    (hK : IsCompact K) (x : Plane) :
    (regionsAt (f '' K) (f x)).ncard = (regionsAt K x).ncard := by
  have hreg : ∀ R ∈ regionsAt (f '' K) (f x), ∃ y ∉ K,
      f y ∈ R ∧ connectedComponentIn (f '' K)ᶜ (f y) = R := by
    rintro _ ⟨⟨z, hz, rfl⟩, hx⟩
    obtain ⟨_, ⟨y, rfl⟩, hyz⟩ :=
      mem_closure_iff.1 hx (range f) hf.isOpen_range (mem_range_self x)
    exact ⟨y, fun hy => connectedComponentIn_subset _ _ hyz ⟨y, hy, rfl⟩, hyz,
      (connectedComponentIn_eq hyz).symm⟩
  refine ncard_congr (fun R _ => f ⁻¹' R) ?_ ?_ ?_
  · intro R hR
    obtain ⟨y, hy, -, rfl⟩ := hreg R hR
    refine ⟨⟨y, hy, (preimage_connectedComponentIn hf hv hK hy).symm⟩, ?_⟩
    rw [← hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]
    exact hR.2
  · intro R R' hR hR' h
    obtain ⟨y, -, hyR, rfl⟩ := hreg R hR
    obtain ⟨y', -, -, rfl⟩ := hreg R' hR'
    exact (connectedComponentIn_eq (h.subset hyR : f y ∈ connectedComponentIn _ (f y'))).symm
  · rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
    refine ⟨connectedComponentIn (f '' K)ᶜ (f y), ⟨⟨f y, fun h =>
      hy (hf.injective.mem_set_image.1 h), rfl⟩, ?_⟩, preimage_connectedComponentIn hf hv hK hy⟩
    rw [← preimage_connectedComponentIn hf hv hK hy,
      ← hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous] at hx
    exact hx

variable {P : PD} {o : P.Orientation} {k : ℕ} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- As many regions of the sphere as of the plane are incident to a point of a diagram. -/
theorem ncard_regionsAt_stereographic (D : PlaneDiagram k) (v : Sphere) (x : Plane) :
    (regionsAt ((stereographic' 2 v).symm '' ⋃ i, range (D i))
      ((stereographic' 2 v).symm x)).ncard = (regionsAt (⋃ i, range (D i)) x).ncard := by
  have h : (stereographic' 2 v).symm.source = univ := stereographic'_target v
  refine ncard_regionsAt_image (v := v) ((stereographic' 2 v).symm.isOpenEmbedding h) ?_
    (isCompact_iUnion fun i => D.isCompact_range_apply i) x
  rw [← image_univ, ← h, (stereographic' 2 v).symm.image_source_eq_target]
  exact stereographic'_source v

/-- **Nugatory crossings.**  A crossing of a code is nugatory exactly when fewer than four regions
of the sphere off the diagram are incident to it. -/
theorem isNugatory_iff (h : P.IsMarking o D comp par) (v : Sphere) (c : P.Crossing) :
    P.IsNugatory c ↔ (regionsAt ((stereographic' 2 v).symm '' ⋃ i, range (D i))
      ((stereographic' 2 v).symm (D (comp (c, 0)) (par (c, 0))))).ncard < 4 := by
  rw [ncard_regionsAt_stereographic]
  exact NugatoryRegions.isNugatory_iff_ncard_lt h c

/-- **Reduced diagrams.**  A code of a diagram is reduced exactly when four regions of the sphere
off the diagram are incident to every crossing. -/
theorem isReduced_iff (h : P.Presents o D) (v : Sphere) :
    P.IsReduced ↔ ∀ x ∈ D.crossings, (regionsAt ((stereographic' 2 v).symm '' ⋃ i, range (D i))
      ((stereographic' 2 v).symm x)).ncard = 4 := by
  simp_rw [ncard_regionsAt_stereographic]
  exact NugatoryRegions.isReduced_iff_forall_ncard_eq h

end Checks.DiagramRegions

end
