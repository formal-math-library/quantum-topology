/-
Plane systems from slabs along the white discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingPared
import Canon.Knot.StateSurfaceGuts.Proofs.Model.FaceOpen
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.BodyFrontier
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pieces

/-!
# Plane systems exist

Slabs along the faces of the plane, whose heights are the levels of the white discs and whose rims
meet the surface in standard edges, form a plane system in the cut-open exterior: the faces are
relatively open, as the part over the surface is a surface, and the pieces are balls.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_planeSystem_of_slabs`
* `SkeinStructure.StateSurface.BoxSystem.exists_planeSystem`
-/

open Set Topology Metric Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D) (S : X.StateDiscs)
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {r R : ℝ}
  {Y : Type} [TopologicalSpace Y] {π : Y → E} {m : ℕ}

/-- **Slabs along the levels of all faces form a plane system.** -/
theorem exists_planeSystem_of_slabs
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hY : Guts.IsPared
      (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))))
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
    (hfr : frontier (X.underBody r R 0) ⊆
      S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)
    {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → Y} {k : Fin m → ℕ}
    {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))} (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hb : ∀ i p, s i p ∈ TopManifold.boundary 3 Y ↔ ‖(p.1 : ℂ)‖ = 1)
    (hedge : ∀ i p, s i p ∈ π ⁻¹' (Subtype.val ⁻¹'
      (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ↔
        ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ k i).im)
    (hface : ∀ i, X.IsFace (face i)) (hinj : Function.Injective face)
    (hall : ∀ K, X.IsFace K → ∃ i, face i = K)
    (himage : ∀ i t, (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
        (s i '' {p | p.2 = t}) = Knot.stereoInv '' X.levelSet (face i) r R (slabLevel t))
    (hlevel : ∀ i t, InjOn
      (fun z => (π (s i (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) univ) :
    ∃ Ds : Guts.DiscSystem
        (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m,
      Ds.slab = s ∧ Ds.sides = k ∧
      X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face := by
  have := hY.t2Space
  have := hY.connectedSpace
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  have := Guts.locallyConnectedSpace_preimage_surface (isClosed_exterior_allAStateSurface hF)
    (exists_sideChart_allAStateSurface hF hE) hπ
  have hlev : ∀ K, X.IsFace K → Knot.stereoInv '' X.levelSet K r R 0 ⊆
      (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
        ⋃ i, s i '' {q | q.2 = 0} := by
    intro K hK
    obtain ⟨i, rfl⟩ := hall K hK
    have h0 : slabLevel 0 = 0 := by simp [slabLevel]
    rw [show X.levelSet (face i) r R 0 = X.levelSet (face i) r R (slabLevel 0) by rw [h0],
      ← himage i 0]
    exact image_mono (subset_iUnion (fun i => s i '' {q | q.2 = (0 : ℝ)}) i)
  have hYb : (TopManifold.boundary 3 Y).Nonempty := by
    obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 X.isCompact_faceGraph.ne_univ
    obtain ⟨i, -⟩ := hall _ ⟨q, hq, rfl⟩
    exact ⟨s i (⟨1, by simp⟩, 0), (hb _ _).2 (by simp)⟩
  exact ⟨{
      slab := s
      sides := k
      isOpenEmbedding_slab := hs
      disjoint_range := hd
      slab_mem_boundary_iff := hb
      slab_mem_iff := hedge
      nonempty_homeomorph_ball := fun x hx => X.nonempty_homeomorph_closedBall_piece S hF hE
        hround hπ hY.isIrreducible hYb hr hR hfr hs hd hb hlev hx
      face_mem_nhdsWithin := Guts.face_mem_nhdsWithin_of_locallyConnectedSpace hs hd hedge },
    rfl, rfl, hface, hinj, hall, himage, hlevel⟩

/-- **The faces of the plane give a plane system** in a clear exterior with round middle tubes, in
every box that is a room and deep. -/
theorem exists_planeSystem {P : Diagram.PD} {o : P.Orientation} (h : P.Presents o D)
    (hc : P.IsConnected) (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hclear : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hY : Guts.IsPared
      (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))))
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hR' : S.IsDeep R) :
    ∃ (m : ℕ) (Ds : Guts.DiscSystem
        (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m)
      (face : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, Ds.sides i = (X.sideSet (face i)).ncard) ∧
      X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face := by
  obtain ⟨m, face, c, hface, hinj, hall, hce, hd, hb, hedge, himage, hlevel⟩ :=
    exists_planeSlabs h hc hF hE hπ hr hR hR' hclear hround
  obtain ⟨Ds, -, hsides, hsys⟩ := X.exists_planeSystem_of_slabs S hF hE hround hπ hY hr hR
    (X.frontier_underBody_subset S hr hR (by norm_num)) hce hd hb hedge hface hinj hall himage
    hlevel
  exact ⟨m, Ds, face, fun i => congrFun hsides i, hsys⟩

end SkeinStructure.StateSurface.BoxSystem

end
