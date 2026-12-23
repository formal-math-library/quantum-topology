/-
The lower faces of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.CanWalls

/-!
# The lower faces of a plane system

An edge of a side `true` reaches the wall of a can under the floors of the slabs. Two such edges
have one face just when the walls are those of one circle and the faces of their discs are on the
same side of it.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.edgeFace_eq_iff`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.edgeFace_ne`
-/

open Set Topology Metric Filter Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {r R : ℝ} {S : X.StateDiscs}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {m : ℕ}
  {Ds : SkeinStructure.Guts.DiscSystem
    (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
  (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
    (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
  (hfr : frontier (X.underBody r R 0) ⊆
    S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)

include hπ in
/-- The face of a point on a side lies in the ball beside the side. -/
theorem face_side_subset_sideBall (i : Fin m) (b : Bool) (w : closedBall (0 : ℂ) 1) :
    Ds.face (Ds.side i b w) ⊆ Ds.sideBall i b := by
  show _ ⊆ connectedComponentIn Ds.cut (Ds.side i b 0)
  rw [connectedComponentIn_eq (range_side_subset_sideBall hπ i b (mem_range_self w))]
  exact connectedComponentIn_mono _ inter_subset_right

include hπ in
/-- The middle point of an edge is in its face. -/
theorem edgePoint_mem_edgeFace (i : Fin m) (b : Bool) (k : Fin (Ds.sides i)) :
    Ds.side i b (Ds.edgePoint i k) ∈ Ds.edgeFace i b k := by
  have := hπ.2.1.t2Space
  exact mem_connectedComponentIn
    ⟨(Ds.slab_mem_iff i _).2 (Ds.edgePoint_mem_edges i k), Ds.side_mem_cut i b _⟩

include hPS hE hround hπ hr hR hfr in
/-- **No face is beside sides of both kinds.** -/
theorem IsPlaneSystem.edgeFace_ne {i i' : Fin m} (k : Fin (Ds.sides i)) (k' : Fin (Ds.sides i')) :
    Ds.edgeFace i true k ≠ Ds.edgeFace i' false k' := by
  intro h
  refine hPS.sideBall_ne hE hround hπ hr hR hfr i i' ?_
  have h1 := face_side_subset_sideBall hπ i true _ (edgePoint_mem_edgeFace hπ i true k)
  have h2 := face_side_subset_sideBall hπ i' false _ (h ▸ edgePoint_mem_edgeFace hπ i true k)
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

include hPS hE hround hπ hr hR hfr in
/-- The walls met by one face beside sides `true` are those of one circle. -/
theorem IsPlaneSystem.circle_eq_of_face_eq {i i' : Fin m} {w w' : closedBall (0 : ℂ) 1}
    {j j' : Fin S.count} {q q' : EuclideanSpace ℝ (Fin 2)} {z z' : ℝ} (hq : q ∈ S.circle j)
    (hq' : q' ∈ S.circle j') (hz : z ∈ Icc (-3 : ℝ) (-(1 / 2)))
    (hz' : z' ∈ Icc (-3 : ℝ) (-(1 / 2)))
    (hw : (π (Ds.side i true w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (lift q z))
    (hw' : (π (Ds.side i' true w') : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (lift q' z'))
    (h : Ds.face (Ds.side i true w) = Ds.face (Ds.side i' true w')) : j = j' := by
  have := hπ.2.1.t2Space
  set g : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  have hgc : Continuous g := continuous_subtype_val.comp hπ.2.2.1
  set A := Ds.face (Ds.side i true w) with hA'
  have hmem : ∀ {i : Fin m} {w : closedBall (0 : ℂ) 1} {j} {q} {z : ℝ}, q ∈ S.circle j →
      z ∈ Icc (-3 : ℝ) (-(1 / 2)) → g (Ds.side i true w) = Knot.stereoInv (lift q z) →
      Ds.side i true w ∈ Ds.face (Ds.side i true w) := by
    intro i w j q z hq hz hw
    refine mem_connectedComponentIn ⟨⟨_, ?_, hw.symm⟩, Ds.side_mem_cut i true w⟩
    exact (S.mem_canSurface_iff one_pos).2
      (Or.inl ⟨S.circle_subset j hq, by linarith [hz.1], by linarith [hz.2]⟩)
  have hsub : ∀ v ∈ A, ∃ Q ∈ S.canSurface (1 / 4) one_pos ∩ X.underBody r R 0,
      Knot.stereoInv Q = g v := by
    intro v hv
    obtain ⟨⟨Q, hQ, hQv⟩, -⟩ := connectedComponentIn_subset _ _ hv
    obtain ⟨Q', hQ', hQ'v⟩ := (hPS.sideBall_over_or_outside hE hround hπ hr hR hfr i).1 v
      (face_side_subset_sideBall hπ i true w hv)
    exact ⟨Q, ⟨hQ, Knot.stereoInv_injective (hQ'v.trans hQv.symm) ▸ hQ'⟩, hQv⟩
  have hA : IsPreconnected (Knot.stereoInv ⁻¹' (g '' A)) :=
    (isPreconnected_connectedComponentIn.image g hgc.continuousOn).preimage_of_isOpenMap
      Knot.stereoInv_injective Knot.isOpenEmbedding_stereoInv.isOpenMap (by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨Q, -, e⟩ := hsub v hv
        exact ⟨Q, e⟩)
  refine S.circle_eq_of_isPreconnected (R := R) (A := Knot.stereoInv ⁻¹' (g '' A)) hr hA ?_
    (q := q) (q' := q') (z := z) (z' := z') ⟨_, hmem hq hz hw, hw⟩
    ⟨_, h ▸ hmem hq' hz' hw', hw'⟩ hq hq' hz hz'
  rintro Q ⟨v, hv, e⟩
  obtain ⟨Q', hQ', e'⟩ := hsub v hv
  exact Knot.stereoInv_injective (e'.trans e) ▸ hQ'

include hPS hE hround hπ hr hR hfr in
/-- **Two edges of sides `true` have one face just when they reach the wall of one circle on one
side of it.** -/
theorem IsPlaneSystem.edgeFace_eq_iff
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos)) (hclear : Eᶜ ⊆ X.clearNhd)
    {i i' : Fin m} {k : Fin (Ds.sides i)} {k' : Fin (Ds.sides i')} {w w' : closedBall (0 : ℂ) 1}
    {j j' : Fin S.count} {q q' : EuclideanSpace ℝ (Fin 2)} {z z' : ℝ}
    (hwk : w ∈ connectedComponentIn (Ds.edges i) (Ds.edgePoint i k))
    (hwk' : w' ∈ connectedComponentIn (Ds.edges i') (Ds.edgePoint i' k'))
    (hq : q ∈ S.circle j) (hq' : q' ∈ S.circle j')
    (hz : z ∈ Ioc (-2 : ℝ) (SkeinStructure.Guts.BoxLeaf.floor (3 / 2)))
    (hz' : z' ∈ Ioc (-2 : ℝ) (SkeinStructure.Guts.BoxLeaf.floor (3 / 2)))
    (hw : (π (Ds.side i true w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (lift q z))
    (hw' : (π (Ds.side i' true w') : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (lift q' z')) :
    Ds.edgeFace i true k = Ds.edgeFace i' true k' ↔
      j = j' ∧ (face i ⊆ S.openDisc j ↔ face i' ⊆ S.openDisc j) := by
  have := hπ.2.1.t2Space
  have e : Ds.edgeFace i true k = Ds.face (Ds.side i true w) :=
    (Ds.face_side_eq true (Ds.edgePoint_mem_edges i k) hwk).symm
  have e' : Ds.edgeFace i' true k' = Ds.face (Ds.side i' true w') :=
    (Ds.face_side_eq true (Ds.edgePoint_mem_edges i' k') hwk').symm
  have hf : SkeinStructure.Guts.BoxLeaf.floor (3 / 2) ≤ -(1 / 2) := by
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed]
    norm_num
  constructor
  · intro h
    refine ⟨hPS.circle_eq_of_face_eq hE hround hπ hr hR hfr hq hq' ⟨by linarith [hz.1],
      hz.2.trans hf⟩ ⟨by linarith [hz'.1], hz'.2.trans hf⟩ hw hw' (e.symm.trans (h.trans e')), ?_⟩
    refine hPS.openDisc_iff_of_sideBall_eq hE hround hπ hr hR hfr ?_ j
    have h1 := face_side_subset_sideBall hπ i true _ (edgePoint_mem_edgeFace hπ i true k)
    have h2 := face_side_subset_sideBall hπ i' true _ (h ▸ edgePoint_mem_edgeFace hπ i true k)
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  · rintro ⟨rfl, hside⟩
    rw [e, e']
    exact hPS.face_side_eq_of_circle hE hround hπ hr hR hfr hF hclear rfl j hq hq' hz hz' hw hw'
      hside

end SkeinStructure.StateSurface.BoxSystem

end
