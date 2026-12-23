/-
A triangulated piece as a listed complex with its frontier a sublist.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandStages
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage
import Canon.Manifold3.SphereRecognition.Proofs.ListedGluing

/-!
# Frames of triangulated pieces

The faces of a triangulation that the linear map carries into the frontier, appended to its list,
give a listed complex with the same space in which the frontier is a sublist of boundedly many
members.

## Main results

* `LowDimensionalTopology.Tower.IsBandTriangulation.exists_frame`: the frame.
* `LowDimensionalTopology.Tower.IsBandTriangulation.mem_of_support`: faces stay in the space.
-/

open Set NormalSurfaces NormalSurfaces.Conjugacy
open Manifold3 (tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {B : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {d : ℕ × List (List ℕ)}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}

namespace IsBandTriangulation

/-- A weight with no more labels than a point of the space is one. -/
theorem mem_of_support {u v : Fin (d.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d)
    (hv : v ∈ stdSimplex ℝ (Fin (d.1 + 1))) (huv : ∀ i, u i = 0 → v i = 0) :
    v ∈ tetrahedraSpace d := by
  obtain ⟨m, hm, -, hu0⟩ := mem_tetrahedraSpace.1 hu
  exact mem_tetrahedraSpace.2 ⟨m, hm, hv, fun i hi => huv i (hu0 i hi)⟩

open scoped Classical in
/-- **The frame.**  The space is the piece, and the frontier is the space of a sublist. -/
theorem exists_frame (hP : IsBandTriangulation B X d P) :
    ∃ (L : List (List ℕ)) (e : tetrahedraSpace (d.1, d.2 ++ L) ≃ₜ X),
      L.length ≤ 16 * B ∧ (∀ m ∈ L, m.length ≤ 4 ∧ ∃ M ∈ d.2, m ⊆ M) ∧
      tetrahedraSpace (d.1, d.2 ++ L) = tetrahedraSpace d ∧
      (∀ u, (e u : EuclideanSpace ℝ (Fin 3)) = P u) ∧
      ∀ u, (e u : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔
        u.1 ∈ tetrahedraSpace (d.1, L) := by
  set L : List (List ℕ) := (tetraList d).flatMap fun M =>
    M.sublists.filter fun m => P '' faceSet d.1 m ⊆ frontier X with hL
  have hmem : ∀ {m}, m ∈ L ↔ ∃ M ∈ tetraList d, m.Sublist M ∧
      P '' faceSet d.1 m ⊆ frontier X := fun {m} => by
    simp only [hL, List.mem_flatMap, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
  have hsub : ∀ m ∈ L, m.length ≤ 4 ∧ ∃ M ∈ d.2, m ⊆ M := fun m hm => by
    obtain ⟨M, hM, hmM, -⟩ := hmem.1 hm
    refine ⟨hmM.length_le.trans (length_of_mem_tetraList hP.isList hM).le, ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hM
    exact ⟨k, hk, fun v hv => (mem_sortLabels.1 (hmM.subset hv)).2⟩
  have hspace : tetrahedraSpace (d.1, d.2 ++ L) = tetrahedraSpace d := by
    refine subset_antisymm (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨m, hm, hu1, hu0⟩ := mem_tetrahedraSpace.1 hu
      rcases List.mem_append.1 hm with hm | hm
      · exact mem_tetrahedraSpace.2 ⟨m, hm, hu1, hu0⟩
      · obtain ⟨-, M, hM, hmM⟩ := hsub m hm
        exact mem_tetrahedraSpace.2 ⟨M, hM, hu1, fun i hi => hu0 i fun h => hi (hmM h)⟩
    · obtain ⟨m, hm, hu1, hu0⟩ := mem_tetrahedraSpace.1 hu
      exact mem_tetrahedraSpace.2 ⟨m, List.mem_append_left _ hm, hu1, hu0⟩
  have : CompactSpace (tetrahedraSpace (d.1, d.2 ++ L)) := isCompact_iff_compactSpace.1 (by
    have : tetrahedraSpace (d.1, d.2 ++ L) = ⋃ m ∈ {m | m ∈ d.2 ++ L}, faceSet d.1 m := by
      ext u
      simp only [mem_tetrahedraSpace, mem_iUnion, mem_ofPred_eq, mem_faceSet, exists_prop]
    rw [this]
    refine (List.finite_toSet _).isCompact_biUnion fun m _ => ?_
    refine (isCompact_stdSimplex ℝ _).of_isClosed_subset ?_ fun u hu => (mem_faceSet.1 hu).1
    have : faceSet d.1 m = stdSimplex ℝ (Fin (d.1 + 1)) ∩
        ⋂ i : {i : Fin (d.1 + 1) // (i : ℕ) ∉ m}, {u | u i.1 = 0} := by
      ext u
      simp [mem_faceSet]
    rw [this]
    exact (isClosed_stdSimplex ℝ _).inter
      (isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const))
  let f : tetrahedraSpace (d.1, d.2 ++ L) → X := fun u =>
    ⟨P u, hP.image_eq.subset (mem_image_of_mem P (hspace.subset u.2))⟩
  have hf : Function.Bijective f :=
    ⟨fun u v huv => Subtype.ext (hP.injOn (hspace.subset u.2) (hspace.subset v.2)
      (congrArg Subtype.val huv)), fun y => by
      obtain ⟨u, hu, hy⟩ := hP.image_eq.superset y.2
      exact ⟨⟨u, hspace.superset hu⟩, Subtype.ext hy⟩⟩
  refine ⟨L, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((P.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _), ?_, hsub,
    hspace, fun u => rfl, fun u => ⟨fun hufr => ?_, fun hu => ?_⟩⟩
  · rw [hL, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 16 fun k hk => ?_).trans ?_
    · obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hk
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_sublists, length_of_mem_tetraList hP.isList hM]
    · rw [List.length_map, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left 16 hP.card_tetraList_le
  · obtain ⟨k, hk, hu1, hu0⟩ := mem_tetrahedraSpace.1 (hspace.subset u.2)
    set m := (sortLabels d.1 k).filter fun v =>
      if h : v < d.1 + 1 then u.1 ⟨v, h⟩ ≠ 0 else false with hm
    have hmu : ∀ i : Fin (d.1 + 1), (i : ℕ) ∈ m ↔ u.1 i ≠ 0 := fun i => by
      simp only [hm, List.mem_filter, mem_sortLabels, dif_pos i.2, Fin.eta, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨⟨Nat.le_of_lt_succ i.2, by_contra fun hn => h (hu0 i hn)⟩, h⟩⟩
    refine mem_tetrahedraSpace.2 ⟨m, hmem.2 ⟨_, mem_tetraList.2 ⟨k, hk, rfl⟩,
      List.filter_sublist, ?_⟩, hu1, fun i hi => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hv1, hv0⟩ := mem_faceSet.1 hv
      have hsupp : ∀ i, u.1 i = 0 → v i = 0 := fun i hi => hv0 i fun h => (hmu i).1 h hi
      exact hP.frontier_face _ (hspace.subset u.2) v (mem_of_support (hspace.subset u.2) hv1 hsupp)
        hsupp hufr
    · exact not_not.1 fun h => hi ((hmu i).2 h)
  · obtain ⟨m, hm, hu1, hu0⟩ := mem_tetrahedraSpace.1 hu
    obtain ⟨-, -, -, hfr⟩ := hmem.1 hm
    exact hfr (mem_image_of_mem P (mem_faceSet.2 ⟨hu1, hu0⟩))

end IsBandTriangulation

end LowDimensionalTopology.Tower
