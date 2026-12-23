/-
The tetrahedra of a listed manifold at a face and around an edge.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EdgeStar

/-!
# Faces and edges of a listed manifold

If the space of a list of tetrahedra is a three-manifold, a face lies in at most two of them, a
point of the boundary lies in a face of one, and the tetrahedra around an edge are joined through
faces at the edge.

## Main results

* `LowDimensionalTopology.Tower.card_tetrahedra_at_face_le`.
* `LowDimensionalTopology.Tower.card_tetrahedra_eq_degree`.
* `LowDimensionalTopology.Tower.exists_boundary_face`, `LowDimensionalTopology.Tower.mem_edgeSet_of_face`.
* `LowDimensionalTopology.Tower.reflTransGen_around_edge`.
-/

open Set Function NormalSurfaces Manifold3
open Canon (unitVertex topFaces mem_topFaces)
open Canon.TriangleSurface (degree boundaryTriangles mem_boundaryTriangles)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  (hd : IsTetrahedronList d)
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
include hd hV

/-- The label sets of the members are those of the placed tetrahedra. -/
theorem exists_member_iff_image (q : Finset (Fin (d.1 + 1))) :
    (∃ l ∈ d.2, q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l) ↔
      ∃ t, q = Finset.univ.image (V t) := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hV hl
    refine ⟨t, ?_⟩
    ext v
    simpa [eq_comm] using (ht v).symm
  · rintro ⟨t, rfl⟩
    obtain ⟨k, hk, e⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) t.isLt)
    refine ⟨k, hk, ?_⟩
    ext v
    have h := mem_range_label_iff hd hV t v
    rw [← e, mem_sortLabels] at h
    simpa [eq_comm, Nat.lt_succ_iff.1 v.isLt] using h

variable (hinj : ∀ t, Injective (V t)) (hne : ∀ t u, range (V t) = range (V u) → t = u)
include hinj hne

omit hd hV hinj in
/-- Tetrahedra with the same label set are the same. -/
theorem injective_image_label : Injective fun t => Finset.univ.image (V t) := fun t u h => by
  refine hne t u ?_
  simpa using congrArg (fun s : Finset (Fin (d.1 + 1)) => (s : Set (Fin (d.1 + 1)))) h

omit hne in
/-- The largest faces of the complex of the members are the tetrahedra. -/
theorem mem_topFaces_iff
    (hK : (spanComplex {q : Finset (Fin (d.1 + 1)) | ∃ l ∈ d.2,
      q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l}).faces.Finite)
    {p : Finset (Fin (d.1 + 1) → ℝ)} :
    p ∈ topFaces hK 3 ↔ ∃ t, (Finset.univ.image (V t)).map unitVertex = p := by
  have hcard : ∀ t, (Finset.univ.image (V t)).card = 4 := fun t => by
    rw [Finset.card_image_of_injective _ (hinj t), Finset.card_univ, Fintype.card_fin]
  rw [mem_topFaces]
  constructor
  · rintro ⟨⟨s, ⟨-, q, hq, hsq⟩, rfl⟩, h4⟩
    obtain ⟨t, rfl⟩ := (exists_member_iff_image hd hV q).1 hq
    rw [Finset.card_map] at h4
    exact ⟨t, by rw [Finset.eq_of_subset_of_card_le hsq (by rw [hcard t, h4])]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨map_mem_faces_spanComplex.2
      ⟨Finset.card_pos.1 (by rw [hcard t]; norm_num), _,
        (exists_member_iff_image hd hV _).2 ⟨t, rfl⟩, subset_rfl⟩,
      by rw [Finset.card_map, hcard t]⟩

/-- The placed tetrahedra at a set of labels are the sets of four labels over it. -/
theorem card_tetrahedra_eq_degree (w : Finset (Fin (d.1 + 1))) :
    (Finset.univ.filter fun t => w ⊆ Finset.univ.image (V t)).card =
      degree (Haken.quadSets d) w := by
  classical
  rw [degree, ← Finset.card_image_of_injective _ (injective_image_label hne)]
  congr 1
  ext q
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Haken.quadSets,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨t, hwt, rfl⟩
    refine ⟨⟨⟨_, List.getElem_mem (l := tetraList d) t.isLt, ?_⟩, ?_⟩, hwt⟩
    · ext v
      simpa [eq_comm] using (mem_range_label_iff hd hV t v).symm
    · rw [Finset.card_image_of_injective _ (hinj t), Finset.card_univ, Fintype.card_fin]
  · rintro ⟨⟨⟨l, hl, rfl⟩, -⟩, hwq⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
    have he : Finset.univ.image (V ⟨i, hi⟩) =
        Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ (tetraList d)[i] := by
      ext v
      simpa [eq_comm] using mem_range_label_iff hd hV ⟨i, hi⟩ v
    exact ⟨⟨i, hi⟩, he ▸ hwq, he⟩

variable (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
include hman

/-- The tetrahedra at a face are two at most. -/
theorem card_tetrahedra_at_face_le {w : Finset (Fin (d.1 + 1))} (hw : w.card = 3) :
    (Finset.univ.filter fun t => w ⊆ Finset.univ.image (V t)).card ≤ 2 := by
  classical
  by_contra! hlt
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (lt_trans two_pos hlt)
  have hK := finite_faces_spanComplex (F := {q : Finset (Fin (d.1 + 1)) | ∃ l ∈ d.2,
    q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l})
  have hX := hman.toOther.of_homeomorph
    (Homeomorph.setCongr (space_spanComplex_members (d := d))).symm
  refine hlt.not_ge (le_trans ?_ (Canon.card_filter_topFaces_le_two hK hX
    (map_mem_faces_spanComplex.2 ⟨Finset.card_pos.1 (by omega), _,
      (exists_member_iff_image hd hV _).2 ⟨t, rfl⟩, (Finset.mem_filter.1 ht).2⟩)
    (by rw [Finset.card_map, hw])))
  refine Finset.card_le_card_of_injOn (fun u => (Finset.univ.image (V u)).map unitVertex)
    (fun u hu => ?_)
    ((Finset.map_injective _).comp (injective_image_label hne)).injOn
  rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
  exact ⟨(mem_topFaces_iff hd hV hinj hK).2 ⟨u, rfl⟩, Finset.map_subset_map.2 hu.2⟩

/-- **A point of the boundary lies in a face of one tetrahedron.** -/
theorem exists_boundary_face {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ edgeSet (tetrahedraSpace d)) :
    ∃ w : Finset (Fin (d.1 + 1)), w.card = 3 ∧
      (Finset.univ.filter fun t => w ⊆ Finset.univ.image (V t)).card = 1 ∧
      ∀ v, z v ≠ 0 → v ∈ w := by
  classical
  rw [edgeSet, Haken.image_boundary_eq_sideSpace hman, space_spanComplex, mem_iUnion₂] at hz
  obtain ⟨w, hw, hzw⟩ := hz
  obtain ⟨h3, hdeg⟩ := mem_boundaryTriangles.1 (Finset.mem_coe.1 hw)
  refine ⟨w, h3, ?_, fun v hv => by_contra fun h => hv (hzw.2 v h)⟩
  exact (card_tetrahedra_eq_degree hd hV hinj hne w).trans hdeg

/-- **A face of one tetrahedron is in the boundary.** -/
theorem mem_edgeSet_of_face {w : Finset (Fin (d.1 + 1))} (hw : w.card = 3)
    (h1 : (Finset.univ.filter fun t => w ⊆ Finset.univ.image (V t)).card = 1)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d) (hsupp : ∀ v, z v ≠ 0 → v ∈ w) :
    z ∈ edgeSet (tetrahedraSpace d) := by
  classical
  rw [edgeSet, Haken.image_boundary_eq_sideSpace hman, space_spanComplex, mem_iUnion₂]
  obtain ⟨l, -, hstd, -⟩ := mem_iUnion₂.1 hz
  exact ⟨w, Finset.mem_coe.2 (mem_boundaryTriangles.2
    ⟨hw, (card_tetrahedra_eq_degree hd hV hinj hne w).symm.trans h1⟩), hstd,
    fun v hv => by_contra fun h => hv (hsupp v h)⟩

/-- **The tetrahedra around an edge are joined through faces at it.** -/
theorem reflTransGen_around_edge {a b : Fin (d.1 + 1)} (hab : a ≠ b)
    {t u : Fin (tetraList d).length} (hat : a ∈ range (V t)) (hbt : b ∈ range (V t))
    (hau : a ∈ range (V u)) (hbu : b ∈ range (V u)) :
    Relation.ReflTransGen (fun t u => ∃ w : Finset (Fin (d.1 + 1)), w.card = 3 ∧ a ∈ w ∧ b ∈ w ∧
      w ⊆ Finset.univ.image (V t) ∧ w ⊆ Finset.univ.image (V u)) t u := by
  classical
  have hK := finite_faces_spanComplex (F := {q : Finset (Fin (d.1 + 1)) | ∃ l ∈ d.2,
    q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l})
  have hX := hman.toOther.of_homeomorph
    (Homeomorph.setCongr (space_spanComplex_members (d := d))).symm
  have he : ({a, b} : Finset (Fin (d.1 + 1))).map unitVertex =
      {unitVertex a, unitVertex b} := by simp [Finset.map_insert]
  have hsub : ∀ {v}, a ∈ range (V v) → b ∈ range (V v) →
      ({unitVertex a, unitVertex b} : Finset (Fin (d.1 + 1) → ℝ)) ⊆
        (Finset.univ.image (V v)).map unitVertex := fun {v} ha hb => by
    rw [← he, Finset.map_subset_map]
    simpa [Finset.insert_subset_iff] using ⟨ha, hb⟩
  have hwalk := Canon.reflTransGen_adjAround_edge hK hX (unitVertex.injective.ne hab)
    (he ▸ map_mem_faces_spanComplex.2 ⟨Finset.insert_nonempty a _, _,
      (exists_member_iff_image hd hV _).2 ⟨t, rfl⟩,
      by simpa [Finset.insert_subset_iff] using ⟨hat, hbt⟩⟩)
    ((mem_topFaces_iff hd hV hinj hK).2 ⟨t, rfl⟩) (hsub hat hbt)
    ((mem_topFaces_iff hd hV hinj hK).2 ⟨u, rfl⟩) (hsub hau hbu)
  suffices h : ∀ p, Relation.ReflTransGen (Canon.AdjAround (spanComplex {q | ∃ l ∈ d.2,
      q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l}) 3 {unitVertex a, unitVertex b})
      ((Finset.univ.image (V t)).map unitVertex) p →
      ∀ v, (Finset.univ.image (V v)).map unitVertex = p → Relation.ReflTransGen (fun t u =>
        ∃ w : Finset (Fin (d.1 + 1)), w.card = 3 ∧ a ∈ w ∧ b ∈ w ∧
          w ⊆ Finset.univ.image (V t) ∧ w ⊆ Finset.univ.image (V u)) t v from h _ hwalk u rfl
  intro p hp
  induction hp with
  | refl =>
    intro v hv
    rw [injective_image_label hne (Finset.map_injective _ hv)]
  | @tail p q _ hpq ih =>
    obtain ⟨⟨hpK, hp', hpc⟩, ⟨-, hq', -⟩, hcard⟩ := hpq
    obtain ⟨v₀, rfl⟩ := (mem_topFaces_iff hd hV hinj hK).1 ((mem_topFaces hK).2 ⟨hpK, hpc⟩)
    intro v hv
    refine (ih v₀ rfl).tail ⟨Finset.univ.image (V v₀) ∩ Finset.univ.image (V v), ?_, ?_, ?_,
      Finset.inter_subset_left, Finset.inter_subset_right⟩
    · rw [← hcard, ← hv, ← Finset.map_inter, Finset.card_map]
    all_goals
      rw [← hv, ← he, Finset.map_subset_map] at hq'
      rw [← he, Finset.map_subset_map] at hp'
    · exact Finset.mem_inter.2 ⟨hp' (by simp), hq' (by simp)⟩
    · exact Finset.mem_inter.2 ⟨hp' (by simp), hq' (by simp)⟩

end LowDimensionalTopology.Tower
