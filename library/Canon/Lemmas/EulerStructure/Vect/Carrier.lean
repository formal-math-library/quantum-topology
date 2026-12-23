/-
The carrier of a point of a triangulated space.
-/
import Canon.Lemmas.EulerStructure.Vect.SimplexFrame

/-!
# Carriers

The carrier of a point is the set of the vertices at which its barycentric coordinates do not
vanish.  The points with carriers in a family of simplices that contains its faces form a closed
set, and the points whose carriers lie between two given sets of vertices form a preconnected one.

## Main definitions and results

* `EulerVect.coords`, `EulerVect.carrier`: coordinates and carrier.
* `EulerVect.mem_simplex_iff_carrier_subset`, `EulerVect.isClosed_setOf_carrier_mem`.
* `EulerVect.isPreconnected_setOf_carrier_between`.
-/

open Set Metric Function AbstractSimplicialComplex
open scoped Topology

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

/-- The barycentric coordinates of a point. -/
def coords (x : M) : Fin T.numVertices → ℝ :=
  T.toHomeomorph.symm x

/-- The vertices at which the coordinates of a point do not vanish. -/
def carrier (x : M) : Finset (Fin T.numVertices) :=
  Finset.univ.filter fun i => coords T x i ≠ 0

variable {T}

/-- The coordinates of the image of a point of the realisation. -/
theorem coords_toHomeomorph (y : T.complex.stdRealization) :
    coords T (T.toHomeomorph y) = y :=
  congrArg Subtype.val (T.toHomeomorph.symm_apply_apply y)

/-- The coordinates are continuous. -/
theorem continuous_coords : Continuous (coords T) :=
  continuous_subtype_val.comp T.toHomeomorph.symm.continuous

/-- The coordinates determine the point. -/
theorem coords_injective : Injective (coords T) :=
  Subtype.val_injective.comp T.toHomeomorph.symm.injective

/-- A vertex is in the carrier when its coordinate does not vanish. -/
theorem mem_carrier {x : M} {i : Fin T.numVertices} : i ∈ carrier T x ↔ coords T x i ≠ 0 := by
  simp [carrier]

/-- The coordinates lie in the standard simplex. -/
theorem coords_mem_stdSimplex (x : M) : coords T x ∈ stdSimplex ℝ (Fin T.numVertices) :=
  realization_subset_stdSimplex T.complex (T.toHomeomorph.symm x).2

/-- A vertex is in the carrier when its coordinate is positive. -/
theorem mem_carrier_iff_pos {x : M} {i : Fin T.numVertices} :
    i ∈ carrier T x ↔ 0 < coords T x i := by
  rw [mem_carrier]
  exact ⟨fun h => lt_of_le_of_ne ((coords_mem_stdSimplex x).1 i) (Ne.symm h), fun h => h.ne'⟩

/-- The coordinates vanish off a set exactly when the carrier lies in it. -/
theorem carrier_subset_iff {x : M} {s : Finset (Fin T.numVertices)} :
    carrier T x ⊆ s ↔ coords T x ∈ closedFace s := by
  refine ⟨fun h => ⟨coords_mem_stdSimplex x, fun i hi => ?_⟩, fun h i hi => ?_⟩
  · by_contra h0
    exact hi (h (mem_carrier.2 h0))
  · by_contra h0
    exact mem_carrier.1 hi (h.2 i h0)

/-- A point lies in a simplex exactly when its carrier does. -/
theorem mem_simplex_iff_carrier_subset {x : M} {s : Finset (Fin T.numVertices)} :
    x ∈ T.simplex s ↔ carrier T x ⊆ s := by
  rw [carrier_subset_iff]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨_, h, T.toHomeomorph.apply_symm_apply x⟩⟩
  rw [← e, coords_toHomeomorph]
  exact hy

/-- The carrier is not empty. -/
theorem carrier_nonempty (x : M) : (carrier T x).Nonempty := by
  by_contra h
  have h0 := (carrier_subset_iff.1 (Finset.not_nonempty_iff_eq_empty.1 h).le)
  have h1 := h0.1.2
  simp [fun i => h0.2 i (Finset.notMem_empty i)] at h1

/-- The carrier is a simplex. -/
theorem carrier_mem_faces (x : M) : carrier T x ∈ T.faces := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact T.down_closed s hs _ (carrier_subset_iff.2 hx) (carrier_nonempty x)

/-- The points whose carriers lie in a family of simplices which contains their faces form a
closed set. -/
theorem isClosed_setOf_carrier_mem {P : Set (Finset (Fin T.numVertices))}
    (hP : ∀ s ∈ P, ∀ t, t ⊆ s → t.Nonempty → t ∈ P) : IsClosed {x | carrier T x ∈ P} := by
  have e : {x | carrier T x ∈ P} = ⋃ s ∈ P, coords T ⁻¹' closedFace s := by
    ext x
    simp only [mem_iUnion, mem_preimage, ← carrier_subset_iff, exists_prop, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, h, subset_rfl⟩, fun ⟨s, hs, hxs⟩ => hP s hs _ hxs (carrier_nonempty x)⟩
  rw [e]
  exact (Set.toFinite P).isClosed_biUnion fun s _ =>
    (isClosed_closedFace s).preimage continuous_coords

/-- The points whose carriers contain given vertices form an open set. -/
theorem isOpen_setOf_subset_carrier (t : Finset (Fin T.numVertices)) :
    IsOpen {x | t ⊆ carrier T x} := by
  have e : {x | t ⊆ carrier T x} = ⋂ i ∈ t, {x | 0 < coords T x i} := by
    ext x
    simp only [Finset.subset_iff, mem_carrier_iff_pos, mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_coords)

variable [Nonempty M]

/-- The coordinates of a point given by coordinates. -/
theorem coords_extendMap {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace s) : coords T (extendMap T y) = y := by
  have h := extendMap_apply T ⟨y, closedFace_subset_realization _ hs hy⟩
  rw [show extendMap T y = _ from h, coords_toHomeomorph]

/-- The point with the coordinates of a point. -/
theorem extendMap_coords (x : M) : extendMap T (coords T x) = x :=
  (extendMap_apply T _).trans (T.toHomeomorph.apply_symm_apply x)

/-- The extension is continuous on the realisation. -/
theorem continuousOn_extendMap : ContinuousOn (extendMap T) T.complex.stdRealization := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact T.toHomeomorph.continuous.congr fun y => (extendMap_apply T y).symm

/-- The points whose carriers lie between two sets of vertices, the larger one a simplex, form a
preconnected set. -/
theorem isPreconnected_setOf_carrier_between (t : Finset (Fin T.numVertices))
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    IsPreconnected {x | t ⊆ carrier T x ∧ carrier T x ⊆ s} := by
  set C := closedFace s ∩ ⋂ i ∈ t, {y : Fin T.numVertices → ℝ | 0 < y i}
  have hC : Convex ℝ C := (convex_closedFace s).inter (convex_iInter₂ fun i _ =>
    convex_halfSpace_gt (f := fun y : Fin T.numVertices → ℝ => y i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
  have e : {x | t ⊆ carrier T x ∧ carrier T x ⊆ s} = extendMap T '' C := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨coords T x, ⟨carrier_subset_iff.1 h2,
        mem_iInter₂.2 fun i hi => mem_carrier_iff_pos.1 (h1 hi)⟩, extendMap_coords x⟩
    · rintro ⟨y, ⟨hy, hpos⟩, rfl⟩
      have hy' := coords_extendMap hs hy
      refine ⟨fun i hi => mem_carrier_iff_pos.2 ?_, carrier_subset_iff.2 (by rw [hy']; exact hy)⟩
      rw [hy']
      exact mem_iInter₂.1 hpos i hi
  rw [e]
  exact hC.isPreconnected.image _
    (continuousOn_extendMap.mono fun y hy => closedFace_subset_realization _ hs hy.1)

/-- Every simplex is the carrier of some point. -/
theorem exists_carrier_eq {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    ∃ x : M, carrier T x = s := by
  have hc : 0 < (s.card : ℝ) := Nat.cast_pos.2 (T.nonempty_of_mem s hs).card_pos
  set y : Fin T.numVertices → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0 with hy_def
  have hy : y ∈ closedFace s := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
    · simp only [y]
      split_ifs
      · exact inv_nonneg.2 hc.le
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hc.ne']
  refine ⟨extendMap T y, Finset.ext fun i => ?_⟩
  rw [mem_carrier, coords_extendMap hs hy, hy_def]
  simp [hc.ne']

end EulerVect
