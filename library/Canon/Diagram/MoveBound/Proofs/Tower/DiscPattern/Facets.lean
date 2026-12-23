/-
The facets and edges of a placed complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Placed
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierBlow

/-!
# Facets of a placed complex

Along the rim of a region the edges follow one another from head to tail, glued regions have one
polygon, and two glued regions are in different cells, as a cell is more than one polygon.

## Main results

* `LowDimensionalTopology.Tower.IsPlaced.facet_glue`: glued regions have one polygon.
* `LowDimensionalTopology.Tower.IsPlaced.not_cellSetoid_glue`: a cell is not glued to itself.

This file contains auxiliary lemmas only.
-/

open Set Module NormalSurfaces.Knottedness PatternedComplex StateCircles

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : PatternedComplex}
  {pos : Fin Q.size → E} {d e : Fin Q.size}

/-- The polygon depends on the region alone. -/
theorem facet_congr (h : Q.SameRegion d e) : facet Q pos d = facet Q pos e := by
  rw [facet, facet, regionCorners, regionCorners]
  exact congrArg (fun s => convexHull ℝ (pos '' s))
    (Set.ext fun x => ⟨h.symm.trans, h.trans⟩)

/-- The polytope depends on the cell alone. -/
theorem cellBody_congr (h : Q.cellSetoid d e) : cellBody Q pos d = cellBody Q pos e := by
  rw [cellBody, cellBody, cellCorners, cellCorners]
  exact congrArg (fun s => convexHull ℝ (pos '' s))
    (Set.ext fun x => ⟨Setoid.trans' _ (Setoid.symm' _ h), Setoid.trans' _ h⟩)

/-- The tail of a dart is in its polygon. -/
theorem pos_mem_facet (h : Q.SameRegion d e) : pos e ∈ facet Q pos d :=
  subset_convexHull ℝ _ ⟨e, h, rfl⟩

/-- A polygon lies in the polytope of its cell. -/
theorem facet_subset_cellBody (h : Q.cellSetoid d e) : facet Q pos e ⊆ cellBody Q pos d :=
  convexHull_mono (image_mono fun _ hx => Setoid.trans' _ h (cellSetoid_of_sameRegion hx))

/-- The span of a polygon is that of its corners. -/
theorem vectorSpan_facet :
    vectorSpan ℝ (facet Q pos d) = vectorSpan ℝ (regionCorners Q pos d) := by
  rw [← direction_affineSpan, facet, affineSpan_convexHull, direction_affineSpan]

/-- The span of a polytope is that of its corners. -/
theorem vectorSpan_cellBody :
    vectorSpan ℝ (cellBody Q pos d) = vectorSpan ℝ (cellCorners Q pos d) := by
  rw [← direction_affineSpan, cellBody, affineSpan_convexHull, direction_affineSpan]

/-- A polygon is compact. -/
theorem isCompact_facet : IsCompact (facet Q pos d) :=
  ((Set.toFinite {e | Q.SameRegion d e}).image pos).isCompact_convexHull (𝕜 := ℝ)

/-- A polytope is compact. -/
theorem isCompact_cellBody : IsCompact (cellBody Q pos d) :=
  ((Set.toFinite {e | Q.cellSetoid d e}).image pos).isCompact_convexHull (𝕜 := ℝ)

/-- A segment spans a line. -/
theorem finrank_vectorSpan_segment {p q : E} (h : q ≠ p) :
    finrank ℝ (vectorSpan ℝ (segment ℝ p q)) = 1 := by
  rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
    vectorSpan_pair, vsub_eq_sub]
  exact finrank_span_singleton (sub_ne_zero.2 h.symm)

/-- A point of a set off its intrinsic frontier is in its intrinsic interior. -/
theorem mem_intrinsicInterior_of_notMem_frontier {A : Set E} {x : E} (hx : x ∈ A)
    (hx' : x ∉ intrinsicFrontier ℝ A) : x ∈ intrinsicInterior ℝ A := by
  rw [← intrinsicClosure_sdiff_intrinsicFrontier (𝕜 := ℝ)]
  exact ⟨subset_intrinsicClosure hx, hx'⟩

namespace IsPlaced

variable (h : IsPlaced Q pos)
include h

/-- The next dart of a region starts at the head. -/
theorem pos_next (d : Fin Q.size) : pos (Q.next d) = pos (Q.flip d) := by
  rw [next_apply, h.pos_rot]

/-- A glued dart ends at the tail. -/
theorem pos_flip_glue (hd : Q.kind d = .glued) : pos (Q.flip (Q.glue d)) = pos d := by
  have hd' : Q.kind (Q.next.symm d) = .glued := by
    rw [← Q.kind_eq_of_sameRegion (d := Q.next.symm d) (e := d) ⟨1, by simp⟩]; exact hd
  have h1 := Q.next_glue_next _ hd'
  rw [show Q.rot (Q.flip (Q.next.symm d)) = d by rw [← next_apply, Equiv.apply_symm_apply]] at h1
  rw [← h.pos_rot (Q.flip (Q.glue d)), h1, h.pos_glue _ hd', ← h.pos_next,
    Equiv.apply_symm_apply]

/-- Glued regions have one polygon. -/
theorem facet_glue (d : Fin Q.size) : facet Q pos (Q.glue d) = facet Q pos d := by
  by_cases hd : Q.kind d = .glued
  swap
  · rw [Q.glue_eq_self hd]
  refine congrArg (convexHull ℝ) (subset_antisymm ?_ ?_)
  · rintro _ ⟨e, he, rfl⟩
    have hk := (Q.kind_eq_of_sameRegion he).trans ((Q.kind_glue d).trans hd)
    have he' := sameRegion_glue (by rw [Q.kind_glue]; exact hd) he
    rw [Q.glue_glue] at he'
    refine ⟨Q.next (Q.glue e), he'.trans ⟨1, by simp⟩, ?_⟩
    rw [h.pos_next, h.pos_flip_glue hk]
  · rintro _ ⟨e, he, rfl⟩
    have hk := (Q.kind_eq_of_sameRegion he).trans hd
    refine ⟨Q.next (Q.glue e), (sameRegion_glue hd he).trans ⟨1, by simp⟩, ?_⟩
    rw [h.pos_next, h.pos_flip_glue hk]

/-- An edge is a side of its polygon. -/
theorem segment_subset_facet (he : Q.SameRegion d e) :
    segment ℝ (pos e) (pos (Q.flip e)) ⊆ facet Q pos d :=
  (convex_convexHull ℝ _).segment_subset (pos_mem_facet he)
    (h.pos_next e ▸ pos_mem_facet (he.trans ⟨1, by simp⟩))

/-- A polygon spans a plane. -/
theorem finrank_facet (d : Fin Q.size) : finrank ℝ (vectorSpan ℝ (facet Q pos d)) = 2 := by
  rw [vectorSpan_facet, h.finrank_region]

/-- A polytope spans a space of three dimensions. -/
theorem finrank_cellBody (d : Fin Q.size) :
    finrank ℝ (vectorSpan ℝ (cellBody Q pos d)) = 3 := by
  rw [vectorSpan_cellBody, h.finrank_cell]

/-- A cell is not glued to itself, as it is more than one polygon. -/
theorem not_cellSetoid_glue (hd : Q.kind d = .glued) : ¬ Q.cellSetoid d (Q.glue d) := by
  intro hc
  have hflip : ∀ x, Q.SameRegion d x → Q.SameRegion (Q.glue d) (Q.flip x) := fun x hx => by
    obtain ⟨y, hy⟩ : (openEdge Q pos x).Nonempty :=
      ⟨_, (2⁻¹ : ℝ), 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    have hy' : y ∈ facet Q pos (Q.glue d) := by
      rw [h.facet_glue]
      exact h.segment_subset_facet hx (openSegment_subset_segment ℝ _ _ hy)
    rcases h.region_of_mem_openEdge x (Q.glue d)
      (Setoid.trans' _ (Setoid.symm' _ (cellSetoid_of_sameRegion hx)) hc) ⟨y, hy, hy'⟩ with e | e
    · exact absurd (hx.trans e) (Q.glue_not_sameCycle d hd)
    · exact e.symm
  have hflip' : ∀ x, Q.SameRegion (Q.glue d) x → Q.SameRegion d (Q.flip x) := fun x hx => by
    obtain ⟨y, hy⟩ : (openEdge Q pos x).Nonempty :=
      ⟨_, (2⁻¹ : ℝ), 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    have hy' : y ∈ facet Q pos d := by
      rw [← h.facet_glue]
      exact h.segment_subset_facet hx (openSegment_subset_segment ℝ _ _ hy)
    rcases h.region_of_mem_openEdge x d (Setoid.trans' _
      (Setoid.symm' _ (cellSetoid_of_sameRegion hx)) (Setoid.symm' _ hc)) ⟨y, hy, hy'⟩ with e | e
    · exact absurd (hx.trans e).symm (Q.glue_not_sameCycle d hd)
    · exact e.symm
  have hrot : ∀ x, Q.SameRegion (Q.flip x) (Q.rot x) := fun x => ⟨1, by simp [Q.flip_flip]⟩
  have hle : ∀ x, Q.cellSetoid d x → Q.SameRegion d x ∨ Q.SameRegion (Q.glue d) x := fun x hx =>
    Iff.mp (iff_of_eq (circleSetoid_le
      (r := Setoid.ker fun y => Q.SameRegion d y ∨ Q.SameRegion (Q.glue d) y)
      (fun y => propext ⟨fun hy => hy.elim (fun e => .inr ((hflip y e).trans (hrot y)))
          fun e => .inl ((hflip' y e).trans (hrot y)),
        fun hy => hy.elim
          (fun e => .inr (Q.flip_flip y ▸ hflip _ (e.trans (hrot y).symm)))
          fun e => .inl (Q.flip_flip y ▸ hflip' _ (e.trans (hrot y).symm))⟩)
      (fun y => propext ⟨fun hy => hy.elim (fun e => .inr (hflip y e)) fun e => .inl (hflip' y e),
        fun hy => hy.elim (fun e => .inr (Q.flip_flip y ▸ hflip _ e))
          fun e => .inl (Q.flip_flip y ▸ hflip' _ e)⟩) hx))
      (Or.inl (Equiv.Perm.SameCycle.refl _ _))
  have hsub : cellCorners Q pos d ⊆ facet Q pos d := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hle x hx with e | e
    · exact pos_mem_facet e
    · exact h.facet_glue d ▸ pos_mem_facet e
  have h3 := h.finrank_cell d
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ (facet Q pos d)) :=
    FiniteDimensional.of_finrank_pos (by rw [h.finrank_facet]; norm_num)
  have := Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  rw [h.finrank_facet] at this
  omega

end IsPlaced

end LowDimensionalTopology.Tower
