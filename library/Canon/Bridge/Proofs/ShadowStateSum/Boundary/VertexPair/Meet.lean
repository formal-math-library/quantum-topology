/-
How the corners of the vertices of a shadow meet.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Corner

/-!
# How corners meet

The corners of the vertices and the pieces of the triangles cover the level set.  Two corners meet
only in the fibre of their edge, the disc at its midpoint.

## Main results

* `Canon.ShadowRow.levelSet_eq_corners`: the cover;
* `Canon.ShadowRow.mem_facesAt_of_mem_inter`: two corners.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {v w : E} {t : Finset E} {x : E}
  (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
include hcard

/-- The corners and the pieces of the triangles cover the level set. -/
theorem levelSet_eq_corners :
    levelSet K X = (⋃ v ∈ {v | {v} ∈ (restrict K X).faces}, cornerPiece K X v) ∪
      ⋃ t ∈ {t | t ∈ (restrict K X).faces ∧ t.card = 3}, levelPiece K X t := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (iUnion₂_subset fun v _ x hx =>
    hx.2.elim (fun h => h.1) fun ⟨_, _, h⟩ => h.1) (iUnion₂_subset fun t _ x hx => hx.1))
  rw [levelSet_eq_iUnion hcard] at hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  have hne := (restrict K X).nonempty_of_mem_faces hs
  obtain ⟨v, hvs, hmax⟩ := s.exists_max_image (fun u => bary K u x) hne
  have hv : ({v} : Finset E) ∈ (restrict K X).faces :=
    (restrict K X).down_closed hs (Finset.singleton_subset_iff.2 hvs) (Finset.singleton_nonempty v)
  have h0 := hne.card_pos
  have h3 := hcard s hs
  rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with h | h | h
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton] at hvs
    subst hvs
    exact .inl (mem_biUnion hv (levelPiece_singleton_subset hv hxs))
  · refine .inl (mem_biUnion hv ⟨fun u huX => ?_, .inr ⟨s, ⟨hs, hvs, h⟩, hxs⟩⟩)
    by_cases hus : u ∈ s
    · exact hmax u hus
    · exact (hxs.2.2 u huX hus).trans (hxs.2.1 v hvs)
  · exact .inr (mem_biUnion ⟨hs, h⟩ hxs)

/-- Two corners that meet are those of the ends of an edge, and they meet in its fibre. -/
theorem mem_facesAt_of_mem_inter (hv : {v} ∈ (restrict K X).faces)
    (hw : {w} ∈ (restrict K X).faces) (hne : v ≠ w)
    (hx : x ∈ cornerPiece K X v ∩ cornerPiece K X w) :
    {v, w} ∈ facesAt K X v 2 ∧ x ∈ levelFibre K X {v, w} := by
  have hvX : v ∈ X := hv.2 (Finset.mem_singleton_self v)
  have hwX : w ∈ X := hw.2 (Finset.mem_singleton_self w)
  have heq : bary K v x = bary K w x := le_antisymm (hx.2.1 v hvX) (hx.1.1 w hwX)
  have h8 := lt_bary_of_mem_cornerPiece hcard hv hx.1
  rcases mem_cornerPiece_cases hcard hx.1 with h | ⟨e, he, h, -⟩
  · exact absurd (h.2.2 w hwX (by simpa using hne.symm)) (by rw [← heq]; exact h8.not_ge)
  · have hwe : w ∈ e := mem_of_lt_bary h hwX (heq ▸ h8)
    have hvw : ({v, w} : Finset E) = e := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, he.2.1, hwe]) (by rw [he.2.2, Finset.card_pair hne])
    rw [hvw]
    refine ⟨he, h, fun u hu u' hu' => ?_⟩
    rw [← hvw] at hu hu'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu'
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> simp [heq]

end Canon.ShadowRow

end
