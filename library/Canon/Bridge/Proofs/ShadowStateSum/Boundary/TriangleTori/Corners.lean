/-
What the corners take from the pieces of the triangles.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Meet

/-!
# Corners and the pieces of triangles

The corners leave of the piece of a triangle exactly its interior.  How two corners meet and how
they cover the level set with the pieces of the triangles is in
`Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Meet`.

## Main results

* `Canon.ShadowRow.mem_cornerPiece_iff_of_triangle`, `Canon.ShadowRow.exists_cornerPiece_iff`: a
  corner and the piece of a triangle;
* `Canon.ShadowRow.disjoint_levelPiece_triangle`: the pieces of two triangles.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {v x : E} {t t' : Finset E}
  (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)

include hcard

/-- The vertex of a corner that meets the piece of a face is in the face. -/
theorem mem_triangle_of_mem_cornerPiece (hv : {v} ∈ (restrict K X).faces)
    (hx : x ∈ cornerPiece K X v) (hxt : x ∈ levelPiece K X t) : v ∈ t :=
  mem_of_lt_bary hxt (hv.2 (Finset.mem_singleton_self v)) (lt_bary_of_mem_cornerPiece hcard hv hx)

/-- The pieces of two triangles are disjoint. -/
theorem disjoint_levelPiece_triangle (ht : t ∈ (restrict K X).faces)
    (ht' : t' ∈ (restrict K X).faces) (hc : t.card = 3) (hc' : t'.card = 3) (hne : t ≠ t') :
    Disjoint (levelPiece K X t) (levelPiece K X t') := by
  refine disjoint_left.2 fun y hy hy' => hne ?_
  have hu := union_mem_restrict ht ht'.2 hy hy'
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
    ((hcard _ hu).trans_eq hc.symm)).trans (Finset.eq_of_subset_of_card_le
      Finset.subset_union_right ((hcard _ hu).trans_eq hc'.symm)).symm

/-- The corner at a vertex of a triangle takes from its piece the points where this vertex has the
most and another has one eighth. -/
theorem mem_cornerPiece_iff_of_triangle (ht : t ∈ (restrict K X).faces) (hc : t.card = 3)
    (hv : v ∈ t) (hx : x ∈ levelPiece K X t) :
    x ∈ cornerPiece K X v ↔
      (∀ u ∈ t, bary K u x ≤ bary K v x) ∧ ∃ u ∈ t, u ≠ v ∧ bary K u x = 1 / 8 := by
  constructor
  · intro hxc
    refine ⟨fun u hu => hxc.1 u (ht.2 hu), ?_⟩
    rcases mem_cornerPiece_cases hcard hxc with h | ⟨e, he, h, -⟩
    · obtain ⟨u, hu⟩ : (t.erase v).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hv, hc]; norm_num)
      rw [Finset.mem_erase] at hu
      exact ⟨u, hu.2, hu.1,
        (h.2.2 u (ht.2 hu.2) (by simpa using hu.1)).antisymm (hx.2.1 u hu.2)⟩
    · obtain ⟨u, hu, hue⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show e.card < t.card by rw [hc, he.2.2]; norm_num)
      exact ⟨u, hu, fun e' => hue (e' ▸ he.2.1), (h.2.2 u (ht.2 hu) hue).antisymm (hx.2.1 u hu)⟩
  · rintro ⟨hle, u, hu, hne, h8⟩
    have hve : v ∈ t.erase u := Finset.mem_erase.2 ⟨hne.symm, hv⟩
    refine ⟨fun w hw => ?_, .inr ⟨t.erase u, ⟨(restrict K X).down_closed ht
      (Finset.erase_subset u t) ⟨v, hve⟩, hve, by rw [Finset.card_erase_of_mem hu, hc]⟩,
      hx.1, fun w hw => hx.2.1 w (Finset.mem_of_mem_erase hw), fun w hwX hw => ?_⟩⟩
    · by_cases hwt : w ∈ t
      · exact hle w hwt
      · exact (hx.2.2 w hw hwt).trans (hx.2.1 v hv)
    · by_cases hwt : w ∈ t
      · obtain rfl : w = u := by_contra fun h => hw (Finset.mem_erase.2 ⟨h, hwt⟩)
        exact h8.le
      · exact hx.2.2 w hwX hwt

/-- The corners take from the piece of a triangle its boundary torus. -/
theorem exists_cornerPiece_iff (ht : t ∈ (restrict K X).faces) (hc : t.card = 3)
    (hx : x ∈ levelPiece K X t) :
    (∃ v, {v} ∈ (restrict K X).faces ∧ x ∈ cornerPiece K X v) ↔
      ∃ u ∈ t, bary K u x = 1 / 8 := by
  constructor
  · rintro ⟨v, hv, hxv⟩
    obtain ⟨-, u, hu, -, h⟩ := (mem_cornerPiece_iff_of_triangle hcard ht hc
      (mem_triangle_of_mem_cornerPiece hcard hv hxv hx) hx).1 hxv
    exact ⟨u, hu, h⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨v, hv, hmax⟩ := t.exists_max_image (fun w => bary K w x) ⟨u, hu⟩
    refine ⟨v, (restrict K X).down_closed ht (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v), (mem_cornerPiece_iff_of_triangle hcard ht hc hv hx).2
        ⟨hmax, u, hu, ?_, h⟩⟩
    rintro rfl
    have hm := lt_meanWeight ht.2 ⟨u, hu⟩ hcard hx
    rw [meanWeight, lt_div_iff₀ (Nat.cast_pos.2 (hc ▸ Nat.succ_pos 2))] at hm
    have := Finset.sum_le_card_nsmul t (fun w => bary K w x) (1 / 8) fun w hw => h ▸ hmax w hw
    rw [nsmul_eq_mul] at this
    linarith

end Canon.ShadowRow

end
