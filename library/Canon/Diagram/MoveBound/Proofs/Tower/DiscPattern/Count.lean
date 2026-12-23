/-
The number of points of a cut piece on an edge.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Arcs

/-!
# The points on an edge of a pushed piece

If every crossed edge of a piece leaves a union of convex sets at one of its ends, the crossed edges
on a segment are at most two for each of the sets, one on either side.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.count_le`.
-/

open Set Canon NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower.IsPlacedCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : PatternedComplex}
  {pos : Fin Q.size → E} {K : Geometry.SimplicialComplex ℝ E} {h : E → ℝ} {D : Set E}
  (C : IsPlacedCut Q pos K h D) {ι : Type*} [Fintype ι] {A : ι → Set E}

include C

/-- **At most two points for each of the sets that the crossed edges leave.** -/
theorem count_le (hA : ∀ i, Convex ℝ (A i))
    (hcross : ∀ a ∈ C.piece.faces, a.card = 2 → ∃ u ∈ a, ∃ i, u ∈ A i ∧
      ∀ k, Disjoint (openFace a) (A k)) (d : Fin Q.size) :
    C.count d ≤ 2 * Fintype.card ι := by
  classical
  set g := param Q pos d
  set N := C.nodes (segment ℝ (pos d) (pos (Q.flip d)))
  have hdata : ∀ a : N, ∃ (u v : E) (i : ι), a.1 = {u, v} ∧ g u ≠ g v ∧
      u ∈ segment ℝ (pos d) (pos (Q.flip d)) ∧ v ∈ segment ℝ (pos d) (pos (Q.flip d)) ∧
      u ∈ A i ∧ Disjoint (openFace a.1) (A i) := fun a => by
    obtain ⟨haP, ha₂, haA⟩ := C.mem_nodes.1 a.2
    obtain ⟨u, hu, i, hui, hdis⟩ := hcross _ haP ha₂
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (a.1.erase u).card = 1 by
      rw [Finset.card_erase_of_mem hu, ha₂])
    have hva : v ≠ u ∧ v ∈ a.1 := Finset.mem_erase.1 (hv ▸ Finset.mem_singleton_self v)
    exact ⟨u, v, i, by rw [← Finset.insert_erase hu, hv], fun e => hva.1
      (C.placed.eq_of_param_eq (haA hu) (haA hva.2) e).symm, haA hu, haA hva.2, hui, hdis i⟩
  choose u v i ha hne hu hv hui hdis using hdata
  -- a point between two others is on their edge
  have hbtw : ∀ {p q : E}, p ∈ segment ℝ (pos d) (pos (Q.flip d)) →
      q ∈ segment ℝ (pos d) (pos (Q.flip d)) → ∀ m : ℝ, (g p < m ∧ m < g q) ∨ (g q < m ∧ m < g p) →
        (1 - m) • pos d + m • pos (Q.flip d) ∈ openFace ({p, q} : Finset E) := by
    intro p q hp hq m hm
    obtain ⟨-, hp0, hp1⟩ := C.placed.eq_combo hp
    obtain ⟨-, hq0, hq1⟩ := C.placed.eq_combo hq
    have hmI : m ∈ Icc (0 : ℝ) 1 := by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hx : (1 - m) • pos d + m • pos (Q.flip d) ∈ segment ℝ (pos d) (pos (Q.flip d)) :=
      ⟨1 - m, m, by linarith [hmI.2], hmI.1, sub_add_cancel _ _, rfl⟩
    have hgm := C.placed.param_combo d m
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact C.placed.mem_openFace_pair hp hq hx (by rw [hgm]; exact h1) (by rw [hgm]; exact h2)
    · rw [Finset.pair_comm]
      exact C.placed.mem_openFace_pair hq hp hx (by rw [hgm]; exact h1) (by rw [hgm]; exact h2)
  have hinj : Function.Injective fun a : N => (i a, decide (g (u a) < g (v a))) := by
    intro a b e
    obtain ⟨hi, hs⟩ := Prod.mk.inj e
    replace hs : g (u a) < g (v a) ↔ g (u b) < g (v b) := by simpa using hs
    -- the ends in the set are one
    have hend : ∀ a b : N, i a = i b →
        ¬ (g (u a) < g (u b) ∧ g (u a) < g (v a) ∨ g (u b) < g (u a) ∧ g (v a) < g (u a)) := by
      intro a b hi hab
      have hsub : openFace ({u a, u b} : Finset E) ⊆ A (i a) :=
        (openFace_subset_convexHull _).trans (convexHull_min (by
          simp [Set.insert_subset_iff, hui, hi ▸ hui b]) (hA _))
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨m, hm₁, hm₂⟩ := exists_between (lt_min h1 h2)
        exact Set.disjoint_left.1 (hdis a) (ha a ▸ hbtw (hu a) (hv a) m
            (.inl ⟨hm₁, hm₂.trans_le (min_le_right _ _)⟩))
          (hsub (hbtw (hu a) (hu b) m (.inl ⟨hm₁, hm₂.trans_le (min_le_left _ _)⟩)))
      · obtain ⟨m, hm₁, hm₂⟩ := exists_between (max_lt h1 h2)
        exact Set.disjoint_left.1 (hdis a) (ha a ▸ hbtw (hu a) (hv a) m
            (.inr ⟨(le_max_right _ _).trans_lt hm₁, hm₂⟩))
          (hsub (hbtw (hu a) (hu b) m (.inr ⟨(le_max_left _ _).trans_lt hm₁, hm₂⟩)))
    have h12 := hend a b hi
    have h21 := hend b a hi.symm
    have heq : g (u a) = g (u b) := by
      by_contra hab
      rcases lt_or_gt_of_ne hab with h' | h' <;> rcases lt_or_gt_of_ne (hne a) with ha' | ha'
      · exact h12 (.inl ⟨h', ha'⟩)
      · refine h21 (.inr ⟨h', lt_of_le_of_ne (le_of_not_gt fun h'' => ?_) (hne b).symm⟩)
        exact ha'.not_gt (hs.2 h'')
      · exact h21 (.inl ⟨h', hs.1 ha'⟩)
      · exact h12 (.inr ⟨h', ha'⟩)
    obtain ⟨haP, -, -⟩ := C.mem_nodes.1 a.2
    obtain ⟨hbP, -, -⟩ := C.mem_nodes.1 b.2
    obtain ⟨m, hma, hmb⟩ : ∃ m : ℝ, ((g (u a) < m ∧ m < g (v a)) ∨ (g (v a) < m ∧ m < g (u a))) ∧
        ((g (u b) < m ∧ m < g (v b)) ∨ (g (v b) < m ∧ m < g (u b))) := by
      rcases lt_or_gt_of_ne (hne a) with ha' | ha'
      · obtain ⟨m, h1, h2⟩ := exists_between (lt_min ha' (heq ▸ hs.1 ha'))
        exact ⟨m, .inl ⟨h1, h2.trans_le (min_le_left _ _)⟩,
          .inl ⟨heq ▸ h1, h2.trans_le (min_le_right _ _)⟩⟩
      · have hb' : g (v b) < g (u b) :=
          lt_of_le_of_ne (le_of_not_gt fun h'' => ha'.not_gt (hs.2 h'')) (hne b).symm
        obtain ⟨m, h1, h2⟩ := exists_between (max_lt ha' (heq.symm ▸ hb'))
        exact ⟨m, .inr ⟨(le_max_left _ _).trans_lt h1, h2⟩,
          .inr ⟨(le_max_right _ _).trans_lt h1, heq ▸ h2⟩⟩
    exact Subtype.ext (face_eq_of_mem_openFace (C.piece.mem_faces.1 haP).1
      (C.piece.mem_faces.1 hbP).1 (ha a ▸ hbtw (hu a) (hv a) m hma)
      (ha b ▸ hbtw (hu b) (hv b) m hmb))
  rw [C.count_eq_card, ← Fintype.card_coe]
  exact (Fintype.card_le_of_injective _ hinj).trans (by simp [mul_comm])

end LowDimensionalTopology.Tower.IsPlacedCut
