import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarCells
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SplitFrontier

/-!
# Values which split a changed level

Values `P₁`, `P₂` split the level of `Q` with the sign at `u` changed when they have its sizes,
`P₁` is it with the sign changed where `P₂` is positive, there it is negative, and no edge
changes sign for both. Then the positive vertices split its frontier, and the sides of `P₁` are
those of the changed values with the nonnegative side of `P₂` moved over.

* `Canon.Ends.IsSplitValues`: the values.
* `Canon.Ends.IsSplitValues.isSplit`: the split frontier.
* `Canon.Ends.IsSplitValues.sides`: the sides and levels.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K : SimplicialComplex ℝ E} {Q P₁ P₂ : E → ℝ} {u : E}

/-- The values `P₁`, `P₂` split the level of `Q` with the sign at `u` changed. -/
structure IsSplitValues (K : SimplicialComplex ℝ E) (Q : E → ℝ) (u : E) (P₁ P₂ : E → ℝ) :
    Prop where
  ne_zero : ∀ s ∈ K.faces, ∀ w ∈ s, changedSign Q u w ≠ 0
  value₁ : ∀ s ∈ K.faces, ∀ w ∈ s,
    P₁ w = if 0 < P₂ w then -changedSign Q u w else changedSign Q u w
  abs₂ : ∀ s ∈ K.faces, ∀ w ∈ s, |P₂ w| = |changedSign Q u w|
  not_both : ∀ a b, ({a, b} : Finset E) ∈ K.faces →
    ¬ ((0 < P₁ a ↔ ¬ 0 < P₁ b) ∧ (0 < P₂ a ↔ ¬ 0 < P₂ b))
  neg_of_pos : ∀ s ∈ K.faces, ∀ w ∈ s, 0 < P₂ w → changedSign Q u w < 0

namespace IsSplitValues

variable (h : IsSplitValues K Q u P₁ P₂)
include h

/-- The new values vanish at no vertex. -/
theorem ne_zero' {s : Finset E} (hs : s ∈ K.faces) {w : E} (hw : w ∈ s) :
    P₁ w ≠ 0 ∧ P₂ w ≠ 0 := by
  have h0 := h.ne_zero s hs w hw
  refine ⟨?_, fun h2 ↦ h0 ?_⟩
  · rw [h.value₁ s hs w hw]
    split_ifs <;> simpa
  · have := h.abs₂ s hs w hw
    rw [h2, abs_zero, eq_comm, abs_eq_zero] at this
    exact this

/-- On a face either the second values are minus the changed ones and the first positive, or the
first are the changed ones and the second negative. -/
theorem values_cases {s : Finset E} (hs : s ∈ K.faces) :
    ((∃ w ∈ s, 0 < P₂ w) ∧ ∀ w ∈ s, P₂ w = -changedSign Q u w ∧ 0 < P₁ w) ∨
      ∀ w ∈ s, P₁ w = changedSign Q u w ∧ P₂ w < 0 := by
  by_cases hp : ∃ w ∈ s, 0 < P₂ w
  · refine .inl ⟨hp, fun w hw ↦ ?_⟩
    obtain ⟨a, ha, ha2⟩ := hp
    have hw0 := h.ne_zero' hs hw
    by_cases hw2 : 0 < P₂ w
    · have hneg := h.neg_of_pos s hs w hw hw2
      refine ⟨?_, ?_⟩
      · rw [← abs_of_pos hw2, h.abs₂ s hs w hw, abs_of_neg hneg]
      · rw [h.value₁ s hs w hw, if_pos hw2]
        linarith
    · have hedge : ({a, w} : Finset E) ∈ K.faces := K.down_closed hs
        (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)
      have ha1 : 0 < P₁ a := by
        rw [h.value₁ s hs a ha, if_pos ha2]
        linarith [h.neg_of_pos s hs a ha ha2]
      have hw1 : 0 < P₁ w := by_contra fun hn ↦ h.not_both a w hedge
        ⟨iff_of_true ha1 hn, iff_of_true ha2 hw2⟩
      refine ⟨?_, hw1⟩
      have hv := h.value₁ s hs w hw
      rw [if_neg hw2] at hv
      have := h.abs₂ s hs w hw
      rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hw2) hw0.2), abs_of_pos (hv ▸ hw1)] at this
      linarith
  · push Not at hp
    exact .inr fun w hw ↦ ⟨by rw [h.value₁ s hs w hw, if_neg (hp w hw).not_gt],
      lt_of_le_of_ne (hp w hw) (h.ne_zero' hs hw).2⟩

/-- The positive vertices split the frontier. -/
theorem isSplit (hK : K.faces.Finite) :
    IsFrontierSplit (topFaces hK 3) (posVertices K (changedSign Q u) hK) (posVertices K P₁ hK)
      (posVertices K P₂ hK) := by
  refine ⟨fun q hq w hw h2 h' ↦ ?_, fun q hq w hw ↦ ?_, fun q hq hm w hw ↦ ?_⟩
  · exact (h.neg_of_pos q ((mem_topFaces hK).1 hq).1 w hw (mem_posVertices.1 h2).2).not_gt
      (mem_posVertices.1 h').2
  · have hq' := ((mem_topFaces hK).1 hq).1
    simp only [mem_posVertices, show ∃ s ∈ K.faces, w ∈ s from ⟨q, hq', hw⟩, true_and]
    rcases h.values_cases hq' with ⟨-, hall⟩ | hall
    · obtain ⟨h2, h1⟩ := hall w hw
      refine iff_of_true h1 ?_
      rcases (h.ne_zero q hq' w hw).lt_or_gt with hlt | hgt
      exacts [.inr (by linarith), .inl hgt]
    · obtain ⟨h1, h2⟩ := hall w hw
      simp [h1, h2.not_gt]
  · have hq' := ((mem_topFaces hK).1 hq).1
    refine mem_posVertices.2 ⟨⟨q, hq', hw⟩, ?_⟩
    obtain ⟨a, ha⟩ := hm.1
    rw [Finset.mem_inter, mem_posVertices] at ha
    rcases h.values_cases hq' with ⟨-, hall⟩ | hall
    · exact (hall w hw).2
    · exact absurd ha.2.2 (hall a ha.1).2.not_gt

/-- At a point either the second map is minus the changed one and the first is positive, or the
first is the changed one and the second negative. -/
theorem vertexMap_cases {y : E} (hy : y ∈ K.space) :
    (vertexMap K P₂ y = -vertexMap K (changedSign Q u) y ∧ 0 < vertexMap K P₁ y) ∨
      (vertexMap K P₁ y = vertexMap K (changedSign Q u) y ∧ vertexMap K P₂ y < 0) := by
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy
  have hys' := openFace_subset_convexHull s hys
  have hne := K.nonempty_of_mem_faces hs
  simp only [vertexMap_eq_sum hs hys', smul_eq_mul]
  have hpos : ∀ w ∈ s, 0 < bary K w y := fun w hw ↦ (bary_pos_iff hs hys w).2 hw
  rcases h.values_cases hs with ⟨-, hall⟩ | hall
  · refine .inl ⟨?_, Finset.sum_pos (fun w hw ↦ mul_pos (hpos w hw) (hall w hw).2) hne⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w hw ↦ by rw [(hall w hw).1, mul_neg]
  · exact .inr ⟨Finset.sum_congr rfl fun w hw ↦ by rw [(hall w hw).1],
      Finset.sum_neg (fun w hw ↦ mul_neg_of_pos_of_neg (hpos w hw) (hall w hw).2) hne⟩

/-- The sides and the levels of the split values. -/
theorem sides :
    nonnegSet K P₁ = nonnegSet K (changedSign Q u) ∪ nonnegSet K P₂ ∧
    nonposSet K (changedSign Q u) = nonposSet K P₁ ∪ nonnegSet K P₂ ∧
    Disjoint (nonposSet K P₁) (nonnegSet K P₂) ∧
    nonnegSet K (changedSign Q u) ∩ nonnegSet K P₂ = levelSet K P₂ ∧
    levelSet K (changedSign Q u) = levelSet K P₁ ∪ levelSet K P₂ := by
  refine ⟨?_, ?_, disjoint_left.2 fun y h1 h2 ↦ ?_, ?_, ?_⟩
  rotate_left 2
  · rcases h.vertexMap_cases h1.1 with ⟨a, b⟩ | ⟨a, b⟩
    exacts [h1.2.not_gt b, h2.2.not_gt b]
  all_goals
    ext y
    by_cases hy : y ∈ K.space
    · simp only [nonnegSet, nonposSet, levelSet, mem_union, mem_inter_iff, mem_ofPred_eq, hy,
        true_and]
      rcases h.vertexMap_cases hy with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> intro hyp <;>
        first
          | (left; linarith)
          | (right; linarith)
          | linarith
          | (rcases hyp with hyp | hyp <;> linarith)
          | (constructor <;> linarith)
          | (rcases le_total (vertexMap K (changedSign Q u) y) 0 with hle | hle <;>
              first | (left; linarith) | (right; linarith))
    · simp [nonnegSet, nonposSet, levelSet, hy]

end IsSplitValues

end Canon.Ends
