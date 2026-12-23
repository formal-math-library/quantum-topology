/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.DoublePattern

/-!
# The slits of the double of a segment

On the closed segment the boundary of the page consists of the sides of the slits and the two
poles.  The sides of the slits are exactly where the weight that moves vanishes; the poles are on
the edge of the segment.  So the collar is pinched exactly over the boundary inside the segment.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.moved_eq_zero_iff`: the weight that moves vanishes exactly at
  the points of the boundary inside the segment.
-/

open Set Function
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex weight spread rimEdges OnEdge)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- A point of the first stage of the book is on the boundary exactly with weights on an edge of
the rim or of a slit. -/
theorem book_notMem_innerPage_iff (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) :
    (bookSchedule w).tri 0 i q ∉ innerPage n ↔
      (∃ e ∈ rimEdges n, weight (rowCorners n) i q e.1 + weight (rowCorners n) i q e.2 = 1) ∨
        ∃ k, weight (rowCorners n) i q (.leftEnd k) +
          weight (rowCorners n) i q (.rightEnd k) = 1 := by
  rw [tri_zero_eq, ← Model.isBound_iff_notMem]
  have hW : weight (fun j => anticlockwise (after (rowTable n) ((bookFlips w).take 0) j)) i
      (stdSimplex.map (turnover (rowTable n i).2) q) = weight (rowCorners n) i q :=
    weight_anticlockwise i q
  simp only [Model.IsBound, OnEdge, hW]

namespace Segment

variable (s : Segment n)

/-- A pole of the page is not inside the segment. -/
theorem one_le_gauge_of_pole {x : Index n} {q : stdSimplex ℝ (Fin 3)} (t : Bool)
    (h : ∀ v, weight (turnedRow n) (number n x) q v =
      if v = (bif t then Vertex.top else .bottom) then 1 else 0)
    (hx : ∀ g b, x = .inr (.inl (g, b)) → q 0 = 0 ∨ q 2 = 0) :
    1 ≤ s.gauge (s.coord ((turnedLayering w).tri 0 (number n x) q)) := by
  have e : (turnedLayering w).tri 0 (number n x) q = (turnedLayering w).tri 0
      (number n (.inr (.inr t))) (stdSimplex.vertex (bif t then 2 else 0)) := by
    refine tri_eq_of_turnedWeight_eq w hx (fun g b e => by simp at e) (fun k => Or.inl ?_)
      (funext fun v => ?_)
    · cases t <;> simp [h]
    · rw [h]
      cases t <;> simp [Model.weight, turnedRow, turnedCorners, stdSimplex.vertex, Pi.single_apply,
        Fin.sum_univ_three, eq_comm]
  rw [e]
  refine not_lt.1 fun hlt => (notMem_segmentOpen_iff w).2
    ⟨_, corner_notMem_segmentTriangles, mem_range_self _⟩ ((s.mem_segmentOpen_iff w _).2 hlt)

/-- A point of a cell without weight at the bottom and the top is on the side of its slit. -/
theorem notMem_innerPage_of_moved_eq_zero (c : s.Cell) {q : stdSimplex ℝ (Fin 3)}
    (h₀ : (s.cellCorner false c).elim 0 (fun l => q l) = 0)
    (h₁ : (s.cellCorner true c).elim 0 (fun l => q l) = 0) :
    (turnedLayering w).tri 0 (number n (s.index c)) q ∉ innerPage n ∧
      s.gauge (s.coord ((turnedLayering w).tri 0 (number n (s.index c)) q)) < 1 := by
  have hq := Model.sum_simplex q
  have hsum : weight (turnedRow n) (number n (s.index c)) q (.leftEnd (s.slot c.1)) +
      weight (turnedRow n) (number n (s.index c)) q (.rightEnd (s.slot c.1)) = 1 := by
    simp only [Model.weight, s.turnedRow_index, Fin.sum_univ_three]
    rcases c with ⟨j, (_ | _) | (_ | _)⟩ <;>
      simp [cellCorner, cellCorners] at h₀ h₁ ⊢ <;> linarith
  refine ⟨?_, s.gauge_lt_one_of_end w c.1 ?_⟩
  · obtain ⟨z, r, e, hz⟩ := exists_book w (s.index c) q
    rw [e, book_notMem_innerPage_iff]
    refine Or.inr ⟨s.slot c.1, ?_⟩
    rcases hz with ⟨-, -, hW⟩ | ⟨g, b, d, hc, -, hW⟩
    · rwa [hW]
    · rw [hW]
      rw [hc, turnedWeight_gap] at hsum
      suffices foldCoords (halfLift b q) = halfLift b q by rwa [this]
      obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply (halfLift b q)
      have hm : min (halfLift b q 0) (halfLift b q 3) = 0 := by
        have hy : halfLift b q 0 = q 0 := by
          cases b
          · exact stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 0
          · exact stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 0
        have hq0 : q 0 = 0 := by
          rcases c with ⟨j, κ | β⟩
          · simp [index] at hc
          · simpa [cellCorner] using h₀
        rw [hy, hq0]
        exact min_eq_left ((halfLift b q).2.1 3)
      refine stdSimplex.ext (funext fun m => ?_)
      fin_cases m <;> simp [f₀, f₁, f₂, f₃, hm]
  · by_contra h
    push Not at h
    rw [h.1, h.2] at hsum
    norm_num at hsum

/-- Inside the segment a point of the boundary is on the side of a slit. -/
theorem moved_eq_zero_of_notMem_innerPage (c : s.Cell) {q : stdSimplex ℝ (Fin 3)}
    (hb : (turnedLayering w).tri 0 (number n (s.index c)) q ∉ innerPage n)
    (hg : s.gauge (s.coord ((turnedLayering w).tri 0 (number n (s.index c)) q)) < 1) :
    (s.cellCorner false c).elim 0 (fun l => q l) = 0 ∧
      (s.cellCorner true c).elim 0 (fun l => q l) = 0 := by
  obtain ⟨z, r, e, hz⟩ := exists_book w (s.index c) q
  have hq := Model.sum_simplex q
  have hq0 : ∀ l, (0 : ℝ) ≤ q l := q.2.1
  rw [e, book_notMem_innerPage_iff] at hb
  have pole : ∀ t : Bool, q (bif t then 2 else 0) = 1 →
      s.cellCorners c (bif t then 2 else 0) = (bif t then Vertex.top else .bottom) → False := by
    intro t h1 hv
    refine absurd
        (s.one_le_gauge_of_pole w (x := s.index c) (q := q) t (fun v => ?_) fun g b _ => ?_)
      (not_le.2 hg)
    · simp only [Model.weight, s.turnedRow_index, Fin.sum_univ_three]
      cases t <;> simp only [cond_true, cond_false] at h1 hv <;>
        simp [hv, h1, eq_comm (a := v),
          show q 1 = 0 by linarith [hq0 0, hq0 1, hq0 2]] <;>
        (intros; linarith [hq0 0, hq0 1, hq0 2])
    · cases t <;> simp only [cond_true, cond_false] at h1
      · exact Or.inr (by linarith [hq0 0, hq0 1, hq0 2])
      · exact Or.inl (by linarith [hq0 0, hq0 1, hq0 2])
  rcases hz with ⟨hne, -, hW⟩ | ⟨g, b, d, hc, -, hW⟩
  · rw [hW] at hb
    rcases c with ⟨j, κ | β⟩
    swap
    · exact absurd rfl (hne _ _)
    simp only [Model.weight, s.turnedRow_index, Fin.sum_univ_three] at hb
    rcases hb with ⟨v, hv, hb⟩ | ⟨k, hb⟩
    · simp only [rimEdges, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> cases κ <;>
        simp [cellCorners] at hb <;>
        first
          | exact (pole false (by simp; linarith) (by simp [cellCorners])).elim
          | exact (pole true (by simp; linarith) (by simp [cellCorners])).elim
    · cases κ <;> by_cases hk : s.slot j = k <;>
        simp [cellCorners, cellCorner, hk] at hb ⊢ <;> linarith
  · obtain ⟨j, κ | β⟩ := c
    · simp [index] at hc
    simp only [index, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [hW] at hb
    have hy : halfLift (!β) q 0 = q 0 ∧ halfLift (!β) q 3 = q 2 := by
      cases β
      · exact ⟨stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 0,
          stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 2⟩
      · exact ⟨stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 0,
          stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 2⟩
    obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply (halfLift (!β) q)
    have hy0 : ∀ m, (0 : ℝ) ≤ halfLift (!β) q m := (halfLift (!β) q).2.1
    have hm0 : (0 : ℝ) ≤ min (halfLift (!β) q 0) (halfLift (!β) q 3) := le_min (hy0 0) (hy0 3)
    have hF : ∀ m, (0 : ℝ) ≤ foldCoords (halfLift (!β) q) m := (foldCoords _).2.1
    have two : ∀ u v : Vertex n,
        spread (gapCorners (s.gapOf j β)) (foldCoords (halfLift (!β) q)) u +
          spread (gapCorners (s.gapOf j β)) (foldCoords (halfLift (!β) q)) v = 1 → u ≠ v →
        ∀ m, gapCorners (s.gapOf j β) m ≠ u → gapCorners (s.gapOf j β) m ≠ v →
          foldCoords (halfLift (!β) q) m = 0 := by
      intro u v h huv m hu hv
      have hw : spread (gapCorners (s.gapOf j β)) (foldCoords (halfLift (!β) q)) u +
          spread (gapCorners (s.gapOf j β)) (foldCoords (halfLift (!β) q)) v =
          ∑ l, if gapCorners (s.gapOf j β) l = u ∨ gapCorners (s.gapOf j β) l = v then
            foldCoords (halfLift (!β) q) l else 0 := by
        simp only [spread, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h₁ : gapCorners (s.gapOf j β) l = u
        · simp [h₁, huv]
        · simp [h₁]
      have := Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin 4)))
        (f := fun l => if gapCorners (s.gapOf j β) l = u ∨ gapCorners (s.gapOf j β) l = v then 0
          else foldCoords (halfLift (!β) q) l) fun l _ => by split_ifs <;> simp [hF]
      have h' : ∑ l, foldCoords (halfLift (!β) q) l = 1 := stdSimplex.sum_eq_one _
      rw [← Finset.sum_congr rfl fun l _ =>
        show (if gapCorners (s.gapOf j β) l = u ∨ gapCorners (s.gapOf j β) l = v then
            foldCoords (halfLift (!β) q) l else 0) +
          (if gapCorners (s.gapOf j β) l = u ∨ gapCorners (s.gapOf j β) l = v then 0
            else foldCoords (halfLift (!β) q) l) = foldCoords (halfLift (!β) q) l by
          split_ifs <;> simp, Finset.sum_add_distrib, ← hw, h] at h'
      simpa [hu, hv] using this.1 (by linarith) m (Finset.mem_univ m)
    rcases hb with ⟨v, hv, hb⟩ | ⟨k, hb⟩
    · -- on the rim: a pole
      have hne : ∀ (i : Fin n), (Vertex.leftEnd i ≠ v.1 ∧ Vertex.leftEnd i ≠ v.2) ∧
          Vertex.rightEnd i ≠ v.1 ∧ Vertex.rightEnd i ≠ v.2 := fun i => by
        simp only [rimEdges, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hend := two v.1 v.2 hb (Model.ne_of_mem_rimEdges hv) (bif β then 2 else 1) (by
        cases β <;> simp [gapCorners, gapOf, gapLeft, gapRight, Fin.castSucc_ne_last,
          Fin.succ_ne_zero, hne]) (by
        cases β <;> simp [gapCorners, gapOf, gapLeft, gapRight, Fin.castSucc_ne_last,
          Fin.succ_ne_zero, hne])
      have hq1 : q 1 = 0 ∧ min (q 0) (q 2) = 0 := by
        rw [← hy.1, ← hy.2]
        have h12 := hy0 1
        have h22 := hy0 2
        cases β <;> simp only [cond_true, cond_false, f₁, f₂] at hend
        · refine ⟨?_, by linarith⟩
          have := (stdSimplex.map_succAbove_apply (lowerFace turnOrder false) q 1 :)
          change halfLift (!false) q 1 = q 1 at this
          linarith
        · refine ⟨?_, by linarith⟩
          have := (stdSimplex.map_succAbove_apply (lowerFace turnOrder true) q 1 :)
          change halfLift (!true) q 2 = q 1 at this
          linarith
      rcases min_choice (q 0) (q 2) with h | h <;> rw [h] at hq1
      · exact (pole true (by simp; linarith) (by simp [cellCorners])).elim
      · exact (pole false (by simp; linarith) (by simp [cellCorners])).elim
    · -- on a slit: only one of its ends is a corner of the gap
      have h0 := two _ _ hb (by simp) 0 (by simp [gapCorners]) (by simp [gapCorners])
      have h3 := two _ _ hb (by simp) 3 (by simp [gapCorners]) (by simp [gapCorners])
      have hside : foldCoords (halfLift (!β) q) 1 = 0 ∨ foldCoords (halfLift (!β) q) 2 = 0 := by
        by_cases hR : gapCorners (s.gapOf j β) 1 = .leftEnd k ∨
            gapCorners (s.gapOf j β) 1 = .rightEnd k
        · refine Or.inr (two _ _ hb (by simp) 2 (fun e => ?_) fun e => ?_)
          all_goals rcases hR with hR | hR
          all_goals first
            | exact not_slit_gap (s.gapOf j β) k ⟨Or.inl hR.symm, Or.inr e.symm⟩
            | exact not_slit_gap (s.gapOf j β) k ⟨Or.inr e.symm, Or.inl hR.symm⟩
            | exact absurd (gapCorners_injective _ (hR.trans e.symm)) (by decide)
        · push Not at hR
          exact Or.inl (two _ _ hb (by simp) 1 hR.1 hR.2)
      have hm : min (halfLift (!β) q 0) (halfLift (!β) q 3) = 0 := by
        rcases hside with h | h
        · linarith [hy0 1, f₁]
        · linarith [hy0 2, f₂]
      rw [f₀, hm, sub_zero, hy.1] at h0
      rw [f₃, hm, sub_zero, hy.2] at h3
      exact ⟨by simpa [cellCorner] using h0, by simpa [cellCorner] using h3⟩

/-- **The weight that moves vanishes exactly on the boundary inside the segment.** -/
theorem moved_eq_zero_iff (z : s.DoublePoint) : (s.doublePattern w).moved z = 0 ↔
    z.1.1 ∉ innerPage n ∧ s.gauge (s.coord z.1.1) < 1 := by
  obtain ⟨i, q, rfl⟩ := (s.doublePattern w).surjective z
  obtain ⟨⟨c, e⟩, rfl⟩ := s.doubleIndex.surjective i
  rw [s.doublePattern_tri, s.moved_doubleTri]
  have pos : ∀ o : Option (Fin 3), 0 ≤ o.elim 0 (fun l => q l) := fun o => by
    cases o
    exacts [le_rfl, q.2.1 _]
  rw [add_eq_zero_iff_of_nonneg (pos _) (pos _)]
  exact ⟨fun h => s.notMem_innerPage_of_moved_eq_zero w c h.1 h.2,
    fun h => s.moved_eq_zero_of_notMem_innerPage w c h.1 h.2⟩

end Segment

end FieldTheoryResults.PinchCollar

end
