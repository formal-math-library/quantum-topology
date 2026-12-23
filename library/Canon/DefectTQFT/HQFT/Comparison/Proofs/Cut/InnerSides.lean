/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LayoutBook
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageMiddles
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses

/-!
# The sides of the first stage inside the segments of a layout

The sides of the triangles over the segments of a layout whose middles are inside the segments and
off the boundary of the page are four at each input and one at each gap between two inputs of a
coupon.  They are told apart by the weights of their middles in the row.

## Main definitions

* `FieldTheoryResults.CutBook.InnerSide`, `innerSide`, `innerMiddle`: these sides and their middles.

## Main results

* `FieldTheoryResults.CutBook.innerMiddle_injective`, `innerMiddle_mem`: they are apart and inside.
* `FieldTheoryResults.CutBook.exists_innerMiddle_eq`: the list is complete.
-/

open Set Function

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

open Model (Vertex weight spread rimEdges)

/-- Half the weight at each of two vertices. -/
def halfWeights (u v z : Vertex n) : ℝ :=
  if z = u ∨ z = v then 1 / 2 else 0

/-- Two pairs with the same half weights have the same vertices. -/
theorem eq_or_eq_of_halfWeights {u v u' v' : Vertex n} (h : halfWeights u v = halfWeights u' v') :
    (u = u' ∨ u = v') ∧ (v = u' ∨ v = v') := by
  constructor
  · by_contra hn
    have := congrFun h u
    simp [halfWeights, hn] at this
  · by_contra hn
    have := congrFun h v
    simp [halfWeights, hn] at this

theorem spread_edgeMiddle {v : Fin 4 → Vertex n} (hv : Injective v) {a c : Fin 4} (h : a ≠ c) :
    spread v (edgeMiddle a c) = halfWeights (v a) (v c) := by
  funext u
  by_cases hu : ∃ l, v l = u
  · obtain ⟨l, rfl⟩ := hu
    rw [Model.spread_apply hv, edgeMiddle_apply h]
    simp only [halfWeights, hv.eq_iff]
  · push Not at hu
    rw [spread, Finset.sum_eq_zero fun l _ => by rw [if_neg (hu l), smul_zero],
      halfWeights, if_neg]
    rintro (rfl | rfl) <;> exact hu _ rfl

theorem weight_middle {i : Fin (4 * (n + 1))} (hi : Injective (rowCorners n i)) (m : Fin 3) :
    weight (rowCorners n) i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) =
      halfWeights (rowCorners n i (m.succAbove 0)) (rowCorners n i (m.succAbove 1)) := by
  funext u
  by_cases hu : ∃ l, rowCorners n i l = u
  · obtain ⟨l, rfl⟩ := hu
    rw [Model.Triangulates.weight_corner hi,
        edgeMiddle_apply (Fin.succAbove_right_injective.ne (by decide))]
    simp only [halfWeights, hi.eq_iff]
  · push Not at hu
    rw [weight, Finset.sum_eq_zero fun l _ => if_neg (hu l), halfWeights, if_neg]
    rintro (rfl | rfl) <;> exact hu _ rfl

theorem rowCorners_slot_injective (k : Fin n) (b : Bool) :
    Injective (rowCorners n (number n (.inl (k, b)))) := by
  cases b
  · rw [(rowCorners_slot k).1]
    intro x y e
    fin_cases x <;> fin_cases y <;> simp at e ⊢
  · rw [(rowCorners_slot k).2]
    intro x y e
    fin_cases x <;> fin_cases y <;> simp at e ⊢

variable {w : List (Fin (n - 1) × Bool)}

theorem notGap_slot (k : Fin n) (b : Bool) : ∀ g c, (gapFlip g).pair c ≠ number n (.inl (k, b)) :=
  fun g c e => by
    have := (number n).injective e
    cases c <;> simp at this

variable (w) in
/-- A middle of a triangle at a slot, in the row. -/
theorem exists_weight_slot (k : Fin n) (b : Bool) (m : Fin 3) :
    ∃ j q, (bookSchedule w).tri 0 j q =
        stageMiddle (turnedLayering w) 0 (number n (.inl (k, b))) m ∧
      weight (rowCorners n) j q = halfWeights
          (rowCorners n (number n (.inl (k, b))) (m.succAbove 0))
        (rowCorners n (number n (.inl (k, b))) (m.succAbove 1)) :=
  ⟨_, _, (congrArg (fun t : C(stdSimplex ℝ (Fin 3), page n) => t _)
      (turnedLayering_of_notGap w (notGap_slot k b)).1).symm,
    weight_middle (rowCorners_slot_injective k b) m⟩

variable (w) in
/-- A middle of a turned gap, in the row. -/
theorem exists_weight_gap (g : Fin (n + 1)) (b : Bool) (m : Fin 3) {a c : Fin 4} (hac : a ≠ c)
    (hy : foldCoords (edgeMiddle ((lowerFace turnOrder b).succAbove (m.succAbove 0))
      ((lowerFace turnOrder b).succAbove (m.succAbove 1))) = edgeMiddle a c) :
    ∃ j q, (bookSchedule w).tri 0 j q = stageMiddle (turnedLayering w) 0 ((gapFlip g).pair b) m ∧
      weight (rowCorners n) j q = halfWeights (gapCorners g a) (gapCorners g c) := by
  obtain ⟨c', q, e, hw⟩ :=
    exists_turned_eq w g b (edgeMiddle (m.succAbove 0) (m.succAbove 1))
  refine ⟨_, q, e.symm, ?_⟩
  rw [hw, map_edgeMiddle, hy, spread_edgeMiddle (gapCorners_injective g) hac]

/-- The fold of the middle of the side from the bottom to the top. -/
theorem foldCoords_diag : foldCoords (edgeMiddle 0 3) = edgeMiddle 1 2 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := foldCoords_apply (edgeMiddle (0 : Fin 4) 3)
  simp only [edgeMiddle_apply (show (0 : Fin 4) ≠ 3 by decide)] at h₀ h₁ h₂ h₃
  refine stdSimplex.ext (funext fun i => ?_)
  rw [edgeMiddle_apply (show (1 : Fin 4) ≠ 2 by decide)]
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

/-- The fold fixes the middles of the other edges. -/
theorem foldCoords_edgeMiddle {a c : Fin 4} (hac : a ≠ c)
    (h : ¬((a = 0 ∨ c = 0) ∧ (a = 3 ∨ c = 3))) : foldCoords (edgeMiddle a c) = edgeMiddle a c := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := foldCoords_apply (edgeMiddle a c)
  have hm : min ((edgeMiddle a c : stdSimplex ℝ (Fin 4)) 0)
      ((edgeMiddle a c : stdSimplex ℝ (Fin 4)) 3) = 0 := by
    simp only [edgeMiddle_apply hac]
    by_cases p : (0 : Fin 4) = a ∨ (0 : Fin 4) = c
    · have q : ¬((3 : Fin 4) = a ∨ (3 : Fin 4) = c) := fun q =>
        h ⟨p.imp Eq.symm Eq.symm, q.imp Eq.symm Eq.symm⟩
      rw [if_pos p, if_neg q]
      norm_num
    · rw [if_neg p]
      split_ifs <;> norm_num
  rw [hm, sub_zero] at h₀ h₃
  rw [hm, add_zero] at h₁ h₂
  refine stdSimplex.ext (funext fun i => ?_)
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

/-- Where the turned sides of the two halves of a gap meet. -/
theorem stageMiddle_gap_comm (g : Fin (n + 1)) (b b' : Bool) :
    stageMiddle (turnedLayering w) 0 ((gapFlip g).pair b) 1 =
      stageMiddle (turnedLayering w) 0 ((gapFlip g).pair b') 1 := by
  have h : ∀ c : Bool, (lowerFace turnOrder c).succAbove ((1 : Fin 3).succAbove 0) = 0 ∧
      (lowerFace turnOrder c).succAbove ((1 : Fin 3).succAbove 1) = 3 := by decide
  refine ((turnedLayering_gap w g b).1 _).trans (Eq.trans ?_ ((turnedLayering_gap w g b').1 _).symm)
  rw [map_edgeMiddle, map_edgeMiddle, (h b).1, (h b).2, (h b').1, (h b').2]

/-- **A triangle at a point with weight at a left end** is at its slot, or beyond the gap. -/
theorem mem_segmentTriangles_of_leftEnd {p r : ℕ} {i j : Fin (4 * (n + 1))}
    {q q' : stdSimplex ℝ (Fin 3)}
    (e : (turnedLayering w).tri 0 i q = (bookSchedule w).tri 0 j q') {k : Fin n}
    (hk : p ≤ k ∧ (k : ℕ) < p + r) (h : weight (rowCorners n) j q' (.leftEnd k) ≠ 0)
    (h' : p < k ∨ weight (rowCorners n) j q' (gapLeft k.castSucc) = 0) :
    i ∈ segmentTriangles n p r := by
  by_cases hg : ∃ g b, (gapFlip g).pair b = i
  · obtain ⟨g, b, rfl⟩ := hg
    obtain ⟨c, q'', e', hw⟩ := exists_turned_eq w g b q
    set y := stdSimplex.map (lowerFace turnOrder b).succAbove q
    have hs : weight (rowCorners n) j q' = spread (gapCorners g) (foldCoords y) :=
      (weight_eq_of_tri_eq w (e.symm.trans e')).trans hw
    rw [hs] at h h'
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmk : gapCorners g m = .leftEnd k := by
      by_contra hn
      rw [if_neg hn, smul_zero] at hm
      exact hm rfl
    rw [if_pos hmk, smul_eq_mul, mul_one] at hm
    obtain rfl : m = 1 := by
      fin_cases m
      · simp [gapCorners] at hmk
      · rfl
      · rcases gapLeft_cases g with ⟨-, e⟩ | ⟨k', -, e⟩ <;> simp [gapCorners, e] at hmk
      · simp [gapCorners] at hmk
    have hR : gapRight g = .leftEnd k := hmk
    obtain rfl : g = k.castSucc := by
      rcases gapRight_cases g with ⟨-, e⟩ | ⟨k', hg, e⟩ <;> rw [hR] at e <;> simp at e
      rw [e, hg]
    cases b
    · exact gap_mem_segmentTriangles.2 ⟨k, hk, rfl⟩
    rcases h' with h' | h'
    · exact gap_mem_segmentTriangles.2
        ⟨⟨k - 1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, by simp [Fin.ext_iff]; omega⟩
    rw [show gapLeft k.castSucc = gapCorners k.castSucc 2 from rfl,
      Model.spread_apply (gapCorners_injective _)] at h'
    obtain ⟨-, f₁, f₂, -⟩ := foldCoords_apply y
    have h₁ : y 1 = 0 := Model.map_succAbove_apply_self _ _
    rw [f₂] at h'
    rw [f₁, h₁] at hm
    have h₂ : (0 : ℝ) ≤ y 2 := y.2.1 2
    have hmin : 0 ≤ min (y 0) (y 3) := le_min (y.2.1 0) (y.2.1 3)
    exact absurd (by linarith) hm
  · push Not at hg
    rw [(turnedLayering_of_notGap w hg).1] at e
    rw [← weight_eq_of_tri_eq w (i := i) (q := q) e] at h
    obtain ⟨l, hl, -⟩ := Model.exists_corner h
    obtain ⟨x, rfl⟩ := (number n).surjective i
    rcases slot_or_corner_of_notGap hg with ⟨k', b, rfl⟩ | ⟨b, rfl⟩
    · obtain rfl : k' = k := by
        cases b
        · rw [(rowCorners_slot k').1] at hl
          fin_cases l <;> simp at hl
          exact hl
        · rw [(rowCorners_slot k').2] at hl
          fin_cases l <;> simp at hl
          exact hl
      exact slot_mem_segmentTriangles.2 hk
    · simp only [rowCorners, rowTable_number] at hl
      cases b <;> fin_cases l <;> simp [row, rowClockwise, turnover, Equiv.swap_apply_def] at hl

/-- **A triangle at a point with weight at a right end** is at its slot. -/
theorem mem_segmentTriangles_of_rightEnd {p r : ℕ} {i j : Fin (4 * (n + 1))}
    {q q' : stdSimplex ℝ (Fin 3)}
    (e : (turnedLayering w).tri 0 i q = (bookSchedule w).tri 0 j q') {k : Fin n}
    (hk : p ≤ k ∧ (k : ℕ) < p + r) (h : weight (rowCorners n) j q' (.rightEnd k) ≠ 0)
    (h' : weight (rowCorners n) j q' (gapRight k.succ) = 0) :
    i ∈ segmentTriangles n p r := by
  by_cases hg : ∃ g b, (gapFlip g).pair b = i
  · obtain ⟨g, b, rfl⟩ := hg
    obtain ⟨c, q'', e', hw⟩ := exists_turned_eq w g b q
    set y := stdSimplex.map (lowerFace turnOrder b).succAbove q
    have hs : weight (rowCorners n) j q' = spread (gapCorners g) (foldCoords y) :=
      (weight_eq_of_tri_eq w (e.symm.trans e')).trans hw
    rw [hs] at h h'
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmk : gapCorners g m = .rightEnd k := by
      by_contra hn
      rw [if_neg hn, smul_zero] at hm
      exact hm rfl
    rw [if_pos hmk, smul_eq_mul, mul_one] at hm
    obtain rfl : m = 2 := by
      fin_cases m
      · simp [gapCorners] at hmk
      · rcases gapRight_cases g with ⟨-, e⟩ | ⟨k', -, e⟩ <;> simp [gapCorners, e] at hmk
      · rfl
      · simp [gapCorners] at hmk
    have hL : gapLeft g = .rightEnd k := hmk
    obtain rfl : g = k.succ := by
      rcases gapLeft_cases g with ⟨-, e⟩ | ⟨k', hg, e⟩ <;> rw [hL] at e <;> simp at e
      rw [e, hg]
    cases b
    · rw [show gapRight k.succ = gapCorners k.succ 1 from rfl,
        Model.spread_apply (gapCorners_injective _)] at h'
      obtain ⟨-, f₁, f₂, -⟩ := foldCoords_apply y
      have h₂ : y 2 = 0 := Model.map_succAbove_apply_self _ _
      rw [f₁] at h'
      rw [f₂, h₂] at hm
      have h₁ : (0 : ℝ) ≤ y 1 := y.2.1 1
      have hmin : 0 ≤ min (y 0) (y 3) := le_min (y.2.1 0) (y.2.1 3)
      exact absurd (by linarith) hm
    · exact gap_mem_segmentTriangles.2 ⟨k, hk, rfl⟩
  · push Not at hg
    rw [(turnedLayering_of_notGap w hg).1] at e
    rw [← weight_eq_of_tri_eq w (i := i) (q := q) e] at h
    obtain ⟨l, hl, -⟩ := Model.exists_corner h
    obtain ⟨x, rfl⟩ := (number n).surjective i
    rcases slot_or_corner_of_notGap hg with ⟨k', b, rfl⟩ | ⟨b, rfl⟩
    · obtain rfl : k' = k := by
        cases b
        · rw [(rowCorners_slot k').1] at hl
          fin_cases l <;> simp at hl
          exact hl
        · rw [(rowCorners_slot k').2] at hl
          fin_cases l <;> simp at hl
          exact hl
      exact slot_mem_segmentTriangles.2 hk
    · simp only [rowCorners, rowTable_number] at hl
      cases b <;> fin_cases l <;> simp [row, rowClockwise, turnover, Equiv.swap_apply_def] at hl

variable (L : CutExterior.Layout w)

/-- A step of a strand into a slot that is no input. -/
def StrandStep (k k' : Fin n) : Prop :=
  Braid.strandPerm w k = k' ∧ k' ∉ range L.slot

/-- The sides of the first stage inside the segments: four at each input and one at each gap
between two inputs of a coupon. -/
abbrev InnerSide : Type :=
  L.Arc × Fin 4 ⊕ (c : Fin L.coupons) × Fin (L.size c - 1)

/-- The inputs before and after a gap inside a segment. -/
def gapInputs (x : (c : Fin L.coupons) × Fin (L.size c - 1)) : L.Arc × L.Arc :=
  (⟨x.1, x.2, by omega⟩, ⟨x.1, x.2 + 1, by omega⟩)

/-- The gap after an input of a coupon, before another. -/
def innerGap (x : (c : Fin L.coupons) × Fin (L.size c - 1)) : Fin (n + 1) :=
  (L.slot (gapInputs L x).1).succ

theorem innerGap_eq (x : (c : Fin L.coupons) × Fin (L.size c - 1)) :
    innerGap L x = (L.slot (gapInputs L x).2).castSucc := by
  refine Fin.ext ?_
  simp [innerGap, gapInputs, CutExterior.Layout.slot]
  omega

/-- A triangle of the first stage at an inner side, and the corner opposite to it. -/
def innerSide : InnerSide L → Fin (4 * (n + 1)) × Fin 3
  | .inl (a, e) => ![(number n (.inl (L.slot a, false)), 2), (number n (.inl (L.slot a, false)), 1),
      (number n (.inl (L.slot a, true)), 1), (number n (.inl (L.slot a, true)), 0)] e
  | .inr x => (number n (.inr (.inl (innerGap L x, true))), 1)

/-- The vertices of the row at the ends of an inner side. -/
def innerEnds : InnerSide L → Vertex n × Vertex n
  | .inl (a, e) => ![(.bottom, .leftEnd (L.slot a)), (.bottom, .rightEnd (L.slot a)),
      (.leftEnd (L.slot a), .top), (.rightEnd (L.slot a), .top)] e
  | .inr x => (.leftEnd (L.slot (gapInputs L x).2), .rightEnd (L.slot (gapInputs L x).1))

/-- The middle of an inner side on the page. -/
def innerMiddle (s : InnerSide L) : page n :=
  stageMiddle (turnedLayering w) 0 (innerSide L s).1 (innerSide L s).2

/-- The middle of an inner side in the row. -/
theorem exists_weight_inner (s : InnerSide L) :
    ∃ j q, (bookSchedule w).tri 0 j q = innerMiddle L s ∧
      weight (rowCorners n) j q = halfWeights (innerEnds L s).1 (innerEnds L s).2 := by
  rcases s with ⟨a, e⟩ | x
  · fin_cases e
    · obtain ⟨j, q, e₁, e₂⟩ := exists_weight_slot w (L.slot a) false 2
      exact ⟨j, q, e₁, by rw [e₂, (rowCorners_slot _).1]; rfl⟩
    · obtain ⟨j, q, e₁, e₂⟩ := exists_weight_slot w (L.slot a) false 1
      exact ⟨j, q, e₁, by rw [e₂, (rowCorners_slot _).1]; rfl⟩
    · obtain ⟨j, q, e₁, e₂⟩ := exists_weight_slot w (L.slot a) true 1
      exact ⟨j, q, e₁, by rw [e₂, (rowCorners_slot _).2]; rfl⟩
    · obtain ⟨j, q, e₁, e₂⟩ := exists_weight_slot w (L.slot a) true 0
      exact ⟨j, q, e₁, by rw [e₂, (rowCorners_slot _).2]; rfl⟩
  · obtain ⟨j, q, e₁, e₂⟩ := exists_weight_gap w (innerGap L x) false 1
      (show (1 : Fin 4) ≠ 2 by decide) foldCoords_diag
    refine ⟨j, q, e₁, e₂.trans ?_⟩
    rw [show gapCorners (innerGap L x) 1 = gapRight (innerGap L x) from rfl,
      show gapCorners (innerGap L x) 2 = gapLeft (innerGap L x) from rfl,
      show gapLeft (innerGap L x) = .rightEnd (L.slot (gapInputs L x).1) by
        simp [innerGap, gapLeft],
      show gapRight (innerGap L x) = .leftEnd (L.slot (gapInputs L x).2) by
        simp [innerGap_eq, gapRight]]
    rfl

theorem innerMiddle_injective : Injective (innerMiddle L) := by
  intro s s' e
  obtain ⟨j, q, e₁, e₂⟩ := exists_weight_inner L s
  obtain ⟨j', q', e₁', e₂'⟩ := exists_weight_inner L s'
  have h : halfWeights (innerEnds L s).1 (innerEnds L s).2 =
      halfWeights (innerEnds L s').1 (innerEnds L s').2 :=
    e₂.symm.trans ((weight_eq_of_tri_eq w (e₁.trans (e.trans e₁'.symm))).trans e₂')
  obtain ⟨hu, hv⟩ := eq_or_eq_of_halfWeights h
  rcases s with ⟨a, d⟩ | x <;> rcases s' with ⟨a', d'⟩ | x'
  · obtain ⟨ha, hd⟩ : L.slot a = L.slot a' ∧ d = d' := by
      fin_cases d <;> fin_cases d' <;> simp [innerEnds] at hu hv ⊢ <;> assumption
    rw [L.slot_injective ha, hd]
  · exfalso
    fin_cases d <;> simp [innerEnds] at hu hv
  · exfalso
    fin_cases d' <;> simp [innerEnds] at hu hv
  · simp [innerEnds] at hu
    have h' := L.slot_injective hu
    obtain ⟨c, j⟩ := x
    obtain ⟨c', j'⟩ := x'
    simp only [gapInputs, Sigma.mk.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    obtain rfl : j = j' := by simpa [Fin.ext_iff] using eq_of_heq h'
    rfl

theorem innerMiddle_mem (s : InnerSide L) :
    innerMiddle L s ∈ innerPage n ∧ innerMiddle L s ∈ L.segments := by
  obtain ⟨j, q, e, hw⟩ := exists_weight_inner L s
  constructor
  · rw [← e]
    refine tri_mem_innerPage w (fun a ha => ?_) fun k => ?_
    · rw [hw]
      simp only [rimEdges, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases s with ⟨b, d⟩ | x
      · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases d <;>
          simp [innerEnds, halfWeights]
      · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [innerEnds, halfWeights]
    · rw [hw]
      rcases s with ⟨b, d⟩ | x
      · fin_cases d <;> simp [innerEnds, halfWeights] <;> split_ifs <;> norm_num
      · simp [innerEnds, halfWeights]
        split_ifs with h₁ h₂ <;> norm_num
        have h := L.slot_injective (h₁.symm.trans h₂)
        simp [gapInputs, Fin.ext_iff] at h
  have hseg : ∀ a : L.Arc,
      L.first a.1 ≤ (L.slot a : ℕ) ∧ (L.slot a : ℕ) < L.first a.1 + L.size a.1 := fun a =>
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.2.isLt _⟩
  rcases s with ⟨a, d⟩ | x
  · refine mem_iUnion.2 ⟨a.1, ?_⟩
    by_contra hn
    obtain ⟨i, hi, q', e'⟩ := (notMem_segmentOpen_iff w).1 hn
    refine hi ?_
    replace e' := e'.trans e.symm
    have hL : ∀ g : Fin (n + 1), ∀ k : Fin n, gapLeft g ≠ .leftEnd k := fun g k h => by
      rcases gapLeft_cases g with ⟨-, h'⟩ | ⟨_, -, h'⟩ <;> simp [h'] at h
    have hR : ∀ g : Fin (n + 1), ∀ k : Fin n, gapRight g ≠ .rightEnd k := fun g k h => by
      rcases gapRight_cases g with ⟨-, h'⟩ | ⟨_, -, h'⟩ <;> simp [h'] at h
    have hp : ∀ g : Fin (n + 1), gapLeft g ≠ .bottom ∧ gapLeft g ≠ .top ∧ gapRight g ≠ .bottom ∧
        gapRight g ≠ .top := fun g => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rcases gapLeft_cases g with ⟨-, h'⟩ | ⟨_, -, h'⟩ <;>
          rcases gapRight_cases g with ⟨-, h''⟩ | ⟨_, -, h''⟩ <;> simp [h', h'']
    fin_cases d
    · refine mem_segmentTriangles_of_leftEnd e' (hseg a) ?_ (Or.inr ?_) <;>
        simp [hw, innerEnds, halfWeights, hL, hp]
    · refine mem_segmentTriangles_of_rightEnd e' (hseg a) ?_ ?_ <;>
        simp [hw, innerEnds, halfWeights, hR, hp]
    · refine mem_segmentTriangles_of_leftEnd e' (hseg a) ?_ (Or.inr ?_) <;>
        simp [hw, innerEnds, halfWeights, hL, hp]
    · refine mem_segmentTriangles_of_rightEnd e' (hseg a) ?_ ?_ <;>
        simp [hw, innerEnds, halfWeights, hR, hp]
  · refine mem_iUnion.2 ⟨x.1, ?_⟩
    by_contra hn
    obtain ⟨i, hi, q', e'⟩ := (notMem_segmentOpen_iff w).1 hn
    refine hi (mem_segmentTriangles_of_leftEnd (e'.trans e.symm) (hseg (gapInputs L x).2) ?_
      (Or.inl ?_))
    · simp [hw, innerEnds, halfWeights]
    · simp [gapInputs, CutExterior.Layout.slot]

/-- **The list of inner sides is complete.** -/
theorem exists_innerMiddle_eq {i : Fin (turnedLayering w).size} {m : Fin 3}
    (hi : stageMiddle (turnedLayering w) 0 i m ∈ innerPage n)
    (hs : stageMiddle (turnedLayering w) 0 i m ∈ L.segments) :
    ∃ s, innerMiddle L s = stageMiddle (turnedLayering w) 0 i m := by
  obtain ⟨c, hc⟩ := mem_iUnion.1 hs
  have hmem : i ∈ segmentTriangles n (L.first c) (L.size c) := by
    by_contra h
    exact (notMem_segmentOpen_iff w).2 ⟨i, h, mem_range_self _⟩ hc
  have arc : ∀ k : Fin n, L.first c ≤ k → (k : ℕ) < L.first c + L.size c →
      ∃ a : L.Arc, a.1 = c ∧ L.slot a = k := fun k h₁ h₂ =>
    ⟨⟨c, k - L.first c, by omega⟩, rfl,
      Fin.ext (by simp [CutExterior.Layout.slot]; omega)⟩
  obtain ⟨x, hx⟩ := (number n).surjective i
  subst hx
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · obtain ⟨hk₁, hk₂⟩ := slot_mem_segmentTriangles.1 hmem
    obtain ⟨a, -, rfl⟩ := arc k hk₁ hk₂
    have slit : stageMiddle (turnedLayering w) 0 (number n (.inl (L.slot a, b)))
        (bif b then 2 else 0) = boundMiddle w (.inr (L.slot a, b)) := by
      refine (congrArg (fun t : C(stdSimplex ℝ (Fin 3), page n) => t _)
        (turnedLayering_of_notGap w (notGap_slot _ _)).1).trans ?_
      cases b <;> rfl
    cases b <;> fin_cases m
    · exact absurd hi (slit ▸ boundMiddle_notMem w _)
    · exact ⟨.inl (a, 1), rfl⟩
    · exact ⟨.inl (a, 0), rfl⟩
    · exact ⟨.inl (a, 3), rfl⟩
    · exact ⟨.inl (a, 2), rfl⟩
    · exact absurd hi (slit ▸ boundMiddle_notMem w _)
  · obtain ⟨k, ⟨hk₁, hk₂⟩, hg⟩ := gap_mem_segmentTriangles.1 hmem
    obtain ⟨a, ha, rfl⟩ := arc k hk₁ hk₂
    -- a side from an end of the slit is one of the slot
    have side : ∀ (b' : Bool) (d : Fin 4) (u v : Fin 4), u ≠ v →
        ¬((u = 0 ∨ v = 0) ∧ (u = 3 ∨ v = 3)) →
        (lowerFace turnOrder b').succAbove (m.succAbove 0) = u →
        (lowerFace turnOrder b').succAbove (m.succAbove 1) = v →
        halfWeights (gapCorners g u) (gapCorners g v) =
          halfWeights (innerEnds L (.inl (a, d))).1 (innerEnds L (.inl (a, d))).2 →
        innerMiddle L (.inl (a, d)) = stageMiddle (turnedLayering w) 0 ((gapFlip g).pair b') m := by
      intro b' d u v huv hfold hu hv hh
      obtain ⟨j, q, e₁, e₂⟩ := exists_weight_inner L (.inl (a, d))
      obtain ⟨j', q', e₁', e₂'⟩ := exists_weight_gap w g b' m huv
        (by rw [hu, hv, foldCoords_edgeMiddle huv hfold])
      rw [← e₁, ← e₁']
      refine tri_eq_of_weight_eq w (by rw [e₂, e₂', hh]) fun k => ?_
      rw [e₂]
      fin_cases d <;> simp [innerEnds, halfWeights]
    cases b
    · -- the left half of the gap after the input
      simp only [Bool.false_eq_true, if_false] at hg
      subst hg
      have hL : gapLeft (L.slot a).succ = .rightEnd (L.slot a) := by simp [gapLeft]
      fin_cases m
      · refine ⟨.inl (a, 3), side true 3 2 3 (by decide) (by decide) (by decide) (by decide) ?_⟩
        rw [show gapCorners (L.slot a).succ 2 = gapLeft (L.slot a).succ from rfl, hL]
        rfl
      · -- the turned side
        have hother : number n (.inr (.inl ((L.slot a).succ, true))) ∈
            segmentTriangles n (L.first c) (L.size c) := by
          by_contra h
          refine (notMem_segmentOpen_iff w).2 ⟨_, h, edgeMiddle ((1 : Fin 3).succAbove 0)
            ((1 : Fin 3).succAbove 1), ?_⟩ hc
          exact stageMiddle_gap_comm (w := w) (L.slot a).succ false true
        obtain ⟨k', ⟨h₁, h₂⟩, hg'⟩ := gap_mem_segmentTriangles.1 hother
        obtain ⟨⟨c', j⟩, hca⟩ : ∃ a', a' = a := ⟨a, rfl⟩
        subst hca
        dsimp only at ha
        subst ha
        have hv : (k' : ℕ) = L.first c' + j + 1 := by
          have := congrArg Fin.val hg'
          simp [CutExterior.Layout.slot] at this
          omega
        refine ⟨.inr ⟨c', j, by omega⟩, ?_⟩
        exact stageMiddle_gap_comm (w := w) (L.slot ⟨c', j⟩).succ false true
      · refine ⟨.inl (a, 1), side true 1 0 2 (by decide) (by decide) (by decide) (by decide) ?_⟩
        rw [show gapCorners (L.slot a).succ 2 = gapLeft (L.slot a).succ from rfl, hL]
        rfl
    · -- the right half of the gap before the input
      simp only [if_true] at hg
      subst hg
      have hR : gapRight (L.slot a).castSucc = .leftEnd (L.slot a) := by simp [gapRight]
      fin_cases m
      · refine ⟨.inl (a, 2), side false 2 1 3 (by decide) (by decide) (by decide) (by decide) ?_⟩
        rw [show gapCorners (L.slot a).castSucc 1 = gapRight (L.slot a).castSucc from rfl, hR]
        rfl
      · have hother : number n (.inr (.inl ((L.slot a).castSucc, false))) ∈
            segmentTriangles n (L.first c) (L.size c) := by
          by_contra h
          refine (notMem_segmentOpen_iff w).2 ⟨_, h, edgeMiddle ((1 : Fin 3).succAbove 0)
            ((1 : Fin 3).succAbove 1), ?_⟩ hc
          exact stageMiddle_gap_comm (w := w) (L.slot a).castSucc true false
        obtain ⟨k', ⟨h₁, h₂⟩, hg'⟩ := gap_mem_segmentTriangles.1 hother
        simp only [Bool.false_eq_true, if_false] at hg'
        obtain ⟨a', ha', rfl⟩ := arc k' h₁ h₂
        obtain ⟨c', j⟩ := a'
        dsimp only at ha'
        subst ha'
        have hv : L.first c' + j + 1 = (L.slot a : ℕ) := by
          have := congrArg Fin.val hg'
          simp [CutExterior.Layout.slot] at this ⊢
          omega
        refine ⟨.inr ⟨c', j, by omega⟩, ?_⟩
        show stageMiddle (turnedLayering w) 0 ((gapFlip (L.slot ⟨c', j⟩).succ).pair false) 1 = _
        rw [← hg']
        rfl
      · refine ⟨.inl (a, 0), side false 0 0 1 (by decide) (by decide) (by decide) (by decide) ?_⟩
        rw [show gapCorners (L.slot a).castSucc 1 = gapRight (L.slot a).castSucc from rfl, hR]
        rfl
  · exact absurd hmem corner_notMem_segmentTriangles

end FieldTheoryResults.CutBook

end
