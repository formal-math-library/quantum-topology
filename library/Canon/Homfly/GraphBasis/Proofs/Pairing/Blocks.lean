/-
The blocks of the word of the pairing in its picture.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Slices

/-!
# The blocks of slices

A picture made of the branches of the pairing, whose coupons are below and above the links, shows
in each slab of an event the slice of the word, and so the four blocks.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.linkSlice`: the slice of an event.

## Main results

* `SkeinStructure.GraphBasis.Pairing.isSlice_event`, `isWordPicture_blockWord`.
* `SkeinStructure.GraphBasis.Pairing.isWordPicture_linksWord`.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set
open Canon (TangleEnd CouponLabel)
open Canon.Skein (SpacePicture IsBranched IsSlice IsWordPicture Branch IsSlab flatCoupon)
open Canon.SlicedTangle (Slice)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

universe u w

variable {C : Type u} {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type w}

/-- The slice of the event `k + 1` of a hole. -/
def linkSlice (k : ℕ) (p : C × C) : Slice C Coupon :=
  match k with
  | 0 => cupSlice p
  | 1 => rightSlice p
  | 2 => leftSlice p
  | _ => capSlice p

variable {G : ℕ} {c : ℝ} (hc : IsSmallTilt G c) (row : List (TangleEnd C)) (l m : Fin G → C)
  {P : SpacePicture C Coupon} (hP : IsBranched P (drawnBranch hc row l m))
  (hQ : ∀ d ∈ P.coupons, ∀ p, d.1 p 1 < cutLevel G 0 / tiltScale G ∨
    cutLevel G 4 / tiltScale G < d.1 p 1)

/-- The ends of drawn branches. -/
theorem drawnBranch_map_tip (L : List (PairingBranch G row.length)) :
    L.map (fun x => (drawnBranch hc row l m x).tip) = L.map (branchTip row l m) := rfl

/-- The ends of the rows of all holes. -/
theorem map_branchTip_flatMap (k : ℕ) (L : List (Fin G)) :
    (L.flatMap (stageRow k)).map (branchTip row l m) =
      (L.map fun j => (l j, m j)).flatMap (stageEnds k) := by
  simp [List.map_flatMap, List.flatMap_map, map_branchTip_stageRow]

/-- A drawn branch at a scaled height. -/
theorem point_scaled (x : PairingBranch G row.length) (y : ℝ) :
    (drawnBranch hc row l m x).point (y / tiltScale G) = drawPoint G c (x.path hc y) := by
  simp [drawnBranch, mul_div_cancel₀ _ (tiltScale_pos G).ne']

/-- The levels are between the first and the last. -/
theorem cutLevel_le_cutLevel {k : ℕ} (hk : k ≤ 4) :
    cutLevel G 0 ≤ cutLevel G k ∧ cutLevel G k ≤ cutLevel G 4 := by
  rcases eq_or_ne G 0 with h | h
  · simp [cutLevel, h]
  · interval_cases k <;> norm_num [cutLevel, h]

include hP hQ in
/-- The slab of an event shows its slice. -/
theorem isSlice_event {k : ℕ} (hk : k < 4) (j : Fin G) :
    IsSlice P ((linkSlice k (l j, m j)).whisker
        (row ++ (((List.finRange G).take j).map fun i => (l i, m i)).flatMap (stageEnds (k + 1)))
        ((((List.finRange G).drop (j + 1)).map fun i => (l i, m i)).flatMap (stageEnds k)))
      (slabLevel hc k j / tiltScale G) (slabLevel hc k (j + 1) / tiltScale G) := by
  have hK := tiltScale_pos G
  obtain ⟨⟨ha, ha'⟩, ⟨hb', hb⟩, -⟩ := slabLevel_spec hc hk j
  obtain ⟨e1, e2, e3, e4⟩ := event_mem hc j
  have hY := four_le_upperLevel G
  have hG : G ≠ 0 := (Nat.zero_lt_of_lt j.2).ne'
  have hslab := isSlab_event hc row l m hk j
  have hl : (legBranches G row.length ++ ((List.finRange G).take j).flatMap (stageRow (k + 1)) ++
      linkLeft k j).map (fun x => (drawnBranch hc row l m x).tip) =
      (row ++ (((List.finRange G).take j).map fun i => (l i, m i)).flatMap (stageEnds (k + 1))) ++
        (linkSlice (Coupon := Coupon) k (l j, m j)).left := by
    rw [drawnBranch_map_tip, List.map_append, List.map_append, map_branchTip_legBranches,
      map_branchTip_flatMap]
    congr 1
    interval_cases k <;> rfl
  have hr : (linkRight k j ++ ((List.finRange G).drop (j + 1)).flatMap (stageRow k)).map
      (fun x => (drawnBranch hc row l m x).tip) =
      (linkSlice (Coupon := Coupon) k (l j, m j)).right ++
        (((List.finRange G).drop (j + 1)).map fun i => (l i, m i)).flatMap (stageEnds k) := by
    rw [drawnBranch_map_tip, List.map_append, map_branchTip_flatMap]
    congr 1
    interval_cases k <;> rfl
  have hm : event hc (k + 1) j / tiltScale G ∈
      Ioo (slabLevel hc k j / tiltScale G) (slabLevel hc k (j + 1) / tiltScale G) :=
    ⟨div_lt_div_of_pos_right ha' hK, div_lt_div_of_pos_right hb' hK⟩
  have hnc : ∀ d ∈ P.coupons, ∀ p, d.1 p 1 ∉
      Icc (slabLevel hc k j / tiltScale G) (slabLevel hc k (j + 1) / tiltScale G) := by
    intro d hd p hp
    have h0 := div_le_div_of_nonneg_right ((cutLevel_le_cutLevel hk.le).1.trans ha) hK.le
    have h1 := div_le_div_of_nonneg_right (hb.trans (cutLevel_le_cutLevel (G := G) hk).2) hK.le
    rcases hQ d hd p with h | h <;> linarith [hp.1, hp.2]
  have hlo : cutLevel G k ∈ Icc (-(1 / 4) : ℝ) (19 / 10) := cutLevel_mem k
  have hhi : cutLevel G (k + 1) ∈ Icc (-(1 / 4) : ℝ) (19 / 10) := cutLevel_mem (k + 1)
  interval_cases k
  · simp only [event] at hm e1 e4
    refine hP.isSlice_cup (x := (m j, true)) hl hr hslab hm hnc
      ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, rfl⟩
      ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, rfl⟩ ?_ fun y hy => ?_
    · show _ ≤ upperLevel G; linarith [hhi.2]
    · show _ ≤ upperLevel G; linarith [hhi.2]
    · rw [point_scaled, point_scaled]
      exact congrArg (drawPoint G c) (hook_bottom hc j)
    · refine point_lt_of_isBefore hc row l m (abscissa_hook_lt hc j ⟨?_, ?_⟩)
      · have := hy.1
        rw [div_lt_iff₀ hK] at this
        linarith
      · have := hy.2
        rw [le_div_iff₀ hK] at this
        linarith [hhi.2]
  · simp only [event] at hm e1 e2 e4
    have hcut : cutLevel G 1 = 1 / 2 := by simp [cutLevel, hG]
    have hcut' : cutLevel G 2 = 168 / 100 := by simp [cutLevel, hG]
    refine hP.isSlice_crossing (x := (m j, false)) (x' := (l j, true)) (o := false) hl hr hslab hm
      hnc ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, div_le_div_of_nonneg_right ?_ hK.le⟩
      ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, div_le_div_of_nonneg_right ?_ hK.le⟩
      (fun y hy => ?_) (fun y hy => ?_) ?_ ?_
    · show hookBottomHeight hc j ≤ _; linarith [e1.2]
    · show _ ≤ upperLevel G; linarith
    · show -(3 / 2) ≤ _; linarith
    · show _ ≤ loopTop G j; linarith [e4.1]
    · have h0 := hy.1
      have h1 := hy.2
      rw [div_le_iff₀ hK] at h0
      rw [lt_div_iff₀ hK] at h1
      exact point_lt_of_isBefore hc row l m (abscissa_hook_loop hc j true
        ⟨by linarith [e1.2], by linarith [e2.2, e4.1]⟩ (Or.inl (by linarith)))
    · have h0 := hy.1
      have h1 := hy.2
      rw [div_lt_iff₀ hK] at h0
      rw [le_div_iff₀ hK] at h1
      exact point_lt_of_isBefore hc row l m (abscissa_loop_lt_hook_of_gt hc j
        ⟨by linarith, by linarith [e4.1]⟩)
    · rw [drawnBranch_point_zero, drawnBranch_point_zero]
      simp only [linkPair, mul_div_cancel₀ _ hK.ne', abscissa_cross hc j true]
    · simp only [linkPair, point_scaled, cond_false]
      have h := (hook_straight (n := row.length) hc j true (y := crossHeight G true j)
        ⟨by linarith [e2.1], by linarith [e2.2, e4.1]⟩).2
      simp only [if_true] at h
      simpa [drawPoint, PairingBranch.path, Pairing.loop] using div_neg_of_neg_of_pos h hK
  · simp only [event] at hm e1 e3 e4
    have hcut : cutLevel G 2 = 168 / 100 := by simp [cutLevel, hG]
    have hcut' : cutLevel G 3 = 173 / 100 := by simp [cutLevel, hG]
    refine hP.isSlice_crossing (x := (l j, false)) (x' := (m j, true)) (o := false) hl hr hslab hm
      hnc ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, div_le_div_of_nonneg_right ?_ hK.le⟩
      ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, div_le_div_of_nonneg_right ?_ hK.le⟩
      (fun y hy => ?_) (fun y hy => ?_) ?_ ?_
    · show -(3 / 2) ≤ _; linarith
    · show _ ≤ loopTop G j; linarith [e4.1]
    · show hookBottomHeight hc j ≤ _; linarith [e1.2]
    · show _ ≤ upperLevel G; linarith
    · have h0 := hy.1
      have h1 := hy.2
      rw [div_le_iff₀ hK] at h0
      rw [lt_div_iff₀ hK] at h1
      exact point_lt_of_isBefore hc row l m (abscissa_loop_hook hc j false
        ⟨by linarith [e1.2], by linarith [e3.2, e4.1]⟩ (Or.inl (by linarith)))
    · have h0 := hy.1
      have h1 := hy.2
      rw [div_lt_iff₀ hK] at h0
      rw [le_div_iff₀ hK] at h1
      exact point_lt_of_isBefore hc row l m (abscissa_hook_lt_loop_of_gt hc j
        ⟨by linarith, by linarith [e4.1]⟩)
    · rw [drawnBranch_point_zero, drawnBranch_point_zero]
      simp only [linkPair, mul_div_cancel₀ _ hK.ne', abscissa_cross hc j false]
    · simp only [linkPair, point_scaled, cond_false]
      have h := (hook_straight (n := row.length) hc j false (y := crossHeight G false j)
        ⟨by linarith [e3.1], by linarith [e3.2, e4.1]⟩).2
      simp only [Bool.false_eq_true, if_false] at h
      simpa [drawPoint, PairingBranch.path, Pairing.loop] using div_pos h hK
  · simp only [event] at hm e4
    refine hP.isSlice_cap (x := (l j, false)) hl hr hslab hm hnc
      ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, rfl⟩
      ⟨rfl, div_le_div_of_nonneg_right ?_ hK.le, rfl⟩ ?_ fun y hy => ?_
    · show -(3 / 2) ≤ _; linarith [hlo.1]
    · show -(3 / 2) ≤ _; linarith [hlo.1]
    · rw [point_scaled, point_scaled]
      exact congrArg (drawPoint G c) (loop_top hc j)
    · refine point_lt_of_isBefore hc row l m (abscissa_loop_lt hc j ⟨?_, ?_⟩)
      · have := hy.1
        rw [div_le_iff₀ hK] at this
        linarith [hlo.1]
      · have := hy.2
        rw [lt_div_iff₀ hK] at this
        linarith

include hP hQ in
/-- A block of slices below the rest of the word. -/
theorem isWordPicture_blockWord {k : ℕ} (hk : k < 4) {w : List (Slice C Coupon)} {top : ℝ}
    (htop : cutLevel G (k + 1) / tiltScale G < top)
    (hw : ∀ s, IsWordPicture P w s (cutLevel G (k + 1) / tiltScale G) top) :
    ∀ s, IsWordPicture P (blockWord (stageEnds k) (stageEnds (k + 1)) (linkSlice k) row
      ((List.finRange G).map fun j => (l j, m j)) ++ w) s (cutLevel G k / tiltScale G) top := by
  have key : ∀ d t, t + d = G → ∀ s, IsWordPicture P (blockWord (stageEnds k) (stageEnds (k + 1))
      (linkSlice k)
      (row ++ (((List.finRange G).take t).map fun i => (l i, m i)).flatMap (stageEnds (k + 1)))
      (((List.finRange G).drop t).map fun i => (l i, m i)) ++ w) s
      (slabLevel hc k t / tiltScale G) top := by
    intro d
    induction d with
    | zero =>
      intro t ht s
      obtain rfl : t = G := by simpa using ht
      rw [slabLevel_genus, List.drop_eq_nil_of_le (by simp)]
      simpa [blockWord] using hw s
    | succ d ih =>
      intro t ht s
      have hlen : t < (List.finRange G).length := by simp; omega
      obtain ⟨⟨-, ha'⟩, ⟨hb', hb⟩, -⟩ := slabLevel_spec hc hk ⟨t, by omega⟩
      rw [List.drop_eq_getElem_cons hlen]
      simp only [List.getElem_finRange, List.map_cons, blockWord, List.cons_append, Fin.cast_mk]
      refine ⟨slabLevel hc k (t + 1) / tiltScale G, ⟨?_, ?_⟩,
        isSlice_event hc row l m hP hQ hk ⟨t, by omega⟩, ?_⟩
      · exact div_lt_div_of_pos_right (ha'.trans hb') (tiltScale_pos G)
      · exact (div_le_div_of_nonneg_right hb (tiltScale_pos G).le).trans_lt htop
      · have h := ih (t + 1) (by omega)
        rw [List.take_succ_eq_append_getElem hlen] at h
        simp only [List.getElem_finRange, Fin.cast_mk, List.map_append, List.map_cons,
          List.map_nil, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc] at h
        exact h _
  intro s
  simpa [slabLevel] using key G 0 (Nat.zero_add G) s

include hP hQ in
/-- The links are shown below the rest of the word. -/
theorem isWordPicture_linksWord {w : List (Slice C Coupon)} {top : ℝ}
    (htop : cutLevel G 4 / tiltScale G < top)
    (hw : ∀ s, IsWordPicture P w s (cutLevel G 4 / tiltScale G) top) (s : List (TangleEnd C)) :
    IsWordPicture P (linksWord row ((List.finRange G).map fun j => (l j, m j)) ++ w) s
      (cutLevel G 0 / tiltScale G) top := by
  have htop' : ∀ k < 4, cutLevel G (k + 1) / tiltScale G < top := fun k hk =>
    (div_le_div_of_nonneg_right (cutLevel_le_cutLevel hk).2 (tiltScale_pos G).le).trans_lt htop
  simp only [linksWord, List.append_assoc]
  refine isWordPicture_blockWord hc row l m hP hQ (k := 0) (by norm_num) (htop' 0 (by norm_num))
    (fun s => ?_) s
  refine isWordPicture_blockWord hc row l m hP hQ (k := 1) (by norm_num) (htop' 1 (by norm_num))
    (fun s => ?_) s
  refine isWordPicture_blockWord hc row l m hP hQ (k := 2) (by norm_num) (htop' 2 (by norm_num))
    (fun s => ?_) s
  exact isWordPicture_blockWord hc row l m hP hQ (k := 3) (by norm_num) (htop' 3 (by norm_num))
    hw s

end SkeinStructure.GraphBasis.Pairing

end
