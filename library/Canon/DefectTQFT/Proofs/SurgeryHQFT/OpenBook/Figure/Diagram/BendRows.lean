/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneBlocks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Bands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Turning

/-!
# The bends of the flips of a letter

At a flip of a letter the legs of the spider end in three bands.  A point in a band that is on one
side of all ends in its band is a spectator of the bend; the triangles and slots of the row
outside the window are in bands beyond its neighbours.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.legEnd`: the lanes at the ends of the legs of a flip.

## Main results

* `diagonal_turnTime`: the slits stand diagonally at the flips.
* `isBend_of_apart`: spectators.
* `inBand_row_beyond`, `inBand_slot_beyond`: the strands outside the window.
-/

open Finset Function
open DefectTQFT.SurgeryHQFT.BendTransfer (InBand IsBend)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex position peak mid halfWide slitDir)

variable {n : ℕ}

/-- The lanes at the ends of the legs of the flip `k` of the letter at `i`, the direction from the
left to the right slit being `ζ`. -/
def legEnd (i : Fin (n - 1)) (b : Bool) (k : Fin 9) (ζ : ℂ) (e : Bool × Bool) : ℂ :=
  Cell.centroid (crossingCentres i ζ) (renameTri (embed i)
    (bif e.1 then (windowFlip b k).upper e.2 else (windowFlip b k).lower e.2))

/-- **The barycentre of a triangle of a window** from its six corners. -/
theorem centroid_embed (i : Fin (n - 1)) (ζ : ℂ) (t : Ordered Local) :
    Cell.centroid (crossingCentres i ζ) (renameTri (embed i) t) =
      crossingMid i + (corners i).mean ζ (twice t.1) := by
  simp [Cell.centroid, renameTri, Corners.mean_twice, position_embed, Fin.sum_univ_three,
    Complex.real_smul]
  ring

/-- A slot of a window from its six corners. -/
theorem crossingCentres_eq_mean (i : Fin (n - 1)) (ζ : ℂ) (r : Bool) :
    crossingCentres i ζ ⟨i.val + r.toNat, by cases r <;> simp <;> omega⟩ =
      crossingMid i + (corners i).mean ζ (slotEnds r) := by
  rw [Corners.mean_slotEnds]
  cases r <;> simp [crossingCentres, sub_eq_add_neg]

theorem legEnd_eq (i : Fin (n - 1)) (b : Bool) (k : Fin 9) (ζ : ℂ) (e : Bool × Bool) :
    legEnd i b k ζ e = crossingMid i + (corners i).mean ζ (flipEnd b k e) :=
  centroid_embed i ζ _

/-- The bands of a window are those of the page. -/
theorem inBand_crossingMid (i : Fin (n - 1)) {ℓ : ℤ} {z : ℂ}
    (h : InBand (corners i).axisAt (corners i).high ℓ z) :
    InBand (mid n) (peak n) ℓ (crossingMid i + z) := by
  refine ⟨?_, by simpa [crossingMid, corners] using h.2⟩
  have := h.1
  simp only [corners, crossingMid, Complex.add_re, Complex.natCast_re] at this ⊢
  norm_num at this ⊢
  convert this using 2
  ring

/-- **At the flips of a letter the slits stand diagonally.** -/
theorem diagonal_turnTime (b : Bool) (k : Fin 9) :
    Corners.Diagonal (isBack b k) (bif b then
      -direction (1 - Real.smoothTransition (turnTime b (k + 1)))
      else direction (Real.smoothTransition (turnTime b (k + 1)))) := by
  have hq : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have : (14 / 10 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hq' : Real.sqrt 2 / 2 ≤ (71 / 100 : ℝ) := by
    have : Real.sqrt 2 ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have c₁ : (direction (1 / 4)).re = Real.sqrt 2 / 2 := by
    simp only [direction, mul_one_div, Real.cos_pi_div_four]
  have c₃ : (direction (3 / 4)).re = -(Real.sqrt 2 / 2) := by
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, direction_one_sub, Complex.neg_re,
      Complex.conj_re, c₁]
  have e₁ : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have e₃ : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  refine ⟨le_of_eq ?_, ?_⟩
  · cases b <;> simp [norm_direction]
  have h9 : k.val + 1 ≤ 9 := k.isLt
  simp only [turnTime, Nat.succ_ne_zero, if_false, if_pos h9, isBack]
  cases b <;> simp only [cond_true, cond_false] <;> split_ifs with h <;>
    simp only [smoothTransition_quarter, smoothTransition_three_quarters, e₁, e₃] <;>
    first
      | (rw [decide_eq_true (by omega)]
         simp only [cond_true, Complex.neg_re, c₁, c₃, neg_neg, Set.mem_Icc]
         exact ⟨hq, hq'⟩)
      | (rw [decide_eq_false (by omega)]
         simp only [cond_false, Complex.neg_re, c₁, c₃, neg_neg, Set.mem_Icc]
         exact ⟨hq, hq'⟩)

variable (i : Fin (n - 1)) {b : Bool} {k : Fin 9} {ζ : ℂ} {ε : ℝ}

/-- A point in a band apart from the legs of its band is a spectator. -/
theorem isBend_of_apart (hζ : Corners.Diagonal (isBack b k) ζ) (hε : 0 ≤ ε)
    (hε' : ε * peak n ≤ 1 / 10) {p : ℂ} {ℓ : ℤ} (hℓ : |ℓ| ≤ 1)
    (hp : InBand (mid n) (peak n) ℓ p)
    (hapart : (∀ e, endLevel b k e = ℓ → (legEnd i b k ζ e).re + 1 / 8 ≤ p.re) ∨
      ∀ e, endLevel b k e = ℓ → p.re + 1 / 8 ≤ (legEnd i b k ζ e).re) :
    IsBend (mid n) (peak n) (bendWeight b k ε) (legEnd i b k ζ) (endLevel b k) (homeLevel b k)
      p ℓ := by
  have hpk : 1000 ≤ peak n := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [peak]
    linarith
  refine
    { high := hpk
      nonneg := bendWeight_nonneg b k hε ?_
      total := sum_bendWeight b k ε
      small := (mul_le_mul_of_nonneg_right (sum_bendWeight_away b k hε) (by linarith)).trans hε'
      level := fun e => abs_levelOf (flipEnd_levels b k e).1
      spectator_level := hℓ
      ends := fun e => ?_
      spectator := hp
      apart := hapart }
  · nlinarith [mul_le_mul_of_nonneg_left hpk hε]
  · rw [legEnd_eq]
    exact inBand_crossingMid i ((corners i).inBand_mean hζ.1 (flipEnd_levels b k e).1)

/-- The abscissa of the vertex before a gap at rest. -/
theorem re_gapLeft (g : Fin (n + 1)) : (position (slots n) (gapLeft g)).re =
    if g.val = 0 then (-2 : ℝ) else (g.val : ℝ) - 1 + 9999 / 200020 := by
  unfold gapLeft
  split_ifs with h h' h'
  · simp [position, mid, halfWide]; ring
  · exact absurd (by simp [h]) h'
  · exact absurd (Fin.ext h') h
  · simp [position, slots, slitDir, Fin.val_pred, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h')]
    ring

/-- The abscissa of the vertex after a gap at rest. -/
theorem re_gapRight (g : Fin (n + 1)) : (position (slots n) (gapRight g)).re =
    if g.val = n then (n : ℝ) + 1 else (g.val : ℝ) - 9999 / 200020 := by
  unfold gapRight
  split_ifs with h h' h'
  · simp [position, mid, halfWide]; ring
  · exact absurd (by simp [h]) h'
  · exact absurd (Fin.ext h') h
  · simp [position, slots, slitDir]
    ring

/-- The neighbours of a window. -/
theorem re_corners (i : Fin (n - 1)) :
    (corners i).left.re + i.val + 1 / 2 = (if i.val = 0 then (-2 : ℝ)
      else (i.val : ℝ) - 1 + 9999 / 200020) ∧
    (corners i).right.re + i.val + 1 / 2 = (if i.val + 2 = n then (n : ℝ) + 1
      else (i.val : ℝ) + 2 - 9999 / 200020) := by
  constructor
  · simp only [corners, crossingMid, Complex.sub_re, re_gapLeft]
    split_ifs <;> simp <;> ring
  · simp only [corners, crossingMid, Complex.sub_re, re_gapRight]
    split_ifs <;> simp <;> ring

/-- The mean of the stand-ins beyond the window. -/
theorem re_mean_beyond (i : Fin (n - 1)) (ζ : ℂ) (r : Bool) {ℓ : ℤ} :
    (crossingMid i + (corners i).mean ζ (beyond r ℓ)).re =
      if ℓ = 0 then i.val + 1 / 2 + (bif r then (corners i).right.re else (corners i).left.re)
      else (mid n + 2 * (i.val + 1 / 2 +
        bif r then (corners i).right.re else (corners i).left.re)) / 3 := by
  rcases lt_trichotomy ℓ 0 with h | h | h <;> cases r <;>
    simp [beyond, Corners.mean, h, Fin.sum_univ_succ, Corners.place, crossingMid, lt_asymm, ne_of_lt,
      ne_of_gt] <;>
    simp [corners, crossingMid] <;> ring

/-- **A triangle of the row outside the window** is in the band of its extremity, beyond the
window on the side of its place in the fan. -/
theorem inBand_row_beyond (ζ : ℂ) (x : Index n) (hx : ∀ j, windowIndex i j ≠ x) (r : Bool) :
    InBand (mid n) (peak n) (bif isUpperIndex x then 1 else -1)
        (Cell.centroid (crossingCentres i ζ) (row x, r)) ∧
      bif decide (4 * i.val + 10 < fanPlace x) then
        (crossingMid i + (corners i).mean ζ (beyond true (bif isUpperIndex x then 1 else -1))).re ≤
          (Cell.centroid (crossingCentres i ζ) (row x, r)).re
      else (Cell.centroid (crossingCentres i ζ) (row x, r)).re ≤
        (crossingMid i + (corners i).mean ζ (beyond false (bif isUpperIndex x then 1 else -1))).re := by
  have hc : ∀ m : Fin n, (.leftEnd m ∈ Set.range (row x) ∨ .rightEnd m ∈ Set.range (row x)) →
      crossingCentres i ζ m = slots n m := fun m hm => crossingCentres_of_ne i ζ
    (fun e => (exists_windowIndex_of_slit hm (Or.inl e)).elim fun j hj => hx j hj)
    fun e => (exists_windowIndex_of_slit hm (Or.inr e)).elim fun j hj => hx j hj
  have hsame : ∀ l, position (crossingCentres i ζ) (row x l) = position (slots n) (row x l) := by
    intro l
    cases hu : row x l <;> simp only [position]
    · rw [hc _ (Or.inl ⟨l, hu⟩)]
    · rw [hc _ (Or.inr ⟨l, hu⟩)]
  have hz : Cell.centroid (crossingCentres i ζ) (row x, r) =
      (1 / 3 : ℝ) • (position (slots n) (row x 0) + position (slots n) (row x 1) +
        position (slots n) (row x 2)) := by
    simp [Cell.centroid, Fin.sum_univ_three, hsame]
  have hcol : column x < 4 * i.val ∨ 4 * i.val + 10 ≤ column x := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := exists_windowIndex h.1 h.2
    exact hx j hj
  obtain ⟨hL, hR⟩ := re_corners i
  have hi : (i.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i.val + 2 ≤ n)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  -- the two corners in the middle band, left or right of the window
  obtain ⟨u, v, hband, hside, hre, him⟩ : ∃ u v : ℂ,
      (|u.im| ≤ 1 ∧ |v.im| ≤ 1 ∧ -2 ≤ u.re ∧ u.re ≤ n + 1 ∧ -2 ≤ v.re ∧ v.re ≤ n + 1) ∧
      ((decide (4 * i.val + 10 < fanPlace x) = false ∧
          u.re ≤ i.val + 1 / 2 + (corners i).left.re ∧ v.re ≤ i.val + 1 / 2 + (corners i).left.re) ∨
        (decide (4 * i.val + 10 < fanPlace x) = true ∧
          i.val + 1 / 2 + (corners i).right.re ≤ u.re ∧
          i.val + 1 / 2 + (corners i).right.re ≤ v.re)) ∧
      (Cell.centroid (crossingCentres i ζ) (row x, r)).re = (mid n + u.re + v.re) / 3 ∧
      (Cell.centroid (crossingCentres i ζ) (row x, r)).im = ((bif isUpperIndex x then (1 : ℝ) else -1) * peak n + u.im + v.im) / 3 := by
    rw [hz]
    rcases x with ⟨m, c⟩ | ⟨g, c⟩ | c
    · refine ⟨position (slots n) (.rightEnd m), position (slots n) (.leftEnd m), ?_, ?_, ?_⟩
      · have : (m.val : ℝ) + 1 ≤ n := by exact_mod_cast m.isLt
        have : (0 : ℝ) ≤ m.val := Nat.cast_nonneg _
        simp [position, slots, slitDir]
        refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rcases hcol with h | h
        · have : (m.val : ℝ) + 1 ≤ i.val := by
            exact_mod_cast (by simp [column] at h; omega : m.val + 1 ≤ i.val)
          left
          refine ⟨by cases c <;> simp [fanPlace, column] at h ⊢ <;> omega, ?_⟩
          split_ifs at hL with h0
          · exact absurd this (by rw [h0]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m.val])
          · simp [position, slots, slitDir]; constructor <;> linarith
        · have hm : i.val + 2 ≤ m.val := by
            cases c <;> simp [column] at h <;> omega
          have : (i.val : ℝ) + 2 ≤ m.val := by exact_mod_cast hm
          right
          refine ⟨by cases c <;> simp [fanPlace, column] at h ⊢ <;> omega, ?_⟩
          split_ifs at hR with h0
          · exact absurd m.isLt (by omega)
          · simp [position, slots, slitDir]; constructor <;> linarith
      · cases c <;> simp [row, isUpperIndex, position] <;> constructor <;> ring
    · refine ⟨position (slots n) (gapRight g), position (slots n) (gapLeft g), ?_, ?_, ?_⟩
      · obtain ⟨a₁, a₂, a₃⟩ := gapLeft_mem (c := slots n) g fun _ => rfl
        obtain ⟨b₁, b₂, b₃⟩ := gapRight_mem (c := slots n) g fun _ => rfl
        have : (g.val : ℝ) ≤ n := by exact_mod_cast Fin.is_le g
        have : (0 : ℝ) ≤ g.val := Nat.cast_nonneg _
        exact ⟨b₁, a₁, by linarith, b₂, a₂, by linarith⟩
      · have hg : g.val + 1 ≤ i.val ∨ i.val + 3 ≤ g.val := by
          cases c <;> simp [column] at hcol <;> omega
        simp only [re_gapLeft, re_gapRight]
        rcases hg with h | h
        · have : (g.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
          have : (0 : ℝ) ≤ g.val := Nat.cast_nonneg _
          left
          refine ⟨by cases c <;> simp [fanPlace, column] <;> omega, ?_⟩
          rw [if_neg (by omega : g.val ≠ n)]
          rw [if_neg (by omega : i.val ≠ 0)] at hL
          split_ifs <;> constructor <;> linarith
        · have : (i.val : ℝ) + 3 ≤ g.val := by exact_mod_cast h
          have : (g.val : ℝ) ≤ n := by exact_mod_cast Fin.is_le g
          right
          refine ⟨by cases c <;> simp [fanPlace, column] <;> omega, ?_⟩
          rw [if_neg (by omega : g.val ≠ 0)]
          rw [if_neg (by omega : i.val + 2 ≠ n)] at hR
          split_ifs <;> constructor <;> linarith
      · cases c <;> simp [row, isUpperIndex, position] <;> constructor <;> ring
    · refine ⟨position (slots n) (bif c then .rightUp else .leftUp),
        position (slots n) (bif c then .rightDown else .leftDown), ?_, ?_, ?_⟩
      · cases c <;> simp [position, mid, halfWide] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · cases c
        · left; simp [position, mid, halfWide, fanPlace]
          split_ifs at hL with h0 <;> linarith
        · right; simp [position, mid, halfWide, fanPlace, column]
          refine ⟨by omega, ?_⟩
          split_ifs at hR with h0 <;> linarith
      · cases c <;> simp [row, isUpperIndex, position] <;> constructor <;> ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hre, abs_le]
    simp only [peak, mid]
    constructor <;> linarith [hband.2.2.1, hband.2.2.2.1, hband.2.2.2.2.1, hband.2.2.2.2.2]
  · have h₁ := abs_le.1 hband.1
    have h₂ := abs_le.1 hband.2.1
    rw [him, abs_le]
    cases isUpperIndex x <;> simp only [cond_true, cond_false] <;> push_cast <;>
      constructor <;> linarith
  · have hlev : (bif isUpperIndex x then (1 : ℤ) else -1) ≠ 0 := by
      cases isUpperIndex x <;> simp
    rw [re_mean_beyond, re_mean_beyond, if_neg hlev, if_neg hlev, hre]
    rcases hside with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> simp only [cond_false, cond_true] <;>
      linarith [h.1, h.2]

/-- **A slot outside the window** is in the middle band, beyond the window on its side. -/
theorem inBand_slot_beyond (ζ : ℂ) {m : Fin n} (h₁ : m.val ≠ i.val) (h₂ : m.val ≠ i.val + 1) :
    InBand (mid n) (peak n) 0 (crossingCentres i ζ m) ∧
      bif decide (i.val + 1 < m.val) then
        (crossingMid i + (corners i).mean ζ (beyond true 0)).re ≤ (crossingCentres i ζ m).re
      else (crossingCentres i ζ m).re ≤ (crossingMid i + (corners i).mean ζ (beyond false 0)).re := by
  have hm : (m.val : ℝ) + 1 ≤ n := by exact_mod_cast m.isLt
  have hm0 : (0 : ℝ) ≤ m.val := Nat.cast_nonneg _
  rw [crossingCentres_of_ne i ζ h₁ h₂]
  refine ⟨⟨?_, by simp [slots]⟩, ?_⟩
  · simp [slots, mid, peak, abs_le]
    constructor <;> linarith
  · obtain ⟨hL, hR⟩ := re_corners i
    rw [re_mean_beyond, re_mean_beyond, if_pos rfl, if_pos rfl]
    simp only [cond_false, cond_true, slots, Complex.natCast_re]
    rcases Nat.lt_or_ge m.val i.val with h | h
    · have : (m.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      rw [decide_eq_false (by omega), cond_false]
      rw [if_neg (by omega : i.val ≠ 0)] at hL
      linarith
    · have : (i.val : ℝ) + 2 ≤ m.val := by exact_mod_cast (by omega : i.val + 2 ≤ m.val)
      rw [decide_eq_true (by omega), cond_true]
      rw [if_neg (by omega : i.val + 2 ≠ n)] at hR
      linarith

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
