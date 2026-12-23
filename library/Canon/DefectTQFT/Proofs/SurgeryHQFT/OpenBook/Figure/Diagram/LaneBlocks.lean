/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Screen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Quadrilateral

/-!
# The three blocks of the strands on the screen

Across the screen runs the real part with a twentieth of the imaginary part, to the viewer the
imaginary part backwards.  A strand whose triangle has a corner at the bottom of the page is left
of all strands that have neither extremity as a corner and far in front of them, one with a corner
at the top is right of them and far behind.

Within a block the triangles of the row stand from left to right in the order of their fan.  During
a letter only the window moves, and the strands of its triangles stay between those to its left
and those to its right; in the stage of a word the triangles are those of a letter, renamed.

## Main definitions

* `Stages.isUpperIndex`, `Stages.fanPlace`: the extremity of a triangle of the row and its place.

## Main results

* `Model.IsCentres.centroid_bottom`, `Model.IsCentres.centroid_middle`,
  `Model.IsCentres.centroid_top`: the three blocks.
* `Stages.across_row_lt`, `Stages.across_row_lt_window`, `Stages.across_window_lt_row`: the order
  within a block.
* `Stages.centroid_wordStage`, `Stages.centres_wordStage`: the stages of a word.
-/

open Function Set
open Braid.BraidGroup (adjSwap)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

theorem Coordinates.slant_re (z : ℂ) : (Coordinates.slant z).re = z.re + z.im / 20 := by
  simp [Coordinates.slant]

open Cell (centroid)
open Coordinates (slant slant_re)
open Stages (Ordered)
open Model (Vertex position slitDir mid halfWide peak rename centres)

variable {n : ℕ}

theorem Cell.slant_centroid_re (c : Fin n → ℂ) (t : Ordered (Vertex n)) :
    (slant (centroid c t)).re = (∑ m, (slant (position c (t.1 m))).re) / 3 := by
  simp [centroid, slant_re, Fin.sum_univ_three]
  ring

theorem Cell.centroid_im (c : Fin n → ℂ) (t : Ordered (Vertex n)) :
    (centroid c t).im = (∑ m, (position c (t.1 m)).im) / 3 := by
  simp [centroid, Fin.sum_univ_three]
  ring

namespace Model.IsCentres

variable {c : Fin n → ℂ} (hc : IsCentres c)
include hc

/-- A vertex other than the bottom and the top is in the band of the slits. -/
theorem band {v : Vertex n} (hb : v ≠ .bottom) (ht : v ≠ .top) :
    |(slant (position c v)).re - mid n| ≤ halfWide n + 1 / 20 ∧ |(position c v).im| ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  cases v with
  | bottom => exact absurd rfl hb
  | top => exact absurd rfl ht
  | leftEnd k | rightEnd k =>
    have h₁ := hc.re_mem k
    have h₂ := abs_le.1 (hc.abs_im_le k)
    simp [slant_re, position, slitDir, mid, halfWide, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  | _ =>
    simp [slant_re, position, mid, halfWide, abs_le]
    constructor <;> linarith

/-- **The block at the bottom**: left of the middle and in front. -/
theorem centroid_bottom {t : Ordered (Vertex n)} (hi : Injective t.1) {m : Fin 3}
    (hm : t.1 m = .bottom) (ht : ∀ l, t.1 l ≠ .top) :
    (slant (centroid c t)).re ∈ Icc (mid n - 18 * (n + 1)) (mid n - 15 * (n + 1)) ∧
      -(centroid c t).im ∈ Icc (300 * ((n : ℝ) + 1)) (334 * (n + 1)) := by
  have h : ∀ a : Fin 2, _ := fun a => hc.band (v := t.1 (m.succAbove a))
    (hm ▸ hi.ne (Fin.succAbove_ne m a)) (ht _)
  obtain ⟨a₀, b₀⟩ := h 0
  obtain ⟨a₁, b₁⟩ := h 1
  rw [Cell.slant_centroid_re, Cell.centroid_im, Fin.sum_univ_succAbove _ m,
    Fin.sum_univ_succAbove _ m, Fin.sum_univ_two, Fin.sum_univ_two, hm]
  rw [abs_le] at a₀ a₁ b₀ b₁
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb : (slant (position c .bottom)).re = mid n - peak n / 20 ∧
      (position c .bottom).im = -peak n := by
    simp [slant_re, position]
    ring
  rw [hb.1, hb.2]
  simp only [halfWide, peak, mid, mem_Icc] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The middle block.** -/
theorem centroid_middle {t : Ordered (Vertex n)} (hb : ∀ l, t.1 l ≠ .bottom)
    (ht : ∀ l, t.1 l ≠ .top) :
    |(slant (centroid c t)).re - mid n| ≤ 2 * (n + 1) ∧ |(centroid c t).im| ≤ 1 := by
  have h := fun l => hc.band (hb l) (ht l)
  obtain ⟨a₀, b₀⟩ := h 0
  obtain ⟨a₁, b₁⟩ := h 1
  obtain ⟨a₂, b₂⟩ := h 2
  rw [Cell.slant_centroid_re, Cell.centroid_im, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [abs_le] at *
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [halfWide] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The block at the top**: right of the middle and behind. -/
theorem centroid_top {t : Ordered (Vertex n)} (hi : Injective t.1) {m : Fin 3}
    (hm : t.1 m = .top) (hb : ∀ l, t.1 l ≠ .bottom) :
    (slant (centroid c t)).re ∈ Icc (mid n + 15 * (n + 1)) (mid n + 18 * (n + 1)) ∧
      (centroid c t).im ∈ Icc (300 * ((n : ℝ) + 1)) (334 * (n + 1)) := by
  have h : ∀ a : Fin 2, _ := fun a => hc.band (v := t.1 (m.succAbove a))
    (hb _) (hm ▸ hi.ne (Fin.succAbove_ne m a))
  obtain ⟨a₀, b₀⟩ := h 0
  obtain ⟨a₁, b₁⟩ := h 1
  rw [Cell.slant_centroid_re, Cell.centroid_im, Fin.sum_univ_succAbove _ m,
    Fin.sum_univ_succAbove _ m, Fin.sum_univ_two, Fin.sum_univ_two, hm]
  rw [abs_le] at a₀ a₁ b₀ b₁
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have ht : (slant (position c .top)).re = mid n + peak n / 20 ∧
      (position c .top).im = peak n := by
    simp [slant_re, position]
  rw [ht.1, ht.2]
  simp only [halfWide, peak, mid, mem_Icc] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Model.IsCentres

namespace Stages

variable {N : ℕ}

/-- The corners of a triangle of a stage are distinct. -/
theorem IsStage.injective_corners {c : Fin n → ℂ} {T : Fin N → Ordered (Vertex n)}
    (h : IsStage c T) (x : Fin N) : Injective (T x).1 := by
  intro a b e
  have := h.cross_pos x
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (exfalso
       simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
       cases hr : (T x).2 <;> simp [hr, e, Model.cross] at this <;> linarith)

/-! ### The row -/

/-- Whether a triangle of the row has a corner at the top rather than at the bottom. -/
def isUpperIndex : Index n → Bool
  | .inl (_, b) => b
  | .inr (.inl (_, b)) => b
  | .inr (.inr b) => b

/-- The place of a triangle in the fan about its extremity, from left to right. -/
def fanPlace : Index n → ℕ
  | .inr (.inr false) => 0
  | x => column x + 1

/-- The two sides of a triangle of the row, left and right. -/
def rowSides : Index n → Vertex n × Vertex n
  | .inl (k, _) => (.leftEnd k, .rightEnd k)
  | .inr (.inl (g, _)) => (gapLeft g, gapRight g)
  | .inr (.inr false) => (.leftDown, .leftUp)
  | .inr (.inr true) => (.rightDown, .rightUp)

theorem sum_row {M : Type*} [AddCommMonoid M] (f : Vertex n → M) (x : Index n) :
    ∑ m, f (row x m) =
      f (bif isUpperIndex x then .top else .bottom) + f (rowSides x).1 + f (rowSides x).2 := by
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
    simp [row, isUpperIndex, rowSides, Fin.sum_univ_three] <;> abel

theorem slant_centroid_row (c : Fin n → ℂ) (x : Index n) :
    (slant (centroid c (rowTable n (number n x)))).re =
      ((slant (position c (bif isUpperIndex x then .top else .bottom))).re +
        (slant (position c (rowSides x).1)).re + (slant (position c (rowSides x).2)).re) / 3 := by
  rw [Cell.slant_centroid_re]
  simp only [rowTable, rowStage, Equiv.symm_apply_apply, comp_apply]
  rw [Equiv.sum_comp (turnover (rowClockwise x)) fun m => (slant (position c (row x m))).re,
    sum_row fun v => (slant (position c v)).re]

/-- The sides of the row at rest are increasing. -/
theorem rowSides_lt (x : Index n) :
    (slant (position (slots n) (rowSides x).1)).re <
      (slant (position (slots n) (rowSides x).2)).re := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · simp [rowSides, slant_re, position, slitDir, slots]
    linarith
  · have hg : (g.val : ℝ) ≤ n := by exact_mod_cast Fin.is_le g
    have hl := gapLeft_mem (c := slots n) g fun _ => rfl
    have hr := gapRight_mem (c := slots n) g fun _ => rfl
    obtain ⟨a₁, a₂⟩ := abs_le.1 hl.1
    obtain ⟨b₁, b₂⟩ := abs_le.1 hr.1
    simp only [rowSides, slant_re]
    linarith [hl.2.2, hr.2.2]
  · cases b <;> simp [rowSides, slant_re, position] <;> linarith

/-- Across the screen the neighbours of a gap at rest are at the slits or at the corners. -/
theorem slant_gap (g : Fin (n + 1)) :
    ((g.val = 0 ∧ (slant (position (slots n) (gapLeft g))).re = -39 / 20) ∨
      (1 ≤ g.val ∧ (slant (position (slots n) (gapLeft g))).re =
        (g.val : ℝ) - 1 + 10009 / 200020)) ∧
    ((g.val = n ∧ (slant (position (slots n) (gapRight g))).re = n + 19 / 20) ∨
      (g.val < n ∧ (slant (position (slots n) (gapRight g))).re =
        (g.val : ℝ) - 10009 / 200020)) := by
  constructor
  · unfold gapLeft
    split_ifs with h
    · left
      subst h
      simp [slant_re, position, mid, halfWide]
      ring
    · have hg : 1 ≤ g.val := Nat.one_le_iff_ne_zero.2 fun e => h (Fin.ext e)
      refine Or.inr ⟨hg, ?_⟩
      simp [slant_re, position, slots, slitDir, Fin.val_pred, Nat.cast_sub hg]
      ring
  · unfold gapRight
    split_ifs with h
    · left
      subst h
      simp [slant_re, position, mid, halfWide]
      ring
    · have hg : g.val < n := lt_of_le_of_ne (Fin.is_le g) fun e => h (Fin.ext (by simpa using e))
      refine Or.inr ⟨hg, ?_⟩
      simp [slant_re, position, slots, slitDir]
      ring

/-- Across the screen the ends of a slit at rest. -/
theorem slant_end (k : Fin n) :
    (slant (position (slots n) (.leftEnd k))).re = (k.val : ℝ) - 10009 / 200020 ∧
      (slant (position (slots n) (.rightEnd k))).re = (k.val : ℝ) + 10009 / 200020 := by
  constructor <;> simp [slant_re, position, slots, slitDir] <;> ring

/-- A later triangle of a fan lies to the right of an earlier one. -/
theorem rowSides_le {x y : Index n} (hb : isUpperIndex x = isUpperIndex y)
    (h : fanPlace x < fanPlace y) :
    (slant (position (slots n) (rowSides x).2)).re ≤
      (slant (position (slots n) (rowSides y).1)).re := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hlt : ∀ {a b : ℕ}, a < b → (a : ℝ) + 1 ≤ b := fun h => by exact_mod_cast h
  have hle : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have hup : (slant (position (slots n) Vertex.leftUp)).re = -39 / 20 := by
    simp [slant_re, position, mid, halfWide]; ring
  have hdown : (slant (position (slots n) Vertex.rightDown)).re = n + 19 / 20 := by
    simp [slant_re, position, mid, halfWide]; ring
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · have hk := hlt k.isLt
    rw [show (rowSides (.inl (k, b) : Index n)).2 = .rightEnd k from rfl, (slant_end k).2]
    rcases y with ⟨k', b'⟩ | ⟨g', b'⟩ | b' <;> cases b <;> cases b' <;>
      simp [isUpperIndex, fanPlace, column] at hb h <;>
      simp only [rowSides, hdown, (slant_end _).1]
    all_goals first
      | linarith [hlt (show k.val < k'.val by omega)]
      | linarith
      | (rcases (slant_gap g').1 with ⟨hg', e'⟩ | ⟨hg', e'⟩
         · omega
         · linarith [hlt (show k.val < g'.val by omega)])
  · rw [show (rowSides (.inr (.inl (g, b)) : Index n)).2 = gapRight g from rfl]
    have hg' := hle (Fin.is_le g)
    rcases y with ⟨k', b'⟩ | ⟨g', b'⟩ | b' <;> cases b <;> cases b' <;>
      simp [isUpperIndex, fanPlace, column] at hb h <;>
      simp only [rowSides, hdown, (slant_end _).1]
    all_goals rcases (slant_gap g).2 with ⟨hg, e⟩ | ⟨hg, e⟩
    all_goals first
      | omega
      | linarith [hle (show g.val ≤ k'.val by omega)]
      | linarith
      | (rcases (slant_gap g').1 with ⟨hg₁, e'⟩ | ⟨hg₁, e'⟩
         · omega
         · linarith [hlt (show g.val < g'.val by omega)])
  · cases b
    · rw [show (rowSides (.inr (.inr false) : Index n)).2 = .leftUp from rfl, hup]
      rcases y with ⟨k', b'⟩ | ⟨g', b'⟩ | b' <;> cases b' <;>
        simp [isUpperIndex, fanPlace, column] at hb h <;>
        simp only [rowSides, (slant_end _).1]
      all_goals first
        | linarith [hle (Nat.zero_le k'.val)]
        | (rcases (slant_gap g').1 with ⟨hg', e'⟩ | ⟨hg', e'⟩ <;>
            linarith [hle (Nat.zero_le g'.val)])
    · rcases y with ⟨k', b'⟩ | ⟨g', b'⟩ | b' <;> cases b' <;>
        simp [isUpperIndex, fanPlace, column] at hb h <;> omega

/-- **The order of the row within a block**, wherever the slits of the two triangles rest. -/
theorem across_row_lt {c : Fin n → ℂ} {x y : Index n}
    (hx : ∀ l, position c (row x l) = position (slots n) (row x l))
    (hy : ∀ l, position c (row y l) = position (slots n) (row y l))
    (hb : isUpperIndex x = isUpperIndex y) (h : fanPlace x < fanPlace y) :
    (slant (centroid c (rowTable n (number n x)))).re <
      (slant (centroid c (rowTable n (number n y)))).re := by
  have e : ∀ z : Index n, (∀ l, position c (row z l) = position (slots n) (row z l)) →
      centroid c (rowTable n (number n z)) = centroid (slots n) (rowTable n (number n z)) :=
    fun z hz => by simp [centroid, rowTable, rowStage, hz]
  rw [e x hx, e y hy, slant_centroid_row, slant_centroid_row, hb]
  linarith [rowSides_lt x, rowSides_lt y, rowSides_le hb h]

/-- A triangle of the row has one extremity as a corner, the one its index names. -/
theorem rowTable_corners (x : Index n) :
    (∃ m, (rowTable n (number n x)).1 m = bif isUpperIndex x then .top else .bottom) ∧
      ∀ l, (rowTable n (number n x)).1 l ≠ bif isUpperIndex x then .bottom else .top := by
  simp only [rowTable, rowStage, Equiv.symm_apply_apply, comp_apply]
  refine ⟨?_, fun l => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, row x m = bif isUpperIndex x then .top else .bottom := by
      rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
        simp [Fin.exists_fin_succ, row, isUpperIndex]
    exact ⟨turnover (rowClockwise x) m, by rw [turnover_turnover]; exact hm⟩
  · have : ∀ m, row x m ≠ bif isUpperIndex x then .bottom else .top := by
      intro m
      rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;> fin_cases m <;>
        simp [row, isUpperIndex, gapLeft, gapRight] <;> split_ifs <;> simp
    exact this _

/-! ### A window -/

variable {i : Fin (n - 1)}

/-- Outside a window the slits of the row rest. -/
theorem position_row_of_outside (ζ : ℂ) {x : Index n} (hx : ∀ j, windowIndex i j ≠ x)
    (l : Fin 3) :
    position (crossingCentres i ζ) (row x l) = position (slots n) (row x l) := by
  have key : ∀ m : Fin n, (Vertex.leftEnd m = row x l ∨ Vertex.rightEnd m = row x l) →
      crossingCentres i ζ m = slots n m := fun m hm => by
    have hout : ¬ (m.val = i.val ∨ m.val = i.val + 1) := fun e => by
      obtain ⟨j, hj⟩ := exists_windowIndex_of_slit
        (hm.imp (fun h => ⟨l, h.symm⟩) fun h => ⟨l, h.symm⟩) e
      exact hx j hj
    rw [not_or] at hout
    exact crossingCentres_of_ne i ζ hout.1 hout.2
  cases hv : row x l with
  | leftEnd m => simp only [position, key m (Or.inl hv.symm)]
  | rightEnd m => simp only [position, key m (Or.inr hv.symm)]
  | _ => rfl

/-- A triangle outside a window is left or right of it in its fan. -/
theorem fanPlace_lt_or_lt (i : Fin (n - 1)) {x : Index n} (hx : ∀ j, windowIndex i j ≠ x) :
    fanPlace x < fanPlace (.inr (.inl (⟨i, by omega⟩, isUpperIndex x)) : Index n) ∨
      fanPlace (.inr (.inl (⟨i + 2, by omega⟩, isUpperIndex x)) : Index n) < fanPlace x := by
  have hout : column x < 4 * i.val ∨ 4 * i.val + 10 ≤ column x := by
    by_contra h
    rw [not_or, not_lt, not_le] at h
    obtain ⟨j, hj⟩ := exists_windowIndex h.1 h.2
    exact hx j hj
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
    simp [fanPlace, isUpperIndex, column] at hout ⊢ <;> omega

/-- The corners of a window other than the extremities lie between those of its neighbours. -/
theorem across_embed_mem {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {u : Local} (hb : u ≠ .bot) (ht : u ≠ .top) :
    (slant (position (crossingCentres i ζ) (embed i u))).re ∈
      Icc (slant (position (slots n) (gapLeft ⟨i, by omega⟩))).re
        (slant (position (slots n) (gapRight ⟨i + 2, by omega⟩))).re := by
  have hl := gapLeft_mem (c := slots n) ⟨i.val, by omega⟩ fun _ => rfl
  have hr := gapRight_mem (c := slots n) ⟨i.val + 2, by omega⟩ fun _ => rfl
  obtain ⟨a₁, a₂⟩ := abs_le.1 hl.1
  obtain ⟨b₁, b₂⟩ := abs_le.1 hr.1
  obtain ⟨x₁, x₂⟩ := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  obtain ⟨y₁, y₂⟩ := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hl' := hl.2.2
  have hr' := hr.2.2
  rw [position_embed, mem_Icc]
  push_cast at hl' hr'
  cases u
  case bot => exact absurd rfl hb
  case top => exact absurd rfl ht
  case p =>
    simp only [Corners.place, corners, add_sub_cancel]
    exact ⟨le_rfl, by simp only [slant_re]; linarith⟩
  case q =>
    simp only [Corners.place, corners, add_sub_cancel]
    exact ⟨by simp only [slant_re]; linarith, le_rfl⟩
  all_goals
    simp [slant_re, Corners.place, crossingMid, slitDir]
    constructor <;> linarith

/-- **A triangle to the left of a window** is left of all its triangles in the same block. -/
theorem across_row_lt_window {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {x : Index n}
    (hx : fanPlace x < fanPlace (.inr (.inl (⟨i, by omega⟩, isUpperIndex x)) : Index n))
    (hout : ∀ j, windowIndex i j ≠ x) {t : Ordered Local} {m : Fin 3}
    (hm : t.1 m = bif isUpperIndex x then .top else .bot)
    (ht : ∀ l, l ≠ m → t.1 l ≠ .bot ∧ t.1 l ≠ .top) :
    (slant (centroid (crossingCentres i ζ) (rowTable n (number n x)))).re <
      (slant (centroid (crossingCentres i ζ) (renameTri (embed i) t))).re := by
  have h₀ := across_embed_mem (i := i) hζ (ht _ (Fin.succAbove_ne m 0)).1
    (ht _ (Fin.succAbove_ne m 0)).2
  have h₁ := across_embed_mem (i := i) hζ (ht _ (Fin.succAbove_ne m 1)).1
    (ht _ (Fin.succAbove_ne m 1)).2
  have hle := rowSides_le (y := .inr (.inl (⟨i, by omega⟩, isUpperIndex x)))
    (by simp [isUpperIndex]) hx
  have hlt := rowSides_lt x
  have e : centroid (crossingCentres i ζ) (rowTable n (number n x)) =
      centroid (slots n) (rowTable n (number n x)) := by
    simp [centroid, rowTable, rowStage, position_row_of_outside ζ hout]
  have hext : position (crossingCentres i ζ) (embed i (t.1 m)) =
      position (slots n) (bif isUpperIndex x then .top else .bottom) := by
    rw [hm]
    cases isUpperIndex x <;> rfl
  rw [e, slant_centroid_row, Cell.slant_centroid_re, Fin.sum_univ_succAbove _ m, Fin.sum_univ_two]
  simp only [renameTri, comp_apply, hext, rowSides] at *
  linarith [h₀.1, h₁.1]

/-- **A triangle to the right of a window** is right of all its triangles in the same block. -/
theorem across_window_lt_row {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {x : Index n}
    (hx : fanPlace (.inr (.inl (⟨i + 2, by omega⟩, isUpperIndex x)) : Index n) < fanPlace x)
    (hout : ∀ j, windowIndex i j ≠ x) {t : Ordered Local} {m : Fin 3}
    (hm : t.1 m = bif isUpperIndex x then .top else .bot)
    (ht : ∀ l, l ≠ m → t.1 l ≠ .bot ∧ t.1 l ≠ .top) :
    (slant (centroid (crossingCentres i ζ) (renameTri (embed i) t))).re <
      (slant (centroid (crossingCentres i ζ) (rowTable n (number n x)))).re := by
  have h₀ := across_embed_mem (i := i) hζ (ht _ (Fin.succAbove_ne m 0)).1
    (ht _ (Fin.succAbove_ne m 0)).2
  have h₁ := across_embed_mem (i := i) hζ (ht _ (Fin.succAbove_ne m 1)).1
    (ht _ (Fin.succAbove_ne m 1)).2
  have hle := rowSides_le (x := .inr (.inl (⟨i + 2, by omega⟩, isUpperIndex x)))
    (by simp [isUpperIndex]) hx
  have hlt := rowSides_lt x
  have e : centroid (crossingCentres i ζ) (rowTable n (number n x)) =
      centroid (slots n) (rowTable n (number n x)) := by
    simp [centroid, rowTable, rowStage, position_row_of_outside ζ hout]
  have hext : position (crossingCentres i ζ) (embed i (t.1 m)) =
      position (slots n) (bif isUpperIndex x then .top else .bottom) := by
    rw [hm]
    cases isUpperIndex x <;> rfl
  rw [e, slant_centroid_row, Cell.slant_centroid_re, Fin.sum_univ_succAbove _ m, Fin.sum_univ_two]
  simp only [renameTri, comp_apply, hext, rowSides] at *
  linarith [h₀.2, h₁.2]

/-- A middle triangle of a window lies between the neighbours of the window. -/
theorem across_window_mem {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {t : Ordered Local}
    (ht : ∀ l, t.1 l ≠ .bot ∧ t.1 l ≠ .top) :
    (slant (centroid (crossingCentres i ζ) (renameTri (embed i) t))).re ∈
      Icc (slant (position (slots n) (gapLeft ⟨i, by omega⟩))).re
        (slant (position (slots n) (gapRight ⟨i + 2, by omega⟩))).re := by
  have h := fun l => across_embed_mem (i := i) hζ (ht l).1 (ht l).2
  rw [Cell.slant_centroid_re, Fin.sum_univ_three, mem_Icc]
  simp only [renameTri, comp_apply, mem_Icc] at h ⊢
  constructor <;> linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]

/-- A slot beside a window is beside all that moves in it. -/
theorem slot_lt_window {k : Fin n} (hk : k.val < i.val) :
    (k.val : ℝ) < (slant (position (slots n) (gapLeft ⟨i, by omega⟩))).re := by
  have h := rowSides_le (x := .inl (k, false)) (y := .inr (.inl (⟨i, by omega⟩, false)))
    rfl (by simp [fanPlace, column]; omega)
  refine lt_of_lt_of_le ?_ h
  simp [rowSides, slant_re, position, slitDir, slots]
  linarith

/-- A slot beside a window on the right. -/
theorem window_lt_slot {k : Fin n} (hk : i.val + 1 < k.val) :
    (slant (position (slots n) (gapRight ⟨i + 2, by omega⟩))).re < k.val := by
  have h := rowSides_le (x := .inr (.inl (⟨i + 2, by omega⟩, false))) (y := .inl (k, false))
    rfl (by simp [fanPlace, column]; omega)
  refine lt_of_le_of_lt h ?_
  simp [rowSides, slant_re, position, slitDir, slots]
  linarith

/-- A triangle of a window has at most one corner at an extremity. -/
theorem windowTable_extremity_unique : ∀ (b : Bool) (k : Fin 10) (j : Fin 10) (l l' : Fin 3),
    ((windowTable b k j).1 l = .bot ∨ (windowTable b k j).1 l = .top) →
      ((windowTable b k j).1 l' = .bot ∨ (windowTable b k j).1 l' = .top) → l = l' := by
  decide +kernel

/-! ### The stages of a word -/

/-- The table of a word within a letter is that of the letter, renamed. -/
theorem after_take_wordFlips : ∀ (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
    (v : List (Fin (n - 1) × Bool)) {k : ℕ}, k ≤ 9 → ∀ x,
    after (rowTable n) ((wordFlips (u ++ a :: v)).take (9 * u.length + k)) x =
      renameTri (rename (Braid.strandPerm u).symm)
        (after (rowTable n) ((letterFlips a).take k) (wordIndex u x))
  | [], a, v, k, hk, x => by
    rw [List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add, wordFlips,
      List.take_append_of_le_length (by rw [length_letterFlips]; exact hk), wordIndex,
      Braid.strandPerm_nil]
    simp [renameTri, ← Equiv.Perm.inv_def, rename_one]
  | c :: u, a, v, k, hk, x => by
    obtain ⟨h, -⟩ := after_map (g := rename (adjSwap n c.1)) (closeIndex c).symm.injective
      ((wordFlips (u ++ a :: v)).take (9 * u.length + k))
      (fun f hf => pair_ne_of_mem_wordFlips (List.mem_of_mem_take hf)) (rowTable n)
      (after (rowTable n) (letterFlips c)) (after_letterFlips_symm c)
    rw [List.cons_append, wordFlips, List.length_cons,
      show 9 * (u.length + 1) + k = (letterFlips c).length + (9 * u.length + k) by
        rw [length_letterFlips]; ring,
      List.take_length_add_append, ← List.map_take, after_append,
      ← (closeIndex c).symm_apply_apply x, h, after_take_wordFlips u a v hk, wordIndex,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Braid.strandPerm_cons]
    simp only [renameTri, ← comp_assoc, ← rename_mul]
    rfl

/-- **The centres of a word within a letter.** -/
theorem centres_wordStage : ∀ (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
    (v : List (Fin (n - 1) × Bool)) {t : ℝ}, t ∈ Icc (u.length : ℝ) (u.length + 1) →
    centres (u ++ a :: v) t = letterPath a (t - u.length) ∘ Braid.strandPerm u
  | [], a, v, t, ht => by
    funext k
    simp only [List.length_nil, Nat.cast_zero, zero_add] at ht
    simp [Braid.strand_cons_of_le a v k ht.2, Braid.strandPerm_nil]
  | c :: u, a, v, t, ht => by
    funext k
    simp only [List.length_cons, Nat.cast_succ] at ht ⊢
    have h₁ : 1 ≤ t := by linarith [ht.1, (u.length.cast_nonneg : (0 : ℝ) ≤ u.length)]
    have ih := congrFun (centres_wordStage u a v (t := t - 1)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩) (adjSwap n c.1 k)
    simp only [comp_apply, List.cons_append] at ih ⊢
    rw [show centres (c :: (u ++ a :: v)) t k = centres (u ++ a :: v) (t - 1) (adjSwap n c.1 k)
      from Braid.strand_cons_of_one_le c _ k h₁, ih, Braid.strandPerm_cons, Equiv.Perm.mul_apply,
      show t - 1 - (u.length : ℝ) = t - (u.length + 1) by ring]

/-- **The strands of a word within a letter** are those of the letter. -/
theorem centroid_wordStage (u : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
    (v : List (Fin (n - 1) × Bool)) {k : ℕ} (hk : k ≤ 9) {t : ℝ}
    (ht : t ∈ Icc (u.length : ℝ) (u.length + 1)) (x : Fin (4 * (n + 1))) :
    centroid (centres (u ++ a :: v) t)
        (after (rowTable n) ((wordFlips (u ++ a :: v)).take (9 * u.length + k)) x) =
      centroid (letterPath a (t - u.length))
        (after (rowTable n) ((letterFlips a).take k) (wordIndex u x)) := by
  rw [centres_wordStage u a v ht, after_take_wordFlips u a v hk x]
  simp only [centroid, renameTri, comp_apply]
  refine congrArg ((1 / 3 : ℝ) • ·) (Finset.sum_congr rfl fun m _ => ?_)
  rw [← Model.position_rename]
  congr 1
  · rw [← comp_apply (f := rename (Braid.strandPerm u))
      (g := rename (Braid.strandPerm u).symm), ← rename_mul, ← Equiv.Perm.inv_def,
      mul_inv_cancel, rename_one]
    rfl

/-- The stages after the flips at rest are those of the word. -/
theorem after_take_bookFlips (w : List (Fin (n - 1) × Bool)) (m : ℕ) :
    after (rowTable n) ((bookFlips w).take ((staticFlips n).length + m)) =
      after (rowTable n) ((wordFlips (bookWord w)).take m) := by
  rw [bookFlips, List.take_length_add_append, after_append, (runs_staticFlips n).2]

end Stages

end DefectTQFT.SurgeryHQFT.OpenBook

end
