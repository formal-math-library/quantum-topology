/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScreen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Drawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneFaces
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.ShownPieces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PathBranch

/-!
# The picture of a book at a time

Outside the windows the picture of a book at a time is the table of the stretch of this time: each
triangle at its middle and each slot at its centre, seen on the screen, and one branch along each.
In a window it is so for the triangles that the flip leaves alone and for the slots, and all
further points are on the four legs of the flip.

## Main definitions

* `Cell.stagePath`: the path on the screen of a triangle of a table or of a slot.
* `Cell.IsShownBook`: what is assumed of the picture.

## Main results

* `Cell.IsShownBook.exists_stageBranches`: the branches of a stretch.
* `Cell.IsShownBook.exists_windowBranches`: those beside a window, and the legs of the window.
* `Cell.IsShownBook.label_of_follows`: their colours and directions.
* `Cell.IsShownBook.deriv_height_ne_zero`: nothing is horizontal in a stretch.
* `Cell.exists_stretch_or_window`: every time is in a stretch or in a window.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule after)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Coordinates (screen screenTime)
open MoveBall (solid)

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)}

/-- **Every time is in a stretch or in a window**, in the units of one flip. -/
theorem exists_stretch_or_window (F : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) F) :
    (∃ k ≤ F, |x - k| ≤ 9 / 20) ∨ ∃ k < F, |x - (k + 1 / 2)| ≤ 1 / 20 := by
  have h₁ := Nat.lt_floor_add_one x
  have h₀ := Nat.floor_le hx.1
  set q := ⌊x⌋₊
  have hq : q ≤ F := Nat.cast_le.1 (h₀.trans hx.2)
  by_cases ha : x ≤ q + 9 / 20
  · exact Or.inl ⟨q, hq, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hlt : q < F := Nat.cast_lt.1 (show (q : ℝ) < F by linarith [hx.2])
  by_cases hb : x ≤ q + 11 / 20
  · exact Or.inr ⟨q, hlt, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · exact Or.inl ⟨q + 1, hlt, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-- A stretch and a window are apart. -/
theorem not_stretch_and_window {x : ℝ} {k j : ℕ} (hk : |x - k| ≤ 9 / 20)
    (hj : |x - (j + 1 / 2)| < 1 / 20) : False := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hk
  obtain ⟨g₀, g₁⟩ := abs_lt.1 hj
  have a : j < k := Nat.cast_lt.1 (show (j : ℝ) < k by linarith)
  have b : (j : ℝ) + 1 ≤ k := by exact_mod_cast a
  linarith

/-- Windows near one time are one. -/
theorem window_unique {x : ℝ} {k j : ℕ} {b b' : ℝ} (hb : b + b' < 1)
    (hk : |x - (k + 1 / 2)| ≤ b) (hj : |x - (j + 1 / 2)| ≤ b') : j = k := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hk
  obtain ⟨g₀, g₁⟩ := abs_le.1 hj
  have a : (j : ℝ) < k + 1 := by linarith
  have c : (k : ℝ) < j + 1 := by linarith
  have a' : j < k + 1 := by exact_mod_cast a
  have c' : k < j + 1 := by exact_mod_cast c
  omega

/-- The direction along a branch of a piece from the senses of the branch and of the piece. -/
private theorem sign_eq {a b σ d : Bool} {w ρ : ℝ} (hw : 0 < RibbonGraphB.outward a * w)
    (hρ : 0 < RibbonGraphB.outward b * ρ) (h : 0 < RibbonGraphB.outward σ * (ρ * w)) :
    (if a then d == b else !(d == b)) = (σ == d) := by
  have key : 0 < RibbonGraphB.outward a * RibbonGraphB.outward b * RibbonGraphB.outward σ := by
    refine pos_of_mul_pos_left ?_ (mul_self_nonneg (ρ * w))
    have h' := mul_pos (mul_pos hw hρ) h
    linarith
  cases a <;> cases b <;> cases σ <;> cases d <;>
    first | rfl | norm_num [RibbonGraphB.outward] at key

/-- **The place on the page** of a triangle of the table after `k` flips or of a slot. -/
def stagePlace (hr : Schedule W T l) (k : ℕ) (x : Fin N ⊕ Fin n) (s : ℝ) : ℂ :=
  Sum.elim (fun i => centroid ((centres W ∘ hr.time) s) (after T (l.take k) i))
    ((centres W ∘ hr.time) s) x

/-- **Its path on the screen**, by height, after a map `ψ`. -/
def stagePath (hr : Schedule W T l) (ε : ℝ) (ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (k : ℕ)
    (x : Fin N ⊕ Fin n) (z : ℝ) : ℝ × ℝ × ℝ :=
  ψ (screen n ε (toSpace (stagePlace hr k x (screenTime ε (axisPoint z)))
    (screenTime ε (axisPoint z))))

/-- **What is assumed of the picture of a book**: spiders straightened and moved in their windows,
then seen on the screen by a map that keeps the height, and slots along the centres. -/
structure IsShownBook (hr : Schedule W T l) (δ : Fin l.length → ℝ)
    (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (B : Fin l.length → Coordinates.SpiderMove)
    (M ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ε : ℝ) (slot : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop where
  straightening : ∀ m, IsStraightening (slope (hr.ratios m)) (δ m) (S m)
  isFit : ∀ k, (B k).IsFit
  maps : ∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ windowPart hr S k,
    (B k).apply r p ∈ windowRoom hr k (1 / 20) ∨ p ∈ (B k).still
  moved : IsMoved hr S B M
  eps_nonneg : 0 ≤ ε
  eps_le : ε ≤ 1 / (4 * l.length)
  length_pos : 0 < l.length
  cover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i
  differentiable : Differentiable ℝ ψ
  height : ∀ x, (ψ x).2.2 = x.2.2
  slot_differentiable : ∀ x, Differentiable ℝ (slot x)
  slot_eq : ∀ x, ∀ z ∈ Icc (0 : ℝ) 1, slot x z = stagePath hr ε ψ 0 (Sum.inr x) z

variable {hr : Schedule W T l} {δ : Fin l.length → ℝ}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-! ### The support -/

section Support

variable {ε : ℝ} {a : Fin l.length × Fin 4} {s : ℝ}

/-- A face along a triangle has its middle. -/
theorem IsFaceOf.centroid_eq (hr : Schedule W T l) {k : ℕ} (hk : k ≤ l.length) {i : Fin N}
    (h : IsFaceOf l k i a)
    (c : Fin n → ℂ) :
    centroid c (after T (l.take k) i) = centroid c (l[a.1.1].vertex ∘ a.2.succAbove, true) := by
  simp only [centroid, (h.after_eq hr hk).1]
  rfl

variable (hr) (hε : 0 ≤ ε) (hs : s ∈ laneTimes l ε a)

include hr hε hs

/-- The strand of a face is at times of the turn. -/
theorem laneTimes_mem_Icc : s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨m, j⟩ := a
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  have hm : (m.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast m.isLt
  have hm0 : (0 : ℝ) ≤ m.1 := Nat.cast_nonneg _
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨h₀, h₁, -⟩ := lowerLane_facts hr hε hs
    exact ⟨nonneg_of_mul_nonneg_right h₀ hF, le_of_mul_le_mul_left (by linarith) hF⟩
  · obtain ⟨h₁, h₀, -⟩ := upperLane_facts hr hε hs
    exact ⟨nonneg_of_mul_nonneg_right (by linarith) hF, le_of_mul_le_mul_left (by linarith) hF⟩

/-- A lower strand is before the middle of its window and an upper one after it. -/
theorem laneTimes_side :
    (sense l[a.1.1] a.2 = 1 → (l.length : ℝ) * s < a.1.1 + 1 / 2) ∧
      (sense l[a.1.1] a.2 = -1 → (a.1.1 : ℝ) + 1 / 2 < l.length * s) := by
  obtain ⟨m, j⟩ := a
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨fun _ => (lowerLane_facts hr hε hs).2.1, fun h => by norm_num [sense_lowerFace] at h⟩
  · exact ⟨fun h => by norm_num [sense_upperFace] at h, fun _ => (upperLane_facts hr hε hs).2.1⟩

/-- The strand of a face beyond its spider is in the support. -/
theorem lane_mem_straightSupport :
    toSpace (centroid ((centres W ∘ hr.time) s) (l[a.1.1].vertex ∘ a.2.succAbove, true)) s ∈
      straightSupport hr S := by
  obtain ⟨k, hk, hkdef, -, b, -, hside⟩ := exists_table hr hε hs
  have h01 := laneTimes_mem_Icc hr hε hs
  have hpos : 0 ≤ (l.length : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) h01.1
  have h₀ := Nat.floor_le (show 0 ≤ (l.length : ℝ) * s + 1 / 2 by linarith)
  have h₁ := Nat.lt_floor_add_one ((l.length : ℝ) * s + 1 / 2)
  rw [← hkdef] at h₀ h₁
  obtain ⟨i, hi⟩ := exists_isFaceOf_of_mem hr hε hs (k := k) (by linarith) (by linarith)
    (fun h => by
      rcases hside with ⟨hle, -⟩ | ⟨-, e⟩
      · exact hle
      · rw [e, sense_upperFace] at h
        norm_num at h)
    (fun h => by
      rcases hside with ⟨-, e⟩ | ⟨hlt, -⟩
      · rw [e, sense_lowerFace] at h
        norm_num at h
      · exact hlt)
  refine Or.inr (mem_iUnion.2 ⟨⟨k, Nat.lt_succ_of_le hk⟩, mem_iUnion.2 ⟨i, s,
    hi.mem_laneSpan hr hε hs h01 (by linarith) (by linarith), ?_⟩⟩)
  show toSpace (centroid _ (after T (l.take k) i)) s = _
  rw [hi.centroid_eq hr hk]

/-- **A face at a time near a window of another flip** is along a triangle that this flip leaves
alone. -/
theorem exists_spectator_of_mem {k : Fin l.length}
    (hks : |(l.length : ℝ) * s - (k.1 + 1 / 2)| ≤ 1 / 10) (hne : a.1 ≠ k) :
    ∃ i, (∀ b, l[k.1].pair b ≠ i) ∧ IsFaceOf l k.1 i a := by
  obtain ⟨g₀, g₁⟩ := abs_le.1 hks
  obtain ⟨hlow, hupp⟩ := laneTimes_side hr hε hs
  obtain ⟨i, hi⟩ := exists_isFaceOf_of_mem hr hε hs (k := k.1) (by linarith) (by linarith)
    (fun h => Nat.lt_succ_iff.1 (Nat.cast_lt.1
      (show (k.1 : ℝ) < (a.1.1 + 1 : ℕ) by push_cast; linarith [hlow h])))
    (fun h => lt_of_le_of_ne (Nat.lt_succ_iff.1 (Nat.cast_lt.1
      (show (a.1.1 : ℝ) < (k.1 + 1 : ℕ) by push_cast; linarith [hupp h]))) (Fin.val_ne_of_ne hne))
  exact ⟨i, hi.pair_ne hr hε hs (by linarith) (Fin.val_ne_of_ne hne) k.isLt, hi⟩

end Support

/-- The legs continued to their levels are in the support. -/
theorem legCurve_mem_straightSupport {ε : ℝ}
    (hS : ∀ m, IsStraightening (slope (hr.ratios m)) (δ m) (S m)) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / (4 * l.length)) (a : Fin l.length × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    legCurve (centres W ∘ hr.time) l S δ ε a t ∈ straightSupport hr S := by
  rcases legCurve_cases hr hS hε' a ht with ⟨t', ht', e, -⟩ | ⟨-, s, hs, -, e⟩
  · exact Or.inl (mem_iUnion.2
      ⟨a.1, _, Or.inr (mem_iUnion.2 ⟨a.2, t', Ico_subset_Icc_self ht', rfl⟩), e.symm⟩)
  · exact e ▸ lane_mem_straightSupport hr hε hs

/-- A place moves continuously. -/
theorem continuous_stagePlace (hr : Schedule W T l) (k : ℕ) (x : Fin N ⊕ Fin n) :
    Continuous fun s => toSpace (stagePlace hr k x s) s := by
  have hc : Continuous fun s => stagePlace hr k x s := by
    rcases x with i | x
    · exact (continuous_finsetSum _ fun m _ =>
        (contDiff_position (contDiff_centres_time hr) _).continuous).const_smul (1 / 3 : ℝ)
    · exact (contDiff_pi.1 (contDiff_centres_time hr) x).continuous
  exact (Complex.continuous_re.comp hc).prodMk
    ((Complex.continuous_im.comp hc).prodMk continuous_id)

/-- The time depends continuously on the height. -/
theorem continuous_screenTime (ε : ℝ) : Continuous fun z => screenTime ε (axisPoint z) :=
  continuous_const.sub (continuous_const.mul continuous_id)

/-- The point of a triangle of a table at a time is on the curve of a face, where nothing is
moved. -/
def IsClear (hr : Schedule W T l) (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ε : ℝ) (k : ℕ) (i : Fin N)
    (s : ℝ) : Prop :=
  (∃ a, IsFaceOf l k i a ∧ s ∈ laneTimes l ε a) ∧
    M =ᶠ[𝓝 (toSpace (stagePlace hr k (Sum.inl i) s) s)] id

namespace IsShownBook

variable {B : Fin l.length → Coordinates.SpiderMove} {M ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ε : ℝ}
  {slot : Fin n → ℝ → ℝ × ℝ × ℝ} (h : IsShownBook hr δ S B M ψ ε slot)

include h

theorem one_sub_pos : 0 < 1 - 2 * ε := by
  have hF : (1 : ℝ) ≤ l.length := by exact_mod_cast h.length_pos
  have := h.eps_le.trans
    (show 1 / (4 * (l.length : ℝ)) ≤ 1 / 4 by gcongr; linarith)
  linarith

theorem screenTime_shown (p : ℝ × ℝ × ℝ) : screenTime ε (ψ (screen n ε p)) = p.2.2 := by
  rw [← Coordinates.screenTime_screen n h.one_sub_pos.ne' p]
  simp only [screenTime, h.height]

/-- The time of a height. -/
theorem screenTime_mem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    screenTime ε (axisPoint z) ∈ Icc ε (1 - ε) := by
  have := h.one_sub_pos
  simp only [screenTime, axisPoint]
  constructor <;> nlinarith [hz.1, hz.2]

/-- A path is parametrised by its height. -/
theorem stagePath_height (k : ℕ) (x : Fin N ⊕ Fin n) (z : ℝ) :
    (stagePath hr ε ψ k x z).2.2 = z := by
  have := h.one_sub_pos
  rw [stagePath, h.height]
  show (1 - ε - screenTime ε (axisPoint z)) / (1 - 2 * ε) = z
  simp only [screenTime, axisPoint]
  rw [div_eq_iff this.ne']
  ring

theorem continuous_stagePath (k : ℕ) (x : Fin N ⊕ Fin n) :
    Continuous (stagePath hr ε ψ k x) :=
  h.differentiable.continuous.comp ((Coordinates.contDiff_screen n ε).continuous.comp
    ((continuous_stagePlace hr k x).comp (continuous_screenTime ε)))

/-- **A point of the support stays or is in a window, and stays there.** -/
theorem rest_or_window {p : ℝ × ℝ × ℝ} (hp : p ∈ straightSupport hr S) :
    M =ᶠ[𝓝 p] id ∨ ∃ j, p ∈ windowPart hr S j ∧
      |(l.length : ℝ) * p.2.2 - (j.1 + 1 / 2)| < 1 / 20 ∧
      |(l.length : ℝ) * (M p).2.2 - (j.1 + 1 / 2)| < 1 / 20 := by
  by_cases hk : ∃ k, p ∈ windowPart hr S k
  swap
  · exact Or.inl (h.moved.eventually_rest p hp (not_exists.1 hk))
  obtain ⟨k, hk⟩ := hk
  have e := h.moved.eventually_move k p hk
  by_cases hstill : p ∈ (B k).still
  · refine Or.inl (e.trans ?_)
    filter_upwards [(B k).isOpen_still.mem_nhds hstill] with x hx
    exact Coordinates.SpiderMove.apply_of_still (h.isFit k) hx 1
  · have h₀ := (h.maps k 0 ⟨le_rfl, zero_le_one⟩ p hk).resolve_right hstill
    have h₁ := (h.maps k 1 ⟨zero_le_one, le_rfl⟩ p hk).resolve_right hstill
    rw [(B k).apply_zero] at h₀
    rw [← e.self_of_nhds] at h₁
    exact Or.inr ⟨k, hk, h₀.2, h₁.2⟩

/-! ### Clear points -/

/-- In a wider stretch a triangle has a face at it. -/
theorem exists_face_of_stretch {k : ℕ} {s : ℝ} (hs : s ∈ Icc ε (1 - ε))
    (hks : |(l.length : ℝ) * s - k| ≤ 12 / 25) (i : Fin N) :
    ∃ a, IsFaceOf l k i a ∧ s ∈ laneTimes l ε a := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hks
  refine exists_isFaceOf hr h.cover hs (fun p _ _ hp _ => ?_) (fun p _ _ hp _ => ?_)
  · have : (p : ℝ) + 1 ≤ k := by exact_mod_cast hp
    norm_num [MoveBall.rate]
    linarith
  · have : (k : ℝ) ≤ p := Nat.cast_le.2 hp
    norm_num [MoveBall.rate]
    linarith

/-- **In a stretch all is clear.** -/
theorem isClear_of_stretch {k : ℕ} (hk : k ≤ l.length) {s : ℝ} (hs : s ∈ Icc ε (1 - ε))
    (hks : |(l.length : ℝ) * s - k| ≤ 9 / 20) (i : Fin N) : IsClear hr M ε k i s := by
  obtain ⟨a, ha, hsa⟩ := h.exists_face_of_stretch hs (hks.trans (by norm_num)) i
  refine ⟨⟨a, ha, hsa⟩, ?_⟩
  rw [show stagePlace hr k (Sum.inl i) s = _ from ha.centroid_eq hr hk _]
  refine (h.rest_or_window (lane_mem_straightSupport hr h.eps_nonneg hsa)).resolve_right ?_
  rintro ⟨j, -, hj, -⟩
  exact not_stretch_and_window hks hj

/-- **In a window the triangles that the flip leaves alone are clear.** -/
theorem isClear_of_window (k : Fin l.length) {i : Fin N} (hi : ∀ b, l[k.1].pair b ≠ i) {s : ℝ}
    (hks : |(l.length : ℝ) * s - (k.1 + 1 / 2)| ≤ 1 / 10) : IsClear hr M ε k.1 i s := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hks
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have hk1 : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  have hεF : ε * (4 * l.length) ≤ 1 := (le_div_iff₀ (by positivity)).1 h.eps_le
  have hs : s ∈ Icc ε (1 - ε) :=
    ⟨le_of_mul_le_mul_left (by linarith) hF, le_of_mul_le_mul_left (by linarith) hF⟩
  obtain ⟨a, ha, hsa⟩ := exists_isFaceOf hr h.cover hs (k := k.1) (i := i)
    (fun p _ _ hp _ => by
      have : (p : ℝ) + 1 ≤ k.1 := by exact_mod_cast hp
      norm_num [MoveBall.rate]
      linarith)
    (fun p _ b hp e => by
      have hne : k.1 ≠ p := fun hkp => by
        subst hkp
        exact hi b e
      have : (k.1 : ℝ) + 1 ≤ p := by exact_mod_cast lt_of_le_of_ne hp hne
      norm_num [MoveBall.rate]
      linarith)
  refine ⟨⟨a, ha, hsa⟩, (h.rest_or_window ?_).resolve_right ?_⟩
  · rw [show stagePlace hr k.1 (Sum.inl i) s = _ from ha.centroid_eq hr k.isLt.le _]
    exact lane_mem_straightSupport hr h.eps_nonneg hsa
  rintro ⟨j, hj, hj', -⟩
  obtain rfl : j = k := Fin.ext (window_unique (by norm_num) hks hj'.le)
  have hin : centroid ((centres W ∘ hr.time) s) (after T (l.take j.1) i) ∈
      place (quadCorner hr j) '' solid := hj.2.1
  rw [centres_time_of_window hr j hks] at hin
  exact centroid_notMem_place hr j hi hin

/-! ### The pieces at clear points -/

theorem contDiff_legCurve (a : Fin l.length × Fin 4) :
    ContDiff ℝ ∞ (legCurve (centres W ∘ hr.time) l S δ ε a) :=
  (contDiff_branch (e := 0) (contDiff_centres_time hr) (h.straightening a.1) a.1.pos
    (by rw [spiderCorner_eq]; exact isCut_quadCorner hr a.1)
    (fun u hu => by rw [centres_time_of_window hr a.1 hu, centres_time_middle hr a.1])).1

theorem eventually_legCurve_lane (a : Fin l.length × Fin 4) {u : ℝ}
    (hu : legCut (δ a.1) ≤ u) :
    legCurve (centres W ∘ hr.time) l S δ ε a =ᶠ[𝓝 u] fun x =>
      laneMap (centres W ∘ hr.time) (faceCorners l[a.1.1] a.2)
        (axisPoint (branchTime l[a.1.1] (S a.1) l.length a.1.1 a.2 (δ a.1)
          (faceLevel l ε a) x)) :=
  (branch_eventually_lane (e := 0) (contDiff_centres_time hr) (h.straightening a.1) a.1.pos
    (by rw [spiderCorner_eq]; exact isCut_quadCorner hr a.1)
    (fun v hv => by rw [centres_time_of_window hr a.1 hv, centres_time_middle hr a.1]) hu).1

/-- The curves on the screen are differentiable. -/
theorem differentiable_shownCurve (p : (Fin l.length × Fin 4) ⊕ Fin n) :
    Differentiable ℝ
      (shownCurve (centres W ∘ hr.time) l S δ ε (ψ ∘ screen n ε ∘ M) slot p) := by
  rcases p with a | x
  · exact h.differentiable.comp (((Coordinates.contDiff_screen n ε).differentiable (by simp)).comp
      ((h.moved.contDiff.differentiable (by simp)).comp
        ((h.contDiff_legCurve a).differentiable (by simp))))
  · exact h.slot_differentiable x

/-- The height of a slot. -/
theorem deriv_slot (x : Fin n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (deriv (slot x) z).2.2 = 1 := by
  have hd : HasDerivAt (fun y => (slot x y).2.2) (deriv (slot x) z).2.2 z :=
    (hasFDerivAt_snd.comp_hasDerivAt z
      (hasFDerivAt_snd.comp_hasDerivAt z (h.slot_differentiable x z).hasDerivAt) :)
  refine (uniqueDiffOn_Icc zero_lt_one z hz).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivWithinAt_id z _).congr (fun y hy => ?_) ?_)
  · rw [h.slot_eq x y hy, h.stagePath_height]
    rfl
  · rw [h.slot_eq x z hz, h.stagePath_height]
    rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A A' : Boundary C} {D : Diagram A A'}
  (Q : D.ShowsPieces (shownCurve (centres W ∘ hr.time) l S δ ε (ψ ∘ screen n ε ∘ M) slot))

include Q

/-- **The leg at a clear point**, its height running against the time. -/
theorem exists_leg_of_isClear {k : ℕ} (hk : k ≤ l.length) {i : Fin N} {z : ℝ}
    (hz : IsClear hr M ε k i (screenTime ε (axisPoint z))) :
    ∃ (a : Fin l.length × Fin 4) (u : ℝ), IsFaceOf l k i a ∧ u ∈ Icc (0 : ℝ) 1 ∧
      D.strand (Q.ribbon (Sum.inl a)) (Q.time (Sum.inl a) u) =
        stagePath hr ε ψ k (Sum.inl i) z ∧
      0 < sense l[a.1.1] a.2 * (Q.rate (Sum.inl a) *
        (deriv (D.strand (Q.ribbon (Sum.inl a))) (Q.time (Sum.inl a) u)).2.2) := by
  obtain ⟨⟨a, ha, hsa⟩, hM⟩ := hz
  set s := screenTime ε (axisPoint z) with hsdef
  have hgap := faceLevel_gap (valid_flip hr) h.eps_le a
  set θ := branchTime l[a.1.1] (S a.1) l.length a.1.1 a.2 (δ a.1) (faceLevel l ε a) with hθdef
  obtain ⟨u, hu, hθ⟩ : s ∈ θ '' Icc (legCut (δ a.1)) 1 := by
    rw [hθdef, image_branchTime (h.straightening a.1) a.1.pos hgap]
    exact Or.inl (laneTimes_eq_faceSpan ε a ▸ hsa)
  have hu' : u ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (by linarith [(legCut_mem (h.straightening a.1).pos).1]) hu.1, hu.2⟩
  have hev := h.eventually_legCurve_lane a hu.1
  have hP : legCurve (centres W ∘ hr.time) l S δ ε a u =
      toSpace (stagePlace hr k (Sum.inl i) s) s := by
    rw [hev.self_of_nhds]
    dsimp only
    rw [← hθdef, hθ, laneMap_faceCorners_axis _ _ _ true]
    exact congrArg (toSpace · s) (ha.centroid_eq hr hk _).symm
  rw [← hP] at hM
  set γ := shownCurve (centres W ∘ hr.time) l S δ ε (ψ ∘ screen n ε ∘ M) slot (Sum.inl a)
  have hheight : (fun x => (γ x).2.2) =ᶠ[𝓝 u] fun x => (1 - ε - θ x) / (1 - 2 * ε) := by
    have hMe := hM.comp_tendsto ((h.contDiff_legCurve a).continuous.tendsto u)
    filter_upwards [hMe, hev] with x hx hx'
    show (ψ (screen n ε (M (legCurve (centres W ∘ hr.time) l S δ ε a x)))).2.2 = _
    rw [show M (legCurve (centres W ∘ hr.time) l S δ ε a x) = _ from hx, Function.comp_apply,
      id_eq, hx', h.height]
    rfl
  have hγ : Differentiable ℝ γ := h.differentiable_shownCurve (Sum.inl a)
  refine ⟨a, u, ha, hu', ?_, ?_⟩
  · rw [Q.strand_time _ hu']
    show ψ (screen n ε (M (legCurve (centres W ∘ hr.time) l S δ ε a u))) = _
    rw [hM.self_of_nhds, id_eq, hP]
    rfl
  · have hθd : HasDerivAt θ (deriv θ u) u :=
      ((contDiff_branchTime (h.straightening a.1).contDiff).differentiable (by simp) u).hasDerivAt
    have h₁ : HasDerivAt (fun x => (γ x).2.2) (deriv γ u).2.2 u :=
      (hasFDerivAt_snd.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u (hγ u).hasDerivAt) :)
    have h₂ : HasDerivAt (fun x => (γ x).2.2) (-deriv θ u / (1 - 2 * ε)) u :=
      ((hθd.const_sub (1 - ε)).div_const _).congr_of_eventuallyEq hheight
    have h₃ := h₁.unique h₂
    rw [Q.deriv_eq hγ hu', Prod.smul_snd, Prod.smul_snd, smul_eq_mul] at h₃
    rw [h₃, mul_div_assoc', mul_neg]
    exact div_pos (neg_pos.2 (deriv_branchTime_neg (h.straightening a.1) a.1.pos hgap hu))
      h.one_sub_pos

/-- **The piece along a slot.** -/
theorem exists_slot_point (k : ℕ) (x : Fin n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    D.strand (Q.ribbon (Sum.inr x)) (Q.time (Sum.inr x) z) = stagePath hr ε ψ k (Sum.inr x) z ∧
      0 < Q.rate (Sum.inr x) *
        (deriv (D.strand (Q.ribbon (Sum.inr x))) (Q.time (Sum.inr x) z)).2.2 := by
  refine ⟨(Q.strand_time _ hz).trans (h.slot_eq x z hz), ?_⟩
  have e : (deriv (slot x) z).2.2 = _ := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2)
    (Q.deriv_eq (p := Sum.inr x) (h.slot_differentiable x) hz)
  rw [h.deriv_slot x hz, Prod.smul_snd, Prod.smul_snd, smul_eq_mul] at e
  rw [← e]
  exact one_pos

/-- A clear path is in the ribbons where they are not horizontal. -/
theorem exists_crossing {k : ℕ} (hk : k ≤ l.length) {x : Fin N ⊕ Fin n} {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1)
    (hclear : ∀ i, x = Sum.inl i → IsClear hr M ε k i (screenTime ε (axisPoint z))) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      D.strand r s = stagePath hr ε ψ k x z ∧ (deriv (D.strand r) s).2.2 ≠ 0 := by
  rcases x with i | x
  · obtain ⟨a, u, -, hu, e, hpos⟩ := h.exists_leg_of_isClear Q hk (hclear i rfl)
    exact ⟨_, _, Q.time_mem _ u hu, e,
      right_ne_zero_of_mul (right_ne_zero_of_mul hpos.ne')⟩
  · obtain ⟨e, hpos⟩ := h.exists_slot_point Q k x hz
    exact ⟨_, _, Q.time_mem _ z hz, e, right_ne_zero_of_mul hpos.ne'⟩

/-- **The branch along a clear path.** -/
theorem exists_stageBranch (hann : ∀ r, D.graph.annular r = false) {k : ℕ} (hk : k ≤ l.length)
    (x : Fin N ⊕ Fin n) {a b : ℝ} (hab : a < b) (h01 : Icc a b ⊆ Icc (0 : ℝ) 1)
    (hclear : ∀ i, x = Sum.inl i → ∀ z ∈ Icc a b,
      IsClear hr M ε k i (screenTime ε (axisPoint z))) :
    ∃ β : D.Branch, β.Follows (stagePath hr ε ψ k x) a b :=
  exists_branch_of_path hann hab (h.continuous_stagePath k x).continuousOn
    (fun z _ => h.stagePath_height k x z) fun z hz =>
      h.exists_crossing Q hk (h01 hz) fun i hi => hclear i hi z hz

/-! ### What is at a time -/

/-- **In a stretch all is on the paths of its table.** -/
theorem exists_path_of_stretch {k : ℕ} {r : Fin D.graph.ribbons} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hk : k ≤ l.length)
    (hks : |(l.length : ℝ) * screenTime ε (D.strand r t) - k| ≤ 9 / 20) :
    ∃ x, D.strand r t = stagePath hr ε ψ k x (D.strand r t).2.2 := by
  obtain ⟨p, u, hu, rfl, rfl⟩ := Q.covered r t ht
  rw [show Q.first p + Q.rate p * u = Q.time p u from rfl, Q.strand_time p hu] at hks ⊢
  rcases p with a | x
  swap
  · refine ⟨Sum.inr x, ?_⟩
    show slot x u = stagePath hr ε ψ k (Sum.inr x) (slot x u).2.2
    rw [h.slot_eq x u hu, h.stagePath_height]
    rfl
  set q := legCurve (centres W ∘ hr.time) l S δ ε a u
  change |(l.length : ℝ) * screenTime ε (ψ (screen n ε (M q))) - k| ≤ 9 / 20 at hks
  rw [h.screenTime_shown] at hks
  have hrest := ((h.rest_or_window (legCurve_mem_straightSupport h.straightening h.eps_nonneg
    h.eps_le a hu)).resolve_right
      fun ⟨_, _, _, hj⟩ => not_stretch_and_window hks hj).self_of_nhds
  rw [id_eq] at hrest
  change M q = q at hrest
  rw [hrest] at hks
  show ∃ x, ψ (screen n ε (M q)) = stagePath hr ε ψ k x (ψ (screen n ε (M q))).2.2
  rw [hrest]
  rcases legCurve_cases hr h.straightening h.eps_le a hu with
    ⟨t', ht', e, -⟩ | ⟨-, s, hs, -, e⟩
  · obtain ⟨-, hw⟩ := spider_mem_window hr h.straightening a.1
      (MoveBall.leg_mem_solid a.2 (Ico_subset_Icc_self ht'))
    rw [← e] at hw
    exact (not_stretch_and_window hks (hw.trans_lt (by norm_num))).elim
  have hqs : q.2.2 = s := by rw [show q = _ from e]; rfl
  rw [hqs] at hks
  obtain ⟨h₀, h₁⟩ := abs_le.1 hks
  obtain ⟨hlow, hupp⟩ := laneTimes_side hr h.eps_nonneg hs
  obtain ⟨i, hi⟩ := exists_isFaceOf_of_mem hr h.eps_nonneg hs (k := k) (by linarith)
    (by linarith)
    (fun hσ => Nat.lt_succ_iff.1 (Nat.cast_lt.1
      (show (k : ℝ) < (a.1.1 + 1 : ℕ) by push_cast; linarith [hlow hσ])))
    (fun hσ => Nat.cast_lt.1 (show (a.1.1 : ℝ) < k by linarith [hupp hσ]))
  refine ⟨Sum.inl i, ?_⟩
  rw [h.height, show screen n ε q = screen n ε (toSpace _ s) from congrArg _ e]
  have hT : screenTime ε (axisPoint (screen n ε (toSpace (centroid ((centres W ∘ hr.time) s)
      (l[a.1.1].vertex ∘ a.2.succAbove, true)) s)).2.2) = s :=
    Coordinates.screenTime_screen n h.one_sub_pos.ne' _
  rw [stagePath, hT]
  show _ = ψ (screen n ε (toSpace (centroid _ (after T (l.take k) i)) s))
  rw [hi.centroid_eq hr hk]

/-- **In a window all is on the paths beside it or on the legs of its flip.** -/
theorem exists_path_or_leg (k : Fin l.length) {r : Fin D.graph.ribbons} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hks : |(l.length : ℝ) * screenTime ε (D.strand r t) - (k.1 + 1 / 2)| ≤ 1 / 10) :
    (∃ x : {i // ∀ b, l[k.1].pair b ≠ i} ⊕ Fin n,
        D.strand r t = stagePath hr ε ψ k.1 (Sum.map Subtype.val id x) (D.strand r t).2.2) ∨
      ∃ j, ∃ u ∈ Icc (0 : ℝ) 1,
        Q.ribbon (Sum.inl (k, j)) = r ∧ Q.time (Sum.inl (k, j)) u = t := by
  obtain ⟨p, u, hu, rfl, rfl⟩ := Q.covered r t ht
  rw [show Q.first p + Q.rate p * u = Q.time p u from rfl, Q.strand_time p hu] at hks ⊢
  rcases p with ⟨m, j⟩ | x
  swap
  · refine Or.inl ⟨Sum.inr x, ?_⟩
    show slot x u = stagePath hr ε ψ k.1 (Sum.inr x) (slot x u).2.2
    rw [h.slot_eq x u hu, h.stagePath_height]
    rfl
  by_cases hm : m = k
  · exact Or.inr ⟨j, u, hu, by rw [hm], by rw [hm]⟩
  left
  set q := legCurve (centres W ∘ hr.time) l S δ ε (m, j) u
  change |(l.length : ℝ) * screenTime ε (ψ (screen n ε (M q))) - (k.1 + 1 / 2)| ≤ 1 / 10 at hks
  rw [h.screenTime_shown] at hks
  rcases legCurve_cases hr h.straightening h.eps_le (m, j) hu with
    ⟨t', ht', e, -⟩ | ⟨-, s, hs, -, e⟩
  · obtain ⟨-, hw⟩ := spider_mem_window hr h.straightening m
      (MoveBall.leg_mem_solid j (Ico_subset_Icc_self ht'))
    rw [← e] at hw
    refine absurd (Fin.ext ?_) hm
    rcases h.rest_or_window (legCurve_mem_straightSupport h.straightening h.eps_nonneg
      h.eps_le (m, j) hu) with hr' | ⟨i, -, hi, hi'⟩
    · rw [show M q = q from hr'.self_of_nhds] at hks
      exact window_unique (by norm_num) hks hw
    · exact (window_unique (by norm_num) hi.le hw).trans
        (window_unique (by norm_num) hks hi'.le)
  have hqs : q.2.2 = s := by rw [show q = _ from e]; rfl
  have hrest : M q = q := by
    rcases h.rest_or_window (legCurve_mem_straightSupport h.straightening h.eps_nonneg
      h.eps_le (m, j) hu) with hr' | ⟨i, hin, hi, hi'⟩
    · exact hr'.self_of_nhds
    exfalso
    obtain rfl : i = k := Fin.ext (window_unique (by norm_num) hks hi'.le)
    change |(l.length : ℝ) * q.2.2 - _| < _ at hi
    rw [hqs] at hi
    have hi10 := hi.le.trans (show (1 : ℝ) / 20 ≤ 1 / 10 by norm_num)
    obtain ⟨i', hne, hface⟩ := exists_spectator_of_mem hr h.eps_nonneg hs hi10 hm
    have hpl : centroid ((centres W ∘ hr.time) s) (l[m.1].vertex ∘ j.succAbove, true) ∈
        place (quadCorner hr i) '' solid := by
      have := hin.2.1
      rwa [show legCurve (centres W ∘ hr.time) l S δ ε (m, j) u = _ from e] at this
    rw [← hface.centroid_eq hr i.isLt.le, centres_time_of_window hr i hi10] at hpl
    exact centroid_notMem_place hr i hne hpl
  rw [hrest, hqs] at hks
  obtain ⟨i, hne, hface⟩ := exists_spectator_of_mem hr h.eps_nonneg hs hks hm
  refine ⟨Sum.inl ⟨i, hne⟩, ?_⟩
  show ψ (screen n ε (M q)) = stagePath hr ε ψ k.1 (Sum.inl i) (ψ (screen n ε (M q))).2.2
  rw [hrest, h.height, show screen n ε q = screen n ε (toSpace _ s) from congrArg _ e]
  have hT : screenTime ε (axisPoint (screen n ε (toSpace (centroid ((centres W ∘ hr.time) s)
      (l[m.1].vertex ∘ j.succAbove, true)) s)).2.2) = s :=
    Coordinates.screenTime_screen n h.one_sub_pos.ne' _
  rw [stagePath, hT]
  show _ = ψ (screen n ε (toSpace (centroid _ (after T (l.take k.1) i)) s))
  rw [hface.centroid_eq hr k.isLt.le]

/-- **Nothing is horizontal in a stretch.** -/
theorem deriv_height_ne_zero (hann : ∀ r, D.graph.annular r = false) {k : ℕ}
    (hk : k ≤ l.length) {r : Fin D.graph.ribbons} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hks : |(l.length : ℝ) * screenTime ε (D.strand r t) - k| ≤ 9 / 20) :
    (deriv (D.strand r) t).2.2 ≠ 0 := by
  obtain ⟨x, hx⟩ := h.exists_path_of_stretch Q ht hk hks
  have hz := D.strand_height_mem r ht
  have hT : screenTime ε (axisPoint (D.strand r t).2.2) = screenTime ε (D.strand r t) := rfl
  obtain ⟨r', s, hs, e, hne⟩ := h.exists_crossing Q hk hz (x := x) fun i _ =>
    h.isClear_of_stretch hk (h.screenTime_mem hz) (hT ▸ hks) i
  obtain ⟨rfl, rfl | ⟨ha, -⟩⟩ := D.strand_injective r r' t s ht hs (hx.trans e.symm)
  · exact hne
  · rw [hann] at ha
    exact absurd ha Bool.false_ne_true

/-- **The branches of a stretch**: one along each triangle of the table and each slot, reaching
beyond it and covering it. -/
theorem exists_stageBranches (hann : ∀ r, D.graph.annular r = false) {k : ℕ}
    (hk : k ≤ l.length) {lo hi : ℝ} (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 1)
    (hband : ∀ z ∈ Icc lo hi, |(l.length : ℝ) * screenTime ε (axisPoint z) - k| ≤ 9 / 20) :
    ∃ (β : Fin N ⊕ Fin n → D.Branch) (a b : ℝ), a ≤ lo ∧ hi ≤ b ∧ (0 < lo → a < lo) ∧
      (hi < 1 → hi < b) ∧ (∀ x, (β x).Follows (stagePath hr ε ψ k x) a b) ∧
      D.IsCoveredBy lo hi β := by
  set V : Set ℝ := {z | |(l.length : ℝ) * screenTime ε (axisPoint z) - k| < 12 / 25} ∩
    ⋂ i, (fun z => toSpace (stagePlace hr k (Sum.inl i) (screenTime ε (axisPoint z)))
      (screenTime ε (axisPoint z))) ⁻¹' {p | M =ᶠ[𝓝 p] id} with hV
  have hopen : IsOpen V :=
    (isOpen_lt ((continuous_const.mul (continuous_screenTime ε)).sub continuous_const).abs
      continuous_const).inter (isOpen_iInter_of_finite fun i =>
        isOpen_setOfPred_eventually_nhds.preimage
          ((continuous_stagePlace hr k (Sum.inl i)).comp (continuous_screenTime ε)))
  have hin : ∀ z ∈ Icc lo hi, z ∈ V := fun z hz =>
    ⟨(hband z hz).trans_lt (by norm_num), mem_iInter.2 fun i => (h.isClear_of_stretch hk
      (h.screenTime_mem ⟨hlo.trans hz.1, hz.2.trans hhi⟩) (hband z hz) i).2⟩
  obtain ⟨η₀, hη₀, hball₀⟩ := Metric.isOpen_iff.1 hopen lo (hin lo (left_mem_Icc.2 hle))
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.isOpen_iff.1 hopen hi (hin hi (right_mem_Icc.2 hle))
  set a := max 0 (lo - η₀ / 2)
  set b := min 1 (hi + η₁ / 2)
  have hab₀ : a ≤ lo := max_le hlo (by linarith)
  have hab₁ : hi ≤ b := le_min hhi (by linarith)
  have hstrict₀ : 0 < lo → a < lo := fun h0 => max_lt h0 (by linarith)
  have hstrict₁ : hi < 1 → hi < b := fun h1 => lt_min h1 (by linarith)
  have hab : a < b := by
    rcases hlo.lt_or_eq with h0 | h0
    · exact (hstrict₀ h0).trans_le (hle.trans hab₁)
    rcases hle.lt_or_eq with h1 | h1
    · exact hab₀.trans_lt (h1.trans_le hab₁)
    · exact (hab₀.trans hle).trans_lt (hstrict₁ (by rw [← h1, ← h0]; exact one_pos))
  have h01 : Icc a b ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub : ∀ z ∈ Icc a b, z ∈ V := fun z hz => by
    by_cases h₀ : z < lo
    · refine hball₀ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, le_max_right (0 : ℝ) (lo - η₀ / 2)]
    by_cases h₁ : hi < z
    · refine hball₁ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.2, min_le_right (1 : ℝ) (hi + η₁ / 2)]
    · exact hin z ⟨not_lt.1 h₀, not_lt.1 h₁⟩
  choose β hβ using fun x => h.exists_stageBranch Q hann hk x hab h01 fun i _ z hz =>
    ⟨h.exists_face_of_stretch (h.screenTime_mem (h01 hz)) (hsub z hz).1.le i,
      mem_iInter.1 (hsub z hz).2 i⟩
  refine ⟨β, a, b, hab₀, hab₁, hstrict₀, hstrict₁, hβ, fun r t ht hz => ?_⟩
  obtain ⟨x, hx⟩ := h.exists_path_of_stretch Q ht hk (hband _ hz)
  obtain ⟨e, hm⟩ := (hβ x).unique r t ht _ ⟨hab₀.trans hz.1, hz.2.trans hab₁⟩ hx
  exact ⟨x, e.symm, hm⟩

/-- **The branches beside a window**, and all further points are on the legs of its flip. -/
theorem exists_windowBranches (hann : ∀ r, D.graph.annular r = false) (k : Fin l.length) :
    ∃ (β : {i // ∀ b, l[k.1].pair b ≠ i} ⊕ Fin n → D.Branch) (a b : ℝ),
      (∀ z, |(l.length : ℝ) * screenTime ε (axisPoint z) - (k.1 + 1 / 2)| < 1 / 10 →
        z ∈ Ioo a b) ∧
      (∀ x, (β x).Follows (stagePath hr ε ψ k.1 (Sum.map Subtype.val id x)) a b) ∧
      ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
        |(l.length : ℝ) * screenTime ε (D.strand r t) - (k.1 + 1 / 2)| ≤ 1 / 10 →
          (∃ x, (β x).ribbon = r ∧ t ∈ Icc (β x).start (β x).stop) ∨
            ∃ j, ∃ u ∈ Icc (0 : ℝ) 1,
              Q.ribbon (Sum.inl (k, j)) = r ∧ Q.time (Sum.inl (k, j)) u = t := by
  have hε := h.one_sub_pos
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have hk1 : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  have hεF : ε * (4 * l.length) ≤ 1 := (le_div_iff₀ (by positivity)).1 h.eps_le
  set c := (l.length : ℝ) * (1 - 2 * ε) with hc
  have hcpos : 0 < c := mul_pos hF hε
  set a := ((l.length : ℝ) * (1 - ε) - (k.1 + 3 / 5)) / c
  set b := ((l.length : ℝ) * (1 - ε) - (k.1 + 2 / 5)) / c
  have hT : ∀ z, (l.length : ℝ) * screenTime ε (axisPoint z) =
      (l.length : ℝ) * (1 - ε) - c * z := fun z => by
    simp only [screenTime, axisPoint, hc]
    ring
  have hiff : ∀ z, |(l.length : ℝ) * screenTime ε (axisPoint z) - (k.1 + 1 / 2)| ≤ 1 / 10 ↔
      z ∈ Icc a b := fun z => by
    rw [hT, abs_le, mem_Icc, div_le_iff₀ hcpos, le_div_iff₀ hcpos]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hcpos
  have h01 : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc
    (div_nonneg (by linarith) hcpos.le) ((div_le_one hcpos).2 (by rw [hc]; linarith))
  choose β hβ using fun x : {i // ∀ b, l[k.1].pair b ≠ i} ⊕ Fin n =>
    h.exists_stageBranch Q hann k.isLt.le (Sum.map Subtype.val id x) hab h01 fun i hi z hz => by
      rcases x with ⟨i', hi'⟩ | x
      · obtain rfl : i' = i := Sum.inl.inj hi
        exact h.isClear_of_window k hi' ((hiff z).2 hz)
      · exact absurd hi Sum.inr_ne_inl
  refine ⟨β, a, b, fun z hz => ?_, hβ, fun r t ht hz => ?_⟩
  · rw [hT, abs_lt] at hz
    rw [mem_Ioo, div_lt_iff₀ hcpos, lt_div_iff₀ hcpos]
    constructor <;> linarith [hz.1, hz.2]
  · rcases h.exists_path_or_leg Q k ht hz with ⟨x, hx⟩ | hleg
    · obtain ⟨e, hm⟩ := (hβ x).unique r t ht _ ((hiff _).1 hz) hx
      exact Or.inl ⟨x, e.symm, hm⟩
    · exact Or.inr hleg

/-- **The colour and direction of a branch of a table**: those of its triangle or slot. -/
theorem label_of_follows {k : ℕ} (hk : k ≤ l.length) (col : ℕ → Fin N → C)
    (obj : Fin l.length → Fin 4 → C)
    (hloCol : ∀ (k : ℕ) (m : Fin l.length) b, k ≤ m.1 →
      (∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (lowerFace l[m.1].order b) = col k (l[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin l.length) b, m.1 < k → k ≤ l.length →
      (∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (upperFace l[m.1].order b) = col k (l[m.1].pair b))
    (slotCol : Fin n → C) (up : Fin n → Bool)
    (hlabel : ∀ p, D.graph.dir (Q.ribbon p) =
        (Sum.elim (fun a => leaves l[a.1.1] a.2) up p == Q.forward p) ∧
      D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p)
    {x : Fin N ⊕ Fin n} {β : D.Branch} {a b z : ℝ}
    (hβ : β.Follows (stagePath hr ε ψ k x) a b) (hz : z ∈ Icc a b) (h01 : z ∈ Icc (0 : ℝ) 1)
    (hclear : ∀ i, x = Sum.inl i → IsClear hr M ε k i (screenTime ε (axisPoint z))) :
    (D.colouring.ribbon β.ribbon, β.sign) =
      Sum.elim (fun i => (col k i, !(after T (l.take k) i).2))
        (fun y => (slotCol y, up y)) x := by
  have key : ∀ (p : (Fin l.length × Fin 4) ⊕ Fin n) (u : ℝ) (σ : Bool), u ∈ Icc (0 : ℝ) 1 →
      D.strand (Q.ribbon p) (Q.time p u) = stagePath hr ε ψ k x z →
      0 < RibbonGraphB.outward σ *
        (Q.rate p * (deriv (D.strand (Q.ribbon p)) (Q.time p u)).2.2) →
      (D.colouring.ribbon β.ribbon, β.sign) =
        (Sum.elim (fun a => obj a.1 a.2) slotCol p,
          σ == Sum.elim (fun a => leaves l[a.1.1] a.2) up p) := by
    intro p u σ hu e hσ
    obtain ⟨hrib, hm⟩ := hβ.unique _ _ (Q.time_mem p u hu) z hz e
    have hheight : β.height (Q.time p u) = z := by
      show (D.strand β.ribbon (Q.time p u)).2.2 = z
      rw [← hrib, e, h.stagePath_height]
    have hup := (hβ.crosses z hz).2 _ hm hheight
    have hrate := Q.rate_pos p
    rw [← hrib] at hup
    obtain ⟨hd, hc⟩ := hlabel p
    rw [← hrib, hc, Branch.sign, ← hrib, hd]
    refine Prod.ext rfl ?_
    exact sign_eq hup hrate hσ
  rcases x with i | y
  · obtain ⟨c, u, hc, hu, e, hpos⟩ := h.exists_leg_of_isClear Q hk (hclear i rfl)
    have hσ : RibbonGraphB.outward (decide (sense l[c.1.1] c.2 = 1)) = sense l[c.1.1] c.2 := by
      rcases sense_eq_or l[c.1.1] c.2 with hs | hs <;> norm_num [hs, RibbonGraphB.outward]
    rw [key (Sum.inl c) u (decide (sense l[c.1.1] c.2 = 1)) hu e (by rwa [hσ])]
    exact Prod.ext (hc.obj_eq hk col obj hloCol hhiCol) (hc.after_eq hr hk).2
  · obtain ⟨e, hpos⟩ := h.exists_slot_point Q k y h01
    rw [key (Sum.inr y) z true h01 e (by rwa [RibbonGraphB.outward, if_pos rfl, one_mul])]
    simp

end IsShownBook

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
