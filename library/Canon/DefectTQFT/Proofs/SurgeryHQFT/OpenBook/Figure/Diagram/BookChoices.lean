/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.AwayLegs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.ColumnData
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpiderFraming
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedEventually

/-!
# The moves of the windows of a book

In every window four shears take the frame through the rows of the table.  Then one ratio serves
all windows; after it the corners of the bends, the ranges, the straightenings, the columns and
last the factor of the squeeze are small, in this order, and the moves meet the conditions of the
windows, the framings, the stages and the columns at once.

## Main definitions

* `Cell.BookShears`: the shears of all windows with their rows.
* `Cell.BookChoices`: the parameters of the moves with their conditions.
* `Cell.BookChoices.move`: the moves.

## Main results

* `Cell.nonempty_bookChoices`: the parameters exist when a large ratio serves the staged legs.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff Topology
open RibbonGraphB.ScreenShear (state kept moved stage IsStagedRatio)
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary leg)
open MoveBall (solid baryRate)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- An open book has flips. -/
theorem bookFlips_pos (w : List (Fin (n - 1) × Bool)) : 0 < (bookFlips w).length := by
  rw [bookFlips, List.length_append]
  refine Nat.add_pos_left (List.length_pos_iff.2 ?_) _
  rcases n with _ | _ | n <;> simp [Stages.staticFlips, Stages.staticWalks]

/-- **The shears of all windows of a book**: each takes its frame through the rows of a flip of the
table with the rules of the framings. -/
structure BookShears (w : List (Fin (n - 1) × Bool)) where
  /-- The flip of the table. -/
  index : Fin (bookFlips w).length → Fin 9
  /-- Whether it is run backwards. -/
  back : Fin (bookFlips w).length → Bool
  /-- The forms of the shears. -/
  forms : Fin (bookFlips w).length → ℕ → ℝ × ℝ
  /-- The factors of the rows. -/
  rowFactor : Fin (bookFlips w).length → ℕ → ℝ
  tabled : ∀ k, IsTabled (bookSchedule w) k (index k) (back k)
  rules : ∀ k j, HasFramingRules (windowDepthForm (bookSchedule w) k)
    (windowAcrossForm (bookSchedule w) k) (index k) (back k) j
  front : ∀ k j, ¬IsAwayLeg w (k, j) → HasFrontStart (windowDepthForm (bookSchedule w) k)
    (windowAcrossForm (bookSchedule w) k) (index k) (back k) j
  rowFactor_pos : ∀ k, ∀ t ≤ 4, 0 < rowFactor k t
  rows : ∀ k v, ∀ t < 4,
    kept t (state (forms k)
        (windowFrame (bookSchedule w) k (slot (bookFlips w)[k.1].order v)) t) =
      rowFactor k t * dot3 (realRow (index k) (back k) t) v ∧
    moved t (state (forms k)
        (windowFrame (bookSchedule w) k (slot (bookFlips w)[k.1].order v)) (t + 1)) =
      rowFactor k (t + 1) * dot3 (realRow (index k) (back k) (t + 1)) v ∧
    moved (t + 1) (state (forms k)
        (windowFrame (bookSchedule w) k (slot (bookFlips w)[k.1].order v)) (t + 1)) =
      rowFactor k t * dot3 (realRow (index k) (back k) t) v

namespace BookShears

variable (s : BookShears w)

/-- The lines of the legs of a window in its frame, by the pieces. -/
abbrev line (_s : BookShears w) (k : Fin (bookFlips w).length) (j : Fin 4) : ℝ × ℝ × ℝ :=
  windowFrame (bookSchedule w) k (slot (bookFlips w)[k.1].order (leg j 1))

/-- The lines leave the middle in depth. -/
theorem line_fst_ne (k : Fin (bookFlips w).length) (j : Fin 4) : (s.line k j).1 ≠ 0 := by
  rw [line, windowFrame_slot]
  refine fun h => (s.tabled k).depth_ne j ?_
  simp only [ScreenShear.read, MoveBall.leg_one_eq, dot3, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_neg, Prod.snd_neg, smul_eq_mul] at h ⊢
  linarith

/-- The lines are across at the turns. -/
theorem state_across_ne (k : Fin (bookFlips w).length) (j : Fin 4) {i : ℕ} (hi : i < 4)
    (hodd : i % 2 = 1) : (state (s.forms k) (s.line k j) i).2.1 ≠ 0 := by
  have h := (s.rows k (leg j 1) i hi).1
  rw [dot3_realRow_leg] at h
  have e : kept i (state (s.forms k) (s.line k j) i) = (state (s.forms k) (s.line k j) i).2.1 := by
    simp [ScreenShear.kept, hodd]
  rw [← e, line, h]
  exact mul_ne_zero (s.rowFactor_pos k i hi.le).ne' (div_ne_zero
    (Int.cast_ne_zero.2 (planValue_ne_zero _ _ ⟨i, by omega⟩ j)) (by norm_num))

/-- The last two rows. -/
theorem state_four (k : Fin (bookFlips w).length) (v : ℝ × ℝ × ℝ) :
    (state (s.forms k) (windowFrame (bookSchedule w) k (slot (bookFlips w)[k.1].order v)) 4).2 =
      (s.rowFactor k 3 * (v.1 + v.2.1),
        s.rowFactor k 4 * (outward (bookFlips w)[k.1].positive * v.2.2)) :=
  state_four_of_gains (s.tabled k) (s.rows k) v

/-- The slopes of the column of a window. -/
abbrev slopes (k : Fin (bookFlips w).length) : ℝ × ℝ :=
  columnSlope (bookSchedule w) k (s.rowFactor k 3, s.rowFactor k 4)

end BookShears

/-- **The parameters of the moves of a book with their conditions**: the corners of the bends and
the reach of the stages are below the given slack. -/
structure BookChoices (s : BookShears w) (slack : ℝ) where
  /-- The ratio of the ranges. -/
  ratio : ℝ
  /-- The largest range. -/
  range : ℝ
  /-- The width of the corners of the bends. -/
  corner : ℝ
  /-- How near the identity the straightenings are. -/
  tol : ℝ
  /-- The factor of the squeeze. -/
  factor : ℝ
  /-- The width of the columns. -/
  width : ℝ
  /-- The stretch of time of the columns. -/
  duration : ℝ
  /-- The size of the squeezed middles. -/
  inner : ℝ
  /-- The straightenings. -/
  straighten : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Their depths. -/
  depth : Fin (bookFlips w).length → ℝ
  /-- The first place of the windows of the turns of a leg. -/
  low : Fin (bookFlips w).length → Fin 4 → ℝ
  /-- Their last place. -/
  high : Fin (bookFlips w).length → Fin 4 → ℝ
  /-- The linear start of the legs. -/
  small : Fin (bookFlips w).length → ℝ
  /-- The edge of the stages in ranges. -/
  edge : Fin (bookFlips w).length → ℝ
  one_lt_ratio : 1 < ratio
  range_pos : 0 < range
  corner_pos : 0 < corner
  corner_le : corner ≤ 1 / 6
  corner_le_slack : corner ≤ slack
  tol_le_slack : tol ≤ slack
  tol_pos : 0 < tol
  tol_le : tol ≤ 1 / 500
  factor_mem : factor ∈ Ioc (0 : ℝ) 1
  width_pos : 0 < width
  duration_pos : 0 < duration
  duration_le : duration ≤ 1 / (40 * (bookFlips w).length)
  inner_pos : 0 < inner
  straightening : ∀ k,
    IsStraightening (slope ((bookSchedule w).ratios k)) (depth k) (straighten k)
  near : ∀ k, ∀ x ∈ solid, ‖straighten k x - x‖ ≤ tol
  fixed : ∀ k x, (∀ i, tol ≤ bary x i) → straighten k x = x
  height_deriv_ne : ∀ k j, ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (fun x => (straighten k (leg j x)).2.2) t ≠ 0
  collar : ∀ k j, ∀ σ ∈ Icc (4 / 5 : ℝ) 1, ∃ a ∈ Icc (-tol) 1,
    (∀ v, baryRate j v = 0 → fderiv ℝ (straighten k) (σ • leg j 1) v = v) ∧
    fderiv ℝ (straighten k) (σ • leg j 1) (leg j 1) = (1 - a) • leg j 1 -
      (a * MoveBall.rise (slope ((bookSchedule w).ratios k)) j) •
        ((slope ((bookSchedule w).ratios k)).1, (slope ((bookSchedule w).ratios k)).2, (1 : ℝ))
  room : ∀ k, windowPart (bookSchedule w) straighten k ⊆ windowRoom (bookSchedule w) k (1 / 10)
  maps : ∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ windowPart (bookSchedule w) straighten k,
    let B := windowMove (bookSchedule w) k (bookWeight w k) (s.forms k) ratio range factor corner
    B.apply r p ∈ windowRoom (bookSchedule w) k (1 / 20) ∨ p ∈ B.still
  /-- Next to their faces the legs are beyond all shears. -/
  far : ∀ k (j : Fin 4) v, ‖v - leg ((bookFlips w)[k.1].order.symm j) 1‖ ≤ 3 * tol →
    2 * range < |(windowFrame (bookSchedule w) k v).1|
  staged : ∀ k, ∃ turnTime, IsStagedRatio (s.forms k) ratio range (s.line k) 1 (low k) (high k)
    (small k) (edge k) turnTime
  low_pos : ∀ k j, 0 < low k j
  /-- Beyond the edge no shear reaches the legs. -/
  edge_ge : ∀ k j, 2 * |(s.line k j).2.2| / |(s.line k j).1| + 8 ≤ edge k
  start_le : ∀ k, factor * (3 / 4) ≤ small k * (stage (s.forms k) ratio range 3).width / ratio
  isInner : ∀ k, IsInner
    (windowMove (bookSchedule w) k (bookWeight w k) (s.forms k) ratio range factor corner) inner
  inner_le : ∀ k, inner ≤ (stage (s.forms k) ratio range 3).width / ratio
  inner_lt : ∀ k j, ∀ i < 4, i % 2 = 1 →
    inner < low k j * (stage (s.forms k) ratio range i).width *
      |(state (s.forms k) (s.line k j) i).2.1|
  flat : ∀ k, (2 * edge k + 8) * range < corner * (MoveBall.rate / (12 * (bookFlips w).length))
  /-- The legs make the turns of the table and those with the rules of a front start stay in
  front. -/
  turn : ∀ k, ∀ ε < 1 / 2, ∀ j,
    let B := windowMove (bookSchedule w) k (bookWeight w k) (s.forms k) ratio range factor corner
    IsTurn (windowTurn (bookSchedule w) k B (straighten k) ε j) (legCut (depth k)) ∧
      (HasFrontStart (windowDepthForm (bookSchedule w) k) (windowAcrossForm (bookSchedule w) k)
          (s.index k) (s.back k) j →
        IsInFront (windowLeg (bookSchedule w) k B (straighten k) ε j)
          (windowFraming (bookSchedule w) k B (straighten k) ε j))
  /-- The legs stay in the reach of the slack across until their heights leave the stages. -/
  reach_lt : ∀ k, inner + (2 * edge k * range / (MoveBall.rate / (12 * (bookFlips w).length)) *
    ∑ j, |(s.line k j).2.1| + 8 * range) < slack
  le_corner : inner ≤ corner * (MoveBall.rate / (12 * (bookFlips w).length))
  le_width : Coordinates.straightScale n * inner ≤ width
  le_duration : inner ≤ duration
  column_le : ∀ k,
    |(columnPoint n (windowMove (bookSchedule w) k (bookWeight w k) (s.forms k) ratio range factor
        corner)).im| + 2 * width * |(s.slopes k).1| + 2 * duration * |(s.slopes k).2| ≤ 1 / 4

namespace BookChoices

variable {s : BookShears w} {slack : ℝ} (C : BookChoices s slack)

/-- **The moves of the book.** -/
def move (k : Fin (bookFlips w).length) : Coordinates.SpiderMove :=
  windowMove (bookSchedule w) k (bookWeight w k) (s.forms k) C.ratio C.range C.factor C.corner

theorem isWindowMove (k : Fin (bookFlips w).length) :
    IsWindowMove (bookSchedule w) k (bookWeight w k) (C.move k) :=
  isWindowMove_windowMove _ k _ _ C.one_lt_ratio.le C.range_pos C.factor_mem C.corner_pos
    C.corner_le

/-- **The moves have the columns of the book**, whatever the seam. -/
theorem isColumned {ε' : ℝ} (hε₀ : 0 < ε') (hε : ε' ≤ 1 / (8 * (bookFlips w).length)) :
    IsColumned (bookSchedule w) (fun k => bookWeight w k) C.straighten C.move
      (fun k => (s.rowFactor k 3, s.rowFactor k 4)) ε' C.width C.duration C.inner where
  fixed k x hx := C.fixed k x fun i => le_trans (by linarith [C.tol_le]) (hx i)
  move := C.isWindowMove
  ν_pos k := ⟨s.rowFactor_pos k 3 (by norm_num), s.rowFactor_pos k 4 le_rfl⟩
  rows k v := s.state_four k v
  inner := C.isInner
  le_corner _ := C.le_corner
  le_width := C.le_width
  le_time := C.le_duration
  width_pos := C.width_pos
  time_pos := C.duration_pos
  time_le := C.duration_le
  seam_pos := hε₀
  seam_le := hε

end BookChoices

/-- **The parameters exist**, given that every large ratio serves the staged legs. -/
theorem nonempty_bookChoices (s : BookShears w) {slack : ℝ} (hslack : 0 < slack)
    (hratio : ∀ k, ∃ low high : Fin 4 → ℝ, ∃ small K : ℝ, (∀ j, 0 < low j) ∧ (∀ j, 0 < high j) ∧
      0 < small ∧ 0 < K ∧ ∀ margin : ℝ, 1 ≤ margin → ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
        ∃ turnTime, IsStagedRatio (s.forms k) P ξ (s.line k) margin low high small K turnTime) :
    Nonempty (BookChoices s slack) := by
  set hr := bookSchedule w
  set F := (bookFlips w).length
  have hF : (0 : ℝ) < F := Nat.cast_pos.2 (bookFlips_pos w)
  choose low high small K₀ hlow hhigh hsmall _ hev using hratio
  choose K hK₀ hKge using fun k => ((eventually_ge_atTop (K₀ k)).and (eventually_all.2 fun j =>
    eventually_ge_atTop (2 * |(s.line k j).2.2| / |(s.line k j).1| + 8))).exists
  choose η₀ hη₀ ξ₀ hξ₀ hturn using fun k => exists_turnBounds hr k (μ := bookWeight w k)
    (s.rowFactor_pos k) (s.rows k) (s.tabled k).height_eq (s.rules k)
  obtain ⟨ηw, hηw, εw, hεw, hbounds⟩ := exists_bookWindowBounds w
  -- the ratio and the corners
  obtain ⟨P, ⟨hP, hturnP⟩, hevP⟩ := (((eventually_gt_atTop (1 : ℝ)).and
    (eventually_all.2 hturn)).and (eventually_all.2 fun k => hev k 1 le_rfl)).exists
  set κ := min (min (εw / 2) slack) (1 / 6)
  have hκ : 0 < κ := lt_min (lt_min (half_pos hεw) hslack) (by norm_num)
  set H := MoveBall.rate / (12 * (F : ℝ))
  have hH : 0 < H := div_pos (by norm_num [MoveBall.rate]) (by positivity)
  have hline : ∀ k j, (windowFrame hr k (leg ((bookFlips w)[k.1].order.symm j) 1)).1 ≠ 0 :=
    fun k j => by simpa only [BookShears.line, slot_leg_one] using s.line_fst_ne k j
  -- the ranges
  have hξev : ∀ᶠ ξ : ℝ in 𝓝 0, ξ < εw ∧ ∀ k, ξ < ξ₀ k ∧ (2 * K k + 8) * ξ < κ * H ∧
      (2 * K k / H * ∑ j, |(s.line k j).2.1| + 8) * ξ < slack / 2 ∧
      ∀ j, 2 * ξ < |(windowFrame hr k (leg ((bookFlips w)[k.1].order.symm j) 1)).1| := by
    refine (gt_mem_nhds hεw).and (eventually_all.2 fun k => (gt_mem_nhds (hξ₀ k)).and
      ((continuousAt_id.const_mul _).eventually_lt continuousAt_const
        (by simpa using mul_pos hκ hH) |>.and (((continuousAt_id.const_mul _).eventually_lt
          continuousAt_const (by simpa using half_pos hslack)).and (eventually_all.2 fun j =>
          (continuousAt_id.const_mul _).eventually_lt continuousAt_const
            (by simpa using hline k j)))))
  obtain ⟨ξ, ⟨hξw, hξk⟩, (hξ : 0 < ξ)⟩ := ((hξev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  -- the straightenings
  have hηev : ∀ᶠ η : ℝ in 𝓝 0, η ≤ ηw ∧ η ≤ 1 / 500 ∧ η ≤ slack ∧ ∀ k, η < η₀ k ∧ ∀ j,
      2 * ξ + ‖(windowFrame hr k : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)‖ * (3 * η) <
        |(windowFrame hr k (leg ((bookFlips w)[k.1].order.symm j) 1)).1| := by
    refine (ge_mem_nhds hηw).and ((ge_mem_nhds (by norm_num)).and ((ge_mem_nhds hslack).and
      (eventually_all.2 fun k => (gt_mem_nhds (hη₀ k)).and (eventually_all.2 fun j =>
        (continuousAt_const.add (continuousAt_const.mul
          (continuousAt_id.const_mul 3))).eventually_lt
          continuousAt_const (by simpa using (hξk k).2.2.2 j)))))
  obtain ⟨η, ⟨hηw', hη500, hηs, hηk⟩, (hη : 0 < η)⟩ := ((hηev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  choose δ S hS hnear hfix hder hcol using fun k =>
    exists_isStraightening (abs_slope_lt (hr.ratios k)) hη
  obtain ⟨hroom, hmaps⟩ := forall_and.1 (hbounds S (fun k x hx => (hS k).bijOn.mapsTo hx)
    fun k x hx => (hnear k x hx).trans hηw')
  set B : ℝ → Fin F → Coordinates.SpiderMove := fun lam k =>
    windowMove hr k (bookWeight w k) (s.forms k) P ξ lam κ
  have hB : ∀ lam ∈ Ioc (0 : ℝ) 1, ∀ k, IsWindowMove hr k (bookWeight w k) (B lam k) :=
    fun lam hlam k => isWindowMove_windowMove _ k _ _ hP.le hξ hlam hκ (min_le_right _ _)
  have hκw : κ < εw :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hεw)
  -- the columns
  obtain ⟨ρ, hρ, v, hv, hvle, hsize⟩ := exists_columnSize (bookFlips_pos w) (fun k => s.slopes k)
    (qc := fun k => columnPoint n (B 1 k)) fun k => abs_columnPoint_im_lt
      (columnPoint_mem (hB 1 ⟨one_pos, le_rfl⟩ k)
        (fun k x hx => hfix k x fun i => le_trans (by linarith) (hx i))
        (hmaps k (B 1 k) (hB 1 ⟨one_pos, le_rfl⟩ k) hξw hκw 1 ⟨zero_le_one, le_rfl⟩))
  -- the squeezed middles and the factor
  have hP₀ : 0 < P := zero_lt_one.trans hP
  have hwidth : ∀ k i, 0 < (stage (s.forms k) P ξ i).width := fun k =>
    ScreenShear.width_pos hP₀ hξ
  have hbev : ∀ᶠ b : ℝ in 𝓝 0, b ≤ slack / 2 ∧ b ≤ κ * H ∧ Coordinates.straightScale n * b ≤ ρ ∧
      b ≤ v ∧
      ∀ k, b ≤ (stage (s.forms k) P ξ 3).width / P ∧ ∀ j, ∀ i : Fin 4, i.val % 2 = 1 →
        b < low k j * (stage (s.forms k) P ξ i).width *
          |(state (s.forms k) (s.line k j) i).2.1| := by
    refine (ge_mem_nhds (half_pos hslack)).and <| (ge_mem_nhds (mul_pos hκ hH)).and
      (((continuousAt_id.const_mul _).eventually
      (ge_mem_nhds (by simpa using hρ))).and ((ge_mem_nhds hv).and (eventually_all.2 fun k =>
        (ge_mem_nhds (div_pos (hwidth k 3) hP₀)).and (eventually_all.2 fun j =>
          eventually_all.2 fun i => ?_))))
    by_cases h : i.val % 2 = 1
    · exact (gt_mem_nhds (mul_pos (mul_pos (hlow k j) (hwidth k i))
        (abs_pos.2 (s.state_across_ne k j i.isLt h)))).mono fun _ hb _ => hb
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨b, ⟨hbs, hbκ, hbρ, hbv, hbk⟩, (hb : 0 < b)⟩ := ((hbev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨lam, hinner, hstart, hlam⟩ := (((eventually_all.2 fun k => nhdsWithin_le_nhds
      (eventually_isInner (B 1 k) hP₀ hξ hb) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ k, IsInner (B x k) b)).and
    ((eventually_all.2 fun k => nhdsWithin_le_nhds ((continuousAt_id.mul_const _).eventually
        (ge_mem_nhds (by simpa using div_pos (mul_pos (hsmall k) (hwidth k 3)) hP₀))) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ k, x * (3 / 4) ≤ small k * (stage (s.forms k) P ξ 3).width / P).and
      (Ioc_mem_nhdsGT zero_lt_one))).exists
  exact ⟨{
    ratio := P, range := ξ, corner := κ, tol := η, factor := lam, width := ρ, duration := v,
    inner := b, straighten := S, depth := δ, low := low, high := high, small := small, edge := K
    one_lt_ratio := hP
    range_pos := hξ
    corner_pos := hκ
    corner_le := min_le_right _ _
    corner_le_slack := (min_le_left _ _).trans (min_le_right _ _)
    tol_le_slack := hηs
    tol_pos := hη
    tol_le := hη500
    factor_mem := hlam
    width_pos := hρ
    duration_pos := hv
    duration_le := hvle
    inner_pos := hb
    straightening := hS
    near := hnear
    fixed := hfix
    height_deriv_ne := hder
    collar := hcol
    room := hroom
    maps := fun k => hmaps k (B lam k) (hB lam hlam k) hξw hκw
    far := fun k j x hx => by
      set L := (windowFrame hr k : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
      set p := leg ((bookFlips w)[k.1].order.symm j) 1
      have h₁ : |(L x).1 - (L p).1| ≤ ‖L‖ * (3 * η) := by
        have h := (norm_fst_le (L x - L p)).trans ((map_sub L x p ▸ L.le_opNorm (x - p)).trans
          (mul_le_mul_of_nonneg_left hx (norm_nonneg L)))
        simpa [Real.norm_eq_abs] using h
      have h₂ := (hηk k).2 j
      have h₃ := abs_sub_abs_le_abs_sub (L p).1 (L x).1
      rw [abs_sub_comm] at h₁
      show 2 * ξ < |(L x).1|
      linarith [show |(L p).1| = |(windowFrame hr k p).1| from rfl]
    staged := fun k => (hevP k ξ hξ).imp fun _ h => h.mono_edge hξ.le (hK₀ k)
    edge_ge := hKge
    low_pos := hlow
    start_le := hstart
    isInner := hinner
    inner_le := fun k => (hbk k).1
    inner_lt := fun k j i hi h => (hbk k).2 j ⟨i, hi⟩ h
    flat := fun k => (hξk k).2.1
    turn := fun k => hturnP k (B lam k) (hB lam hlam k) rfl rfl (hξk k).1 b (hinner k) (S k) (δ k)
      η (hS k) hη (hηk k).1 (hnear k) (hfix k) (hcol k)
    reach_lt := fun k => by
      have e : 2 * K k * ξ / H * ∑ j, |(s.line k j).2.1| + 8 * ξ =
          (2 * K k / H * ∑ j, |(s.line k j).2.1| + 8) * ξ := by ring
      show b + (2 * K k * ξ / H * ∑ j, |(s.line k j).2.1| + 8 * ξ) < slack
      linarith [(hξk k).2.2.1]
    le_corner := hbκ
    le_width := hbρ
    le_duration := hbv
    column_le := hsize }⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
