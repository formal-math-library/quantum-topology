/-
The windows of the picture of a sheet that is cut, in its column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldPlaces
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PullDomain
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.WindowBranches
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyColumns
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.RibbonGraph.Pushdown.PlanarMap

/-!
# The windows of a sheet that is cut, in the column

The pull with a valley draws the two windows upright in the plane of the centres.  So each part
of their loops between two rectangles, and each exit, is the curve of a ribbon of the column of
two fields at the levels of the clocks, and each rectangle is an upright rectangle.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.IsWindowTrack`: the first coordinates along the ribbons.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_windowTrack`: the ribbons of the windows under the pull.
* `DefectTQFT.FRS.Horseshoe.windowBox_isSameCoupon`: the rectangles.
* `DefectTQFT.FRS.Horseshoe.windowPlace_mem_pullDomain`: the windows are where the pull is given.
* `DefectTQFT.FRS.Horseshoe.fderiv_valleyPull_windowFraming`: their framings are pulled to depth.
-/

open CategoryTheory MonoidalCategory Set Filter Real RibbonGraphB
open DefectTQFT.FRS.FieldsColumn (height clock)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

namespace Horseshoe

open Net (Plane)
open CapPiece (branchPoint branchHeights branchReach)

/-- The insides of the rectangles on the loop of a cap. -/
def capInside : Set Plane :=
  (⋃ i : {i : Fin 4 // i ≠ 0}, apexInside i.1) ∪ ⋃ f, fieldInside f

/-- The first coordinates in the windows along their ribbons. -/
structure IsWindowTrack (X : CapRibbon → ℝ → ℝ) : Prop where
  smooth : ∀ r, ContDiff ℝ ∞ (X r)
  bounds : ∀ r s, X r s ∈ Ioo (-3 : ℝ) 3
  exit : ∀ s, X .exit s = 0
  left : ∀ s ∈ Icc (0 : ℝ) 1, X .pairLeft s < 0 ∧ X .out s < 0 ∧ X .fanLeft s < 0
  right : ∀ s ∈ Icc (0 : ℝ) 1, 0 < X .fanRight s ∧ 0 < X .pairRight s
  out_fan : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    height (b, .out) s = height (b, .fanLeft) t → X .out s < X .fanLeft t
  fan_pair : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    height (b, .fanRight) t = height (b, .pairRight) s → X .fanRight t < X .pairRight s
  out_box : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, height (b, .out) s ∈ Icc (19 / 4 : ℝ) (21 / 4) →
    X .out s < -(29 / 50)
  pair_box : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, height (b, .pairRight) s ∈ Icc (19 / 4 : ℝ) (21 / 4) →
    29 / 50 < X .pairRight s
  bottom : X .pairLeft 0 ∈ Ioo (-1 : ℝ) 0 ∧ X .pairRight 0 ∈ Ioo (0 : ℝ) 1
  field : X .pairLeft 1 ∈ Ioo (-2 : ℝ) (-1) ∧ X .out 0 ∈ Ioo (-(5 / 2) : ℝ) (-(1 / 2))
  fan : X .fanLeft 0 ∈ Ioo (-(29 / 50) : ℝ) 0 ∧ X .fanRight 0 ∈ Ioo (0 : ℝ) (29 / 50)
  leftEdge : X .out 1 ∈ Ioo (-√3 - 3 / 20) (-√3 + 3 / 20) ∧
    X .fanLeft 1 ∈ Ioo (-√3 - 3 / 20) (-√3 + 3 / 20) ∧ X .out 1 < X .fanLeft 1
  rightEdge : X .fanRight 1 ∈ Ioo (√3 - 3 / 20) (√3 + 3 / 20) ∧
    X .pairRight 1 ∈ Ioo (√3 - 3 / 20) (√3 + 3 / 20) ∧ X .fanRight 1 < X .pairRight 1

/-! ### The loop outside the rectangles -/

/-- The branch of a ribbon of a window: right or left, above or below the highest points. -/
private def branchOf : CapRibbon → Bool × Bool
  | .fanLeft => (false, true)
  | .fanRight => (true, true)
  | .pairRight => (true, false)
  | _ => (false, false)

/-- The heights in a window between which a ribbon runs. -/
private def windowEnds : CapRibbon → ℝ × ℝ
  | .pairLeft => (773 / 625, 3)
  | .pairRight => (773 / 625, edgeBottom)
  | .out => (4, edgeBottom)
  | _ => (5 + 48 / 625, edgeBottom)

/-- The ribbons on the loop. -/
private def loopRibbons : Finset CapRibbon :=
  {.pairLeft, .pairRight, .out, .fanLeft, .fanRight}

private theorem windowEnds_mem {r : CapRibbon} (hr : r ∈ loopRibbons) {y : ℝ}
    (hy : y ∈ Icc (windowEnds r).1 (windowEnds r).2) :
    y ∈ branchHeights (branchOf r).2 ∧ y ∈ Icc (1 : ℝ) (137 / 25) := by
  obtain ⟨h1, h2⟩ := hy
  simp only [loopRibbons, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    simp only [windowEnds, edgeBottom] at h1 h2 <;>
    simp only [branchOf, branchHeights, Bool.false_eq_true, if_false, if_true, mem_Ioo, mem_Icc] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

private theorem mem_affineSquare_Ioo (o0 o1 : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {z : Plane} :
    z ∈ affineSquare !₂[o0, o1] !₂[w, 0] !₂[0, h] '' Ioo 0 1 ×ˢ Ioo 0 1 ↔
      z 0 ∈ Ioo o0 (o0 + w) ∧ z 1 ∈ Ioo o1 (o1 + h) := by
  have e : ∀ q : ℝ × ℝ, affineSquare !₂[o0, o1] !₂[w, 0] !₂[0, h] q =
      !₂[o0 + w * q.1, o1 + h * q.2] := fun q => by
    ext i
    fin_cases i <;> simp [affineSquare, mul_comm]
  constructor
  · rintro ⟨q, ⟨⟨q1, q2⟩, q3, q4⟩, rfl⟩
    rw [e]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨⟨z1, z2⟩, z3, z4⟩
    refine ⟨((z 0 - o0) / w, (z 1 - o1) / h), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact div_pos (by linarith) hw
    · exact (div_lt_one hw).2 (by linarith)
    · exact div_pos (by linarith) hh
    · exact (div_lt_one hh).2 (by linarith)
    · rw [e]
      ext i
      fin_cases i <;> simp [mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hh.ne']

private theorem mem_capInside_iff (z : Plane) : z ∈ capInside ↔
    (z 0 ∈ Ioo (-1 : ℝ) 1 ∧ z 1 ∈ Ioo (1 / 2 : ℝ) (773 / 625)) ∨
    (z 0 ∈ Ioo (-(5 / 2) : ℝ) (-(1 / 2)) ∧ z 1 ∈ Ioo (3 : ℝ) 4) ∨
    (z 0 ∈ Ioo (-(29 / 50) : ℝ) (29 / 50) ∧ z 1 ∈ Ioo (5 - 48 / 625 : ℝ) (5 + 48 / 625)) ∨
    ((z 0 ∈ Ioo (-√3 - 3 / 20) (-√3 + 3 / 20) ∨ z 0 ∈ Ioo (√3 - 3 / 20) (√3 + 3 / 20)) ∧
      z 1 ∈ Ioo (137 / 25 : ℝ) (138 / 25)) := by
  have hc : ∀ i : Fin 4, z ∈ apexInside i ↔
      z 0 ∈ Ioo (CapPiece.place i 0 - CapPiece.apexWidth i)
        (CapPiece.place i 0 + CapPiece.apexWidth i) ∧
      z 1 ∈ Ioo (CapPiece.place i 1 - CapPiece.apexHeight i)
        (CapPiece.place i 1 + CapPiece.apexHeight i) := by
    intro i
    have e : apexCorner i = !₂[CapPiece.place i 0 - CapPiece.apexWidth i,
        CapPiece.place i 1 - CapPiece.apexHeight i] := by
      ext j
      fin_cases j <;> simp [apexCorner]
    obtain ⟨hw, hh, -, -⟩ := CapPiece.apex_pos i
    rw [apexInside, apexBase, apexSide, e, mem_affineSquare_Ioo _ _ (by positivity) (by positivity)]
    rw [show CapPiece.place i 0 - CapPiece.apexWidth i + 2 * CapPiece.apexWidth i =
      CapPiece.place i 0 + CapPiece.apexWidth i by ring,
      show CapPiece.place i 1 - CapPiece.apexHeight i + 2 * CapPiece.apexHeight i =
      CapPiece.place i 1 + CapPiece.apexHeight i by ring]
  have hf : z ∈ fieldInside true ↔
      z 0 ∈ Ioo (-(5 / 2) : ℝ) (-(1 / 2)) ∧ z 1 ∈ Ioo (3 : ℝ) 4 := by
    simp only [fieldInside, CapPiece.fieldCorner, CapPiece.fieldBase, CapPiece.fieldSide, if_true]
    rw [mem_affineSquare_Ioo _ _ two_pos one_pos]
    norm_num
  have hp : z ∈ fieldInside false ↔
      z 0 ∈ Ioo (-1 : ℝ) 1 ∧ z 1 ∈ Ioo (1 / 2 : ℝ) (773 / 625) := by
    simp only [fieldInside, CapPiece.fieldCorner, CapPiece.fieldBase, CapPiece.fieldSide,
      Bool.false_eq_true, if_false]
    rw [mem_affineSquare_Ioo _ _ two_pos (by norm_num)]
    norm_num
  have e : z ∈ capInside ↔ (z ∈ apexInside 1 ∨ z ∈ apexInside 2 ∨ z ∈ apexInside 3) ∨
      (z ∈ fieldInside false ∨ z ∈ fieldInside true) := by
    simp only [capInside, mem_union, mem_iUnion]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      exacts [⟨⟨1, by decide⟩, h⟩, ⟨⟨2, by decide⟩, h⟩, ⟨⟨3, by decide⟩, h⟩]
    · rintro ⟨f, h⟩
      cases f
      exacts [Or.inl h, Or.inr h]
    · rintro (h | h)
      exacts [⟨false, h⟩, ⟨true, h⟩]
  have v : (CapPiece.place 1 0 = 0 ∧ CapPiece.place 1 1 = 5) ∧
      (CapPiece.place 2 0 = -√3 ∧ CapPiece.place 2 1 = 11 / 2) ∧
      CapPiece.place 3 0 = √3 ∧ CapPiece.place 3 1 = 11 / 2 :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  have w : (CapPiece.apexWidth 1 = 29 / 50 ∧ CapPiece.apexHeight 1 = 48 / 625) ∧
      (CapPiece.apexWidth 2 = 3 / 20 ∧ CapPiece.apexHeight 2 = 1 / 50) ∧
      CapPiece.apexWidth 3 = 3 / 20 ∧ CapPiece.apexHeight 3 = 1 / 50 :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  rw [e, hc, hc, hc, hf, hp, v.1.1, v.1.2, v.2.1.1, v.2.1.2, v.2.2.1, v.2.2.2, w.1.1, w.1.2,
    w.2.1.1, w.2.1.2, w.2.2.1, w.2.2.2, zero_sub, zero_add,
    show (11 / 2 - 1 / 50 : ℝ) = 137 / 25 by norm_num,
    show (11 / 2 + 1 / 50 : ℝ) = 138 / 25 by norm_num]
  rw [or_and_right, or_comm, or_assoc]

/-- The loop outside the rectangles is the five ribbons. -/
private theorem notMem_capInside_iff {right up : Bool} {y : ℝ} (hy : y ∈ branchHeights up) :
    branchPoint right up y ∉ capInside ↔
      ∃ r ∈ loopRibbons, branchOf r = (right, up) ∧ y ∈ Icc (windowEnds r).1 (windowEnds r).2 := by
  obtain ⟨b1, b2⟩ := CapPiece.branchHeights_subset up hy
  obtain ⟨d0, d1⟩ := CapPiece.branchReach_mem up hy
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := CapPiece.branchReach_spec (y := y)
  have h3l : (173 / 100 : ℝ) < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h3u : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [mem_capInside_iff, CapPiece.branchPoint_zero_apply, CapPiece.branchPoint_one_apply]
  constructor
  · intro h
    have hpair : y < 773 / 625 → up = false → False := fun hlt hu => h (Or.inl ⟨by
      subst hu
      have := k1 ⟨b1, hlt.le⟩
      cases right <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Ioo] <;>
        constructor <;> linarith, by constructor <;> linarith⟩)
    have hfan : y < 5 + 48 / 625 → up = true → False := fun hlt hu => h (Or.inr (Or.inr (Or.inl ⟨by
      subst hu
      have := k6 ⟨hy.1, hlt.le⟩
      cases right <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Ioo] <;>
        constructor <;> linarith, by
      subst hu
      obtain ⟨hy1, -⟩ := hy
      simp only [if_true] at hy1
      constructor <;> linarith⟩)))
    have hedge : 137 / 25 < y → False := fun hlt => h (Or.inr (Or.inr (Or.inr ⟨by
      obtain ⟨e1, e2⟩ := k4 ⟨hlt.le, b2⟩
      have e3 := k3 ⟨by linarith, b2⟩
      have e4 := k5 ⟨by linarith, b2⟩
      cases right <;> cases up <;>
        simp only [Bool.false_eq_true, if_false, if_true, mem_Ioo] <;>
        first | (left; constructor <;> linarith) | (right; constructor <;> linarith),
      hlt, by linarith⟩)))
    have hfield : 3 < y → y < 4 → right = false → up = false → False := fun h3 h4 hr hu =>
      h (Or.inr (Or.inl ⟨by
        subst hr hu
        obtain ⟨e1, e2⟩ := k2 ⟨h3.le, h4.le⟩
        simp only [Bool.false_eq_true, if_false, mem_Ioo]
        constructor <;> linarith, h3, h4⟩))
    have hle : y ≤ edgeBottom := not_lt.1 hedge
    cases up
    · have hge : 773 / 625 ≤ y := not_lt.1 fun hlt => hpair hlt rfl
      cases right
      · rcases le_or_gt y 3 with h3 | h3
        · exact ⟨.pairLeft, by decide, rfl, hge, h3⟩
        · exact ⟨.out, by decide, rfl, not_lt.1 fun h4 => hfield h3 h4 rfl rfl, hle⟩
      · exact ⟨.pairRight, by decide, rfl, hge, hle⟩
    · have hge : 5 + 48 / 625 ≤ y := not_lt.1 fun hlt => hfan hlt rfl
      cases right
      exacts [⟨.fanLeft, by decide, rfl, hge, hle⟩, ⟨.fanRight, by decide, rfl, hge, hle⟩]
  · rintro ⟨r, hr, hb, h1, h2⟩ h
    simp only [loopRibbons, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases h with ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨-, g1⟩
    all_goals
      obtain ⟨g2, g3⟩ := g1
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp only [branchOf, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
        simp only [windowEnds, edgeBottom] at h1 h2 <;>
        simp only [Bool.false_eq_true, if_false, if_true, mem_Ioo] at * <;>
        first
          | linarith
          | linarith [g0.1, g0.2]
          | (have := k3 ⟨by linarith, b2⟩; linarith [g0.1, g0.2])

variable {ε l s : ℝ}

/-! ### The pull in a window -/

/-- The windows, up to the top of the slab, are where the pull is given. -/
theorem windowPlace_mem_pullDomain (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (b : Bool) {z : Plane} (h0 : |z 0| ≤ 3)
    (h1 : l / 16 * z 1 ∈ Icc 0 (75 * ε)) :
    windowPlace b (l / 16) 0 z ∈ pullDomain ε := by
  have hπ := pi_gt_three
  set c := l / 16 with hc
  have hv : |c * z 0| ≤ 1 / 20 := by
    rw [abs_mul, abs_of_pos (show 0 < c by positivity)]
    nlinarith [abs_nonneg (z 0)]
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨d0, d1⟩ := cubeDepth_mem (c * z 1 / ε)
  obtain ⟨x, hxm, hchart⟩ : ∃ x : ℝ, (x - π / 2) ^ 2 ≤ (π / 2 + 1 / 20) ^ 2 ∧
      loopChart ε (ε * cubeDepth (c * z 1 / ε), x, c * z 1) = windowPlace b c 0 z := by
    cases b
    · refine ⟨π + c * z 0, by nlinarith, ?_⟩
      rw [loopChart_lowerPole hε hε1 (by rw [sub_self]; exact ⟨by linarith, by norm_num⟩)
        (by rw [add_sub_cancel_left]; linarith), sub_self, add_sub_cancel_left]
      simp [windowPlace, capAngle, side]
    · refine ⟨c * z 0, by nlinarith, ?_⟩
      rw [loopChart_upperPole hε hε1 (by rw [sub_self]; exact ⟨by linarith, by norm_num⟩)
        (by linarith), sub_self, sub_zero]
      simp [windowPlace, capAngle, side]
  obtain ⟨x1, x2⟩ := abs_le.1 (abs_le_of_sq_le_sq hxm (by positivity))
  refine ⟨?_, ?_⟩
  · rw [← hchart, loopUndo_loopChart]
    refine ⟨?_, ⟨by dsimp only; linarith, by dsimp only; linarith⟩, ?_⟩
    · dsimp only
      rw [abs_of_nonneg (mul_nonneg hε.le d0)]
      have : ε * cubeDepth (c * z 1 / ε) ≤ c * z 1 := by
        rw [abs_of_nonneg (div_nonneg a1 hε.le), le_div_iff₀ hε] at d1
        linarith
      linarith
    · dsimp only
      rw [abs_of_nonneg a1]
      linarith
  · have e : (polesUndo ε (spiralsUndo (tubeUndo (windowPlace b c 0 z)))).1 = 0 := by
      cases b
      · rw [show windowPlace false c 0 z = (0, c * z 1, c * z 0) by
          simp [windowPlace, capAngle, side],
          polesUndo_lowerPole hε hε1 ⟨by linarith, by norm_num⟩ (hv.trans (by norm_num))]
      · rw [show windowPlace true c 0 z = (π, -(c * z 1), c * z 0) by
          simp [windowPlace, capAngle, side],
          polesUndo_upperPole hε hε1 ⟨by linarith, by linarith⟩ (hv.trans (by norm_num)), sub_self]
    have e' : (spiralsUndo (tubeUndo (windowPlace b c 0 z))).1 = 0 := e
    rw [e']
    norm_num

/-- The pull of a window up to the height `6`, upright in the plane of the centres. -/
private theorem valleyPull_window (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (b : Bool) {z : Plane} (h0 : |z 0| ≤ 3) (h1 : z 1 ∈ Icc (0 : ℝ) 8) :
    valleyPull ε (windowPlace (!b) (l / 16) 0 z) =
      (1 / 2, windowSide (l / 16) b (z 0), windowLevel ε (l / 16) (z 1)) := by
  obtain ⟨a1, a2⟩ := h1
  rw [valleyPull_windowPlace_low hε hε1 (!b) ⟨by positivity, by nlinarith⟩ (by
      rw [abs_mul, abs_of_pos (show 0 < l / 16 by positivity)]
      nlinarith [abs_nonneg (z 0)])]
  cases b <;> norm_num [columnUndo_mk, windowLevel, windowSide, capAngle]

/-- The pull carries the framing of a window to the direction of depth. -/
theorem fderiv_valleyPull_windowFraming (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (b : Bool) {z : Plane} (h0 : |z 0| ≤ 3)
    (h1 : l / 16 * z 1 ∈ Icc 0 (75 * ε)) :
    fderiv ℝ (valleyPull ε) (windowPlace b (l / 16) 0 z) (windowFraming b) =
      (5 / 12, 0, 0) := by
  have hπ := pi_gt_three
  set c := l / 16 with hc
  set a := c * z 1
  set v := c * z 0
  set x := (if b then 0 else π) + v with hx
  have hv : |v| ≤ 1 / 20 := by
    rw [abs_mul, abs_of_pos (show 0 < c by positivity)]
    nlinarith [abs_nonneg (z 0)]
  obtain ⟨a1, a2⟩ := h1
  have hd := (valleyPull_spec hε hε1 (windowPlace_mem_pullDomain hε hε1 hl hlε b h0
    ⟨a1, a2.trans (by linarith)⟩)).1
  set φ : ℝ → ℝ := fun h => valleyWeight ε (h, x, a)
  have hφd : HasDerivAt φ (deriv φ 0) 0 :=
    (((contDiff_valleyWeight hε).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) 0).hasDerivAt
  have heven : ∀ᶠ h in 𝓝 (0 : ℝ), φ (-h) = φ h := by
    filter_upwards [Icc_mem_nhds (show -(ε / 16) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < ε / 16 by linarith)] with h hh
    obtain ⟨h1, h2⟩ := hh
    have hs : ∀ h, |h| ≤ 1 / 5 →
        valleyShift ε (sliceAngle (h, x, a)) = valleyShift ε h := fun h hh => by
      rw [hx, sliceAngle_near_pole b hh (hv.trans (by norm_num))]
      cases b
      · simp [capAngle, side]
      · simp [capAngle, side, valleyShift_pi_sub]
    have hh : |h| ≤ 1 / 5 := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [φ, valleyWeight, lowerWeight_div_of_ge hε (show -(ε / 16) ≤ -h by linarith),
      lowerWeight_div_of_ge hε h1, hs h hh, hs (-h) (by rwa [abs_neg]), valleyShift_neg]
    simp [shearCutoff]
  have hw0 : deriv φ 0 = 0 := by
    have h := (hφd.comp_of_eq (h₂ := φ) (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      neg_zero.symm).congr_of_eventuallyEq
      (heven.mono fun h e => e.symm)
    linarith [h.unique hφd]
  have hline : HasDerivAt (fun h => ((capAngle b - side b * h, -side b * a, v) : ℝ × ℝ × ℝ))
      (windowFraming b) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).const_mul (side b) |>.const_sub (capAngle b)).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)) |>.congr_deriv ?_
    simp [windowFraming]
  have hpt : (fun h => ((capAngle b - side b * h, -side b * a, v) : ℝ × ℝ × ℝ)) 0 =
      windowPlace b c 0 z := by
    simp [windowPlace, a, v]
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hpt.symm
  have h3 : HasDerivAt (fun h : ℝ => ((5 / 12 * h + 1 / 2, columnAcross x,
      columnLevel ε (a + φ h)) : ℝ × ℝ × ℝ)) (5 / 12, 0, 0) 0 := by
    refine HasDerivAt.prodMk (by simpa using
      ((hasDerivAt_id' (0 : ℝ)).const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ))
      ((hasDerivAt_const _ _).prodMk ?_)
    simpa [columnLevel, hw0] using ((hφd.const_add a).div_const (50 * ε)).add_const (1 / 2 : ℝ)
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show -(ε / 16) < (0 : ℝ) by linarith)
    (show (0 : ℝ) < 1 / 5 by norm_num)] with h hh
  simp only [Function.comp_apply]
  rw [valleyPull_pole hε hε1 b hh a1 (hv.trans (by norm_num))]
  rfl

/-! ### The curves -/

/-- A change of the parameter which rises keeps the figure of a curve framed by the depth. -/
private theorem curveFigureOn_eq_rising {C : Type u} [Category.{v} C] {Y : ℝ → ℝ} {a b : ℝ}
    (hY : Y '' Icc 0 1 = Icc a b) (hY' : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ d > 0, HasDerivAt Y d σ)
    {F γ : ℝ → ℝ × ℝ × ℝ} (hF : ∀ y ∈ Icc a b, DifferentiableAt ℝ F y)
    (hγ : ∀ σ ∈ Icc (0 : ℝ) 1, γ =ᶠ[𝓝 σ] F ∘ Y) (X : C) :
    (curveFigureOn (Icc a b) F (fun _ => (1, 0, 0)) 1 X).1 =
      (curveFigureOn (Icc 0 1) γ (fun _ => (1, 0, 0)) 1 X).1 := by
  have hd : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ d, HasDerivAt Y d σ →
      γ σ = F (Y σ) ∧ deriv γ σ = d • deriv F (Y σ) := fun σ hσ d hd =>
    ⟨(hγ σ hσ).self_of_nhds, (((hF _ (hY ▸ mem_image_of_mem Y hσ)).hasDerivAt.scomp σ
      hd).congr_of_eventuallyEq (hγ σ hσ)).deriv⟩
  apply Subset.antisymm
  · rintro _ ⟨y, hy, α, hα, β, hβ, e, rfl⟩
    rw [← hY] at hy
    obtain ⟨σ, hσ, rfl⟩ := hy
    obtain ⟨d, hd0, hd'⟩ := hY' σ hσ
    obtain ⟨e1, e2⟩ := hd σ hσ d hd'
    refine ⟨σ, hσ, α / d, div_pos hα hd0, β, hβ, e / d, ?_⟩
    simp only [e1, e2, smul_smul, mul_one, div_mul_cancel₀ _ hd0.ne']
  · rintro _ ⟨σ, hσ, α, hα, β, hβ, e, rfl⟩
    obtain ⟨d, hd0, hd'⟩ := hY' σ hσ
    obtain ⟨e1, e2⟩ := hd σ hσ d hd'
    refine ⟨Y σ, hY ▸ mem_image_of_mem Y hσ, α * d, mul_pos hα hd0, β, hβ, e * d, ?_⟩
    simp only [e1, e2, smul_smul, mul_one]

/-- A curve in a window, pulled. -/
private theorem map_windowCurve {C : Type u} [Category.{v} C] (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (hl : 0 < l) (hlε : l ≤ ε / 64) (b : Bool) (X : C) {J : Set ℝ} {g : ℝ → Plane}
    {F : ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ y ∈ J, DifferentiableAt ℝ g y ∧ |g y 0| ≤ 3 ∧ l / 16 * g y 1 ∈ Icc 0 (25 * ε))
    (hF : ∀ y ∈ J, (fun y => valleyPull ε (windowPlace b (l / 16) 0 (g y))) =ᶠ[𝓝 y] F) :
    (Figure.map (valleyPull ε)
      (curveFigureOn J (fun y => windowPlace b (l / 16) 0 (g y)) (fun _ => windowFraming b) 1
        X)).1 =
      (curveFigureOn J F (fun _ => (1, 0, 0)) 1 X).1 := by
  have key : ∀ y ∈ J, valleyPull ε (windowPlace b (l / 16) 0 (g y)) = F y ∧
      fderiv ℝ (valleyPull ε) (windowPlace b (l / 16) 0 (g y))
        (deriv (fun y => windowPlace b (l / 16) 0 (g y)) y) = deriv F y ∧
      fderiv ℝ (valleyPull ε) (windowPlace b (l / 16) 0 (g y)) (windowFraming b) =
        (5 / 12 : ℝ) • (1, 0, 0) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hg y hy
    have hd := (valleyPull_spec hε hε1 (windowPlace_mem_pullDomain hε hε1 hl hlε b h2
      ⟨h3.1, h3.2.trans (by linarith)⟩)).1
    have hp := hasDerivAt_windowPlace b (l / 16) 0 h1.hasDerivAt
    refine ⟨(hF y hy).self_of_nhds, ?_, ?_⟩
    · rw [← (hF y hy).deriv_eq, hp.deriv]
      exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun y => windowPlace b (l / 16) 0 (g y))
        y hp).deriv.symm
    · rw [fderiv_valleyPull_windowFraming hε hε1 hl hlε b h2
        ⟨h3.1, h3.2.trans (by linarith)⟩]
      simp
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨y, hy, α, hα, β, hβ, e, rfl⟩, rfl⟩
    obtain ⟨e1, e2, e3⟩ := key y hy
    refine ⟨y, hy, α, hα, β * (5 / 12), by positivity, e, ?_⟩
    simp only [map_add, map_smul, e1, e2, e3, smul_smul, mul_one]
  · rintro _ ⟨y, hy, α, hα, β, hβ, e, rfl⟩
    obtain ⟨e1, e2, e3⟩ := key y hy
    refine ⟨_, ⟨y, hy, α, hα, β / (5 / 12), by positivity, e, rfl⟩, ?_⟩
    simp only [map_add, map_smul, e1, e2, e3, smul_smul, mul_one]
    norm_num

/-! ### The tracks -/

/-- The height in a window at a time of a ribbon. -/
private def windowHeight (ε c : ℝ) (Ψ : Bool → ℝ → ℝ) (r : CapRibbon) (σ : ℝ) : ℝ :=
  ((Ψ (clock r) (height (false, r) σ) - 1 / 2) * (50 * ε) - valleyTop ε) / c

private theorem height_loopRibbon {r : CapRibbon} (hr : r ∈ loopRibbons ∨ r = .exit) (b : Bool) :
    height (b, r) = height (false, r) := by
  simp only [loopRibbons, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl) | rfl <;> cases b <;> rfl

variable {Ψ : Bool → ℝ → ℝ}

private theorem windowHeight_spec (hε : 0 < ε) (hl : 0 < l)
    (hΨ : IsFieldClock ε (l / 16) s Ψ) {r : CapRibbon} (hr : r ∈ loopRibbons) :
    (∀ σ, windowLevel ε (l / 16) (windowHeight ε (l / 16) Ψ r σ) =
      Ψ (clock r) (height (false, r) σ)) ∧
    ContDiff ℝ ∞ (windowHeight ε (l / 16) Ψ r) ∧
    (∀ σ, ∃ d > 0, HasDerivAt (windowHeight ε (l / 16) Ψ r) d σ) ∧
    windowHeight ε (l / 16) Ψ r '' Icc 0 1 = Icc (windowEnds r).1 (windowEnds r).2 := by
  have hne : ((false, r) : FieldsRibbon) ≠ (true, .left) := by simp
  have e : ∀ σ, windowLevel ε (l / 16) (windowHeight ε (l / 16) Ψ r σ) =
      Ψ (clock r) (height (false, r) σ) := fun σ => by
    simp only [windowLevel, windowHeight, columnLevel]
    field_simp
    ring
  have hsm : ContDiff ℝ ∞ (windowHeight ε (l / 16) Ψ r) :=
    (((((hΨ.smooth _).comp (FieldsColumn.contDiff_height _)).sub contDiff_const).mul
      contDiff_const).sub contDiff_const).div_const _
  have hrise : ∀ σ, ∃ d > 0, HasDerivAt (windowHeight ε (l / 16) Ψ r) d σ := fun σ => by
    have h1 : HasDerivAt (height (false, r)) (deriv (height (false, r)) σ) σ :=
      ((FieldsColumn.contDiff_height _).differentiable (by simp) σ).hasDerivAt
    have h2 := (((hΨ.smooth (clock r)).differentiable (by simp) _).hasDerivAt.comp σ h1)
    refine ⟨_, ?_, ((((h2.sub_const (1 / 2)).mul_const (50 * ε)).sub_const _).div_const _ :)⟩
    rw [FieldsColumn.deriv_height, if_neg hne]
    have := mul_pos (hΨ.rising (clock r) (height (false, r) σ))
      (sub_pos.2 (FieldsColumn.span_lt ((false, r) : FieldsRibbon)))
    positivity
  have hinj : ∀ {y y' : ℝ}, windowLevel ε (l / 16) y = windowLevel ε (l / 16) y' → y = y' :=
    fun {y y'} h => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      exacts [(windowLevel_lt hε (by positivity) hlt).ne h,
        (windowLevel_lt hε (by positivity) hlt).ne' h]
  have a32 := hΨ.agree (3 / 2) (by norm_num)
  have a214 := hΨ.agree (21 / 4) le_rfl
  have hends : windowLevel ε (l / 16) (windowEnds r).1 = Ψ (clock r) (height (false, r) 0) ∧
      windowLevel ε (l / 16) (windowEnds r).2 = Ψ (clock r) (height (false, r) 1) := by
    simp only [FieldsColumn.height_of_ne hne]
    simp only [loopRibbons, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [windowEnds, clock, FieldsColumn.span, FieldsRibbon.levels, CapRibbon.levels,
        hΨ.pair.2, hΨ.field.1, hΨ.field.2, hΨ.fan.2, hΨ.leftEdge.1, hΨ.rightEdge.1, a32, a214]
  refine ⟨e, hsm, hrise, ?_⟩
  have h0 := hinj ((e 0).trans hends.1.symm)
  have h1 := hinj ((e 1).trans hends.2.symm)
  have hmono : StrictMono (windowHeight ε (l / 16) Ψ r) := strictMono_of_deriv_pos fun σ => by
    obtain ⟨d, hd, h⟩ := hrise σ
    rwa [h.deriv]
  rw [← h0, ← h1]
  exact (hmono.monotone.monotoneOn _).image_Icc_subset.antisymm
    (intermediate_value_Icc zero_le_one hsm.continuous.continuousOn)

/-- The exit of a window. -/
private theorem map_exitLine {C : Type u} [Category.{v} C] (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (hl : 0 < l) (hlε : l ≤ ε / 64) (hΨ : IsFieldClock ε (l / 16) s Ψ) (b : Bool)
    {X : CapRibbon → ℝ → ℝ} (hX : ∀ σ, X .exit σ = 0) (A : C) :
    (Figure.map (valleyPull ε) (windowLine (!b) (l / 16) 0
      (Icc (5 + CapPiece.apexHeight 1) (25 * ε / (l / 16))) A)).1 =
      (curveFigureOn (Icc 0 1) (windowCurve (l / 16) Ψ X (b, .exit)) (fun _ => (1, 0, 0))
        1 A).1 := by
  set c := l / 16 with hc'
  have hc : 0 < c := by positivity
  have hct : c * (25 * ε / c) = 25 * ε := mul_div_cancel₀ _ hc.ne'
  have hh : (5 : ℝ) + CapPiece.apexHeight 1 = 5 + 48 / 625 := by simp [CapPiece.apexHeight]
  have htop : (5 + 48 / 625 : ℝ) ≤ 25 * ε / c := by
    rw [le_div_iff₀ hc]
    nlinarith
  rw [hh]
  set base : ℝ := if (!b) then 0 else π with hbase
  set H : ℝ → ℝ := fun y => columnLevel ε (c * y + valleyWeight ε (0, base, c * y)) with hH
  have hHs : ContDiff ℝ ∞ H :=
    (((contDiff_const.mul contDiff_id).add ((contDiff_valleyWeight hε).comp
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul contDiff_id))))).div_const
        _).add contDiff_const
  have hHd : ∀ y, 0 < deriv H y := fun y => by
    have hw : HasDerivAt (fun a => valleyWeight ε (0, base, a))
        (fderiv ℝ (valleyWeight ε) (0, base, c * y) (0, 0, 1)) (c * y) :=
      ((contDiff_valleyWeight hε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (f := fun a => ((0 : ℝ), base, a)) (c * y)
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
    have h := (((hasDerivAt_id' (c * y)).add hw).comp y ((hasDerivAt_id' y).const_mul c)
      ).div_const (50 * ε) |>.add_const (1 / 2 : ℝ)
    rw [(show HasDerivAt H _ y from h).deriv]
    have := abs_lt.1 (abs_fderiv_valleyWeight_lt hε (0, base, c * y))
    refine div_pos (mul_pos (by linarith [this.1]) (by linarith)) (by positivity)
  have hbound : ∀ y ∈ Icc (5 + 48 / 625 : ℝ) (25 * ε / c), c * y ∈ Icc 0 (25 * ε) :=
    fun y hy => ⟨mul_nonneg hc.le (by linarith [hy.1]), hct ▸ mul_le_mul_of_nonneg_left hy.2 hc.le⟩
  have hnear : ∀ y : ℝ, 0 < y →
      (fun y => valleyPull ε (windowPlace (!b) c 0 !₂[0, y])) =ᶠ[𝓝 y]
        fun y => ((1 / 2 : ℝ), windowSide c b 0, H y) := fun y hy => by
    filter_upwards [lt_mem_nhds hy] with y hy
    rw [valleyPull_windowPlace hε hε1 (!b) (by simp; positivity) (by simp)]
    cases b <;> simp [columnUndo_mk, windowSide, capAngle, hH, hbase]
  have hline : ∀ y, DifferentiableAt ℝ (fun y : ℝ => (!₂[0, y] : Plane)) y := fun y =>
    (((contDiff_piLp 2).2 fun i => by fin_cases i <;> simp <;> fun_prop :
      ContDiff ℝ ∞ fun y : ℝ => (!₂[0, y] : Plane))).differentiable (by simp) y
  rw [windowLine, map_windowCurve hε hε1 hl hlε (!b) A
    (F := fun y => ((1 / 2 : ℝ), windowSide c b 0, H y))
    (fun y hy => ⟨hline y, by simp, by simpa using hbound y hy⟩)
    (fun y hy => hnear y (by linarith [hy.1]))]
  set Φ : ℝ → ℝ := fun σ => Ψ false (height (b, .exit) σ)
  have hΦ : ContDiff ℝ ∞ Φ := (hΨ.smooth false).comp (FieldsColumn.contDiff_height _)
  have hΦd : ∀ σ, 0 < deriv Φ σ := fun σ => by
    rw [show Φ = Ψ false ∘ height (b, .exit) from rfl, deriv_comp σ
      ((hΨ.smooth false).differentiable (by simp) _)
      ((FieldsColumn.contDiff_height _).differentiable (by simp) σ), FieldsColumn.deriv_height,
      if_neg (by simp)]
    exact mul_pos (hΨ.rising _ _) (sub_pos.2 (FieldsColumn.span_lt _))
  have e1 : windowCurve c Ψ X (b, .exit) = fun σ => (1 / 2, windowSide c b 0, Φ σ) := by
    funext σ
    simp only [windowCurve, hX, clock]
    rfl
  have hmonoH : StrictMono H := strictMono_of_deriv_pos hHd
  have hmonoΦ : StrictMono Φ := strictMono_of_deriv_pos hΦd
  have iv : ∀ {f : ℝ → ℝ}, StrictMono f → Continuous f → ∀ {u w : ℝ}, u ≤ w →
      f '' Icc u w = Icc (f u) (f w) := fun {f} hf hf' {u w} h =>
    (hf.monotone.monotoneOn _).image_Icc_subset.antisymm
      (intermediate_value_Icc h hf'.continuousOn)
  have hlo : H (5 + 48 / 625) = Φ 0 := by
    have hσ : height (b, .exit) 0 = 21 / 4 := by
      cases b <;> norm_num [height, FieldsColumn.span]
    simp only [Φ, hσ, hΨ.fan.2, hH, windowLevel]
    rw [valleyWeight, lowerWeight_div_of_ge hε (show -(ε / 16) ≤ (0 : ℝ) by linarith),
      shearCutoff_eq_one hε (by norm_num) (by
        cases b <;> simp [hbase] <;> linarith [pi_gt_three])
        (by rw [abs_of_nonneg (by positivity)]; nlinarith),
      show base = base + 0 by rw [add_zero], hbase,
      sliceAngle_pole (!b) (by simp), sub_zero, one_mul, one_mul]
    cases b
    · simp [capAngle, valleyShift_pi]
    · simp [capAngle, valleyTop]
  have hhi : H (25 * ε / c) = Φ 1 := by
    have hσ : height (b, .exit) 1 = 7 := by
      cases b <;> norm_num [height, FieldsColumn.span]
    simp only [Φ, hσ, hΨ.roof, hH, hct]
    rw [valleyWeight, shearCutoff_eq_zero hε (Or.inr (Or.inr (by
      rw [abs_of_nonneg (by positivity)]; linarith)))]
    simp only [columnLevel, mul_zero, zero_mul, add_zero]
    field_simp
    norm_num
  rw [e1, curveFigureOn_planar_reparam (F := fun _ => windowSide c b 0)
      (f := fun _ => windowSide c b 0) 1 A
      (hHs.differentiable (by simp)) (fun y _ => hHd y)
      (fun y _ => ⟨differentiableAt_const _, .of_forall fun _ => rfl⟩),
    curveFigureOn_planar_reparam (F := fun _ => windowSide c b 0)
      (f := fun _ => windowSide c b 0) 1 A
      (hΦ.differentiable (by simp)) (fun y _ => hΦd y)
      (fun y _ => ⟨differentiableAt_const _, .of_forall fun _ => rfl⟩),
    iv hmonoH hHs.continuous htop, iv hmonoΦ hΦ.continuous zero_le_one, hlo, hhi]

/-- A point of the loop of a window, branch by branch. -/
private theorem windowLoop_eq_branches {C : Type u} [Category.{v} C] (b : Bool) (A : C) :
    (windowLoop b (l / 16) 0 capInside A).1 = ⋃ r ∈ loopRibbons,
      (curveFigureOn (Icc (windowEnds r).1 (windowEnds r).2)
        (fun y => windowPlace b (l / 16) 0 (branchPoint (branchOf r).1 (branchOf r).2 y))
        (fun _ => windowFraming b) 1 A).1 := by
  ext z
  simp only [mem_iUnion, mem_windowLoop_iff]
  constructor
  · rintro ⟨right, up, y, hy, hS, α, hα, β, hβ, e, rfl⟩
    obtain ⟨r, hr, hb, hy'⟩ := (notMem_capInside_iff hy).1 hS
    refine ⟨r, hr, y, hy', α, hα, β, hβ, e, ?_⟩
    simp [hb]
  · rintro ⟨r, hr, y, hy, α, hα, β, hβ, e, rfl⟩
    exact ⟨(branchOf r).1, (branchOf r).2, y, (windowEnds_mem hr hy).1,
      (notMem_capInside_iff (windowEnds_mem hr hy).1).2 ⟨r, hr, rfl, hy⟩, α, hα, β, hβ, e,
      by simp only [mul_one]⟩

/-- **The windows under the pull.** `b` is the half of the column, `!b` the side of the cap. -/
theorem exists_windowTrack (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hΨ : IsFieldClock ε (l / 16) s Ψ) {C : Type u} [Category.{v} C] (A : C) :
    ∃ X, IsWindowTrack X ∧ ∀ b : Bool,
      (Figure.map (valleyPull ε) (windowLoop (!b) (l / 16) 0 capInside A ⊔
        windowLine (!b) (l / 16) 0
          (Icc (5 + CapPiece.apexHeight 1) (25 * ε / (l / 16))) A)).1 =
      ⋃ r ∈ ({.pairLeft, .pairRight, .out, .fanLeft, .fanRight, .exit} : Finset CapRibbon),
        (curveFigureOn (Icc 0 1) (windowCurve (l / 16) Ψ X (b, r)) (fun _ => (1, 0, 0)) 1 A).1 := by
  set c := l / 16 with hc'
  have hc : 0 < c := by positivity
  set Y := windowHeight ε c Ψ
  set f : CapRibbon → ℝ → ℝ := fun r σ => branchPoint (branchOf r).1 (branchOf r).2 (Y r σ) 0
  have hopen : ∀ r ∈ loopRibbons, IsOpen (Y r ⁻¹' branchHeights (branchOf r).2) := fun r hr =>
    isOpen_Ioo.preimage (windowHeight_spec hε hl hΨ hr).2.1.continuous
  have hmem : ∀ r ∈ loopRibbons, ∀ σ ∈ Icc (0 : ℝ) 1,
      Y r σ ∈ Icc (windowEnds r).1 (windowEnds r).2 := fun r hr σ hσ =>
    (windowHeight_spec hε hl hΨ hr).2.2.2 ▸ mem_image_of_mem _ hσ
  have hdisj : ∀ r ∈ loopRibbons,
      Disjoint (Icc (0 : ℝ) 1) (Y r ⁻¹' branchHeights (branchOf r).2)ᶜ := fun r hr =>
    disjoint_compl_right_iff_subset.2 fun σ hσ =>
      (windowEnds_mem hr (hmem r hr σ hσ)).1
  choose! χ hχs hχI hχ1 hχ0 using fun r (hr : r ∈ loopRibbons) =>
    _root_.exists_contDiff_cutoff isCompact_Icc (hopen r hr).isClosed_compl (hdisj r hr)
  set X : CapRibbon → ℝ → ℝ := fun r => if r ∈ loopRibbons then fun σ => χ r σ * f r σ else 0
    with hXdef
  have hXe : ∀ r ∈ loopRibbons, ∀ σ ∈ Icc (0 : ℝ) 1, X r =ᶠ[𝓝 σ] f r := fun r hr σ hσ => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 (hχ1 r hr) σ hσ] with t ht
    simp [hXdef, hr, ht]
  have hXv : ∀ r ∈ loopRibbons, ∀ σ ∈ Icc (0 : ℝ) 1, X r σ =
      if (branchOf r).1 then branchReach (branchOf r).2 (Y r σ)
      else -branchReach (branchOf r).2 (Y r σ) := fun r hr σ hσ =>
    (hXe r hr σ hσ).self_of_nhds.trans (CapPiece.branchPoint_zero_apply _ _ _)
  have hf2 : ∀ r σ, |f r σ| ≤ 2 := fun r σ => by
    show |branchPoint (branchOf r).1 (branchOf r).2 (Y r σ) 0| ≤ 2
    have : √(1 - CapPiece.branchSin (branchOf r).2 (Y r σ) ^ 2) ≤ 1 :=
      sqrt_le_one.2 (by nlinarith)
    have h0 := sqrt_nonneg (1 - CapPiece.branchSin (branchOf r).2 (Y r σ) ^ 2)
    rw [CapPiece.branchPoint_zero_apply, branchReach]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  -- the values
  have hval : ∀ σ ∈ Icc (0 : ℝ) 1,
      X .pairLeft σ = -branchReach false (Y .pairLeft σ) ∧
      X .pairRight σ = branchReach false (Y .pairRight σ) ∧
      X .out σ = -branchReach false (Y .out σ) ∧
      X .fanLeft σ = -branchReach true (Y .fanLeft σ) ∧
      X .fanRight σ = branchReach true (Y .fanRight σ) := fun σ hσ =>
    ⟨hXv .pairLeft (by decide) σ hσ, hXv .pairRight (by decide) σ hσ, hXv .out (by decide) σ hσ,
      hXv .fanLeft (by decide) σ hσ, hXv .fanRight (by decide) σ hσ⟩
  have hYend : ∀ r ∈ loopRibbons, Y r 0 = (windowEnds r).1 ∧ Y r 1 = (windowEnds r).2 := by
    intro r hr
    obtain ⟨-, hsm, hrise, him⟩ := windowHeight_spec hε hl hΨ hr
    have hmono : StrictMono (Y r) := strictMono_of_deriv_pos fun σ => by
      obtain ⟨d, hd, h⟩ := hrise σ
      rwa [h.deriv]
    have hle := nonempty_Icc.1 (him ▸ (nonempty_Icc.2 zero_le_one).image (Y r))
    obtain ⟨σ, hσ, e⟩ := him ▸ left_mem_Icc.2 hle
    obtain ⟨σ', hσ', e'⟩ := him ▸ right_mem_Icc.2 hle
    exact ⟨le_antisymm ((hmono.monotone hσ.1).trans e.le) (hmem r hr 0 (by simp)).1,
      le_antisymm (hmem r hr 1 (by simp)).2 (e'.ge.trans (hmono.monotone hσ'.2))⟩
  have hlevel : ∀ r ∈ loopRibbons, ∀ σ, windowLevel ε c (Y r σ) =
      Ψ (clock r) (height (false, r) σ) := fun r hr => (windowHeight_spec hε hl hΨ hr).1
  have hreach : ∀ r ∈ loopRibbons, ∀ σ ∈ Icc (0 : ℝ) 1,
      branchReach (branchOf r).2 (Y r σ) ∈ Ioc (0 : ℝ) 2 := fun r hr σ hσ =>
    CapPiece.branchReach_mem _ (windowEnds_mem hr (hmem r hr σ hσ)).1
  have h3l : (173 / 100 : ℝ) < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h3u : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hord : ∀ r r' : CapRibbon, r ∈ loopRibbons → r' ∈ loopRibbons →
      branchOf r = ((branchOf r).1, true) →
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Y r σ = Y r' t →
      branchReach true (Y r σ) < branchReach false (Y r' t) := by
    intro r r' hr hr' hb σ hσ t _ e
    obtain ⟨h1, h2⟩ := (windowEnds_mem hr (hmem r hr σ hσ)).1
    rw [hb] at h1
    simp only [if_true] at h1
    obtain ⟨-, -, k3, -, k5, -⟩ := CapPiece.branchReach_spec (y := Y r σ)
    rw [← e]
    exact (k5 ⟨h1, h2⟩).trans (k3 ⟨by linarith, h2⟩)
  have hY : ∀ {y y' : ℝ}, windowLevel ε c y = windowLevel ε c y' → y = y' :=
    fun {y y'} h => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      exacts [(windowLevel_lt hε hc hlt).ne h, (windowLevel_lt hε hc hlt).ne' h]
  refine ⟨X, ⟨fun r => ?_, fun r σ => ?_, fun σ => by simp [hXdef, loopRibbons], fun σ hσ => ?_,
    fun σ hσ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun b => ?_⟩
  · by_cases hr : r ∈ loopRibbons
    · simp only [hXdef, if_pos hr]
      refine contDiff_iff_contDiffAt.2 fun σ => ?_
      by_cases hσ : Y r σ ∈ branchHeights (branchOf r).2
      · have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp σ
          ((CapPiece.contDiffAt_branchPoint (branchOf r).1 (branchOf r).2 hσ).comp σ
            (windowHeight_spec hε hl hΨ hr).2.1.contDiffAt)
        exact (hχs r hr).contDiffAt.mul (h :)
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [eventually_nhdsSet_iff_forall.1 (hχ0 r hr) σ hσ] with t ht
        simp [ht]
    · simp only [hXdef, if_neg hr]
      exact contDiff_const
  · by_cases hr : r ∈ loopRibbons
    · simp only [hXdef, if_pos hr]
      obtain ⟨c0, c1⟩ := hχI r hr σ
      obtain ⟨f0, f1⟩ := abs_le.1 (hf2 r σ)
      constructor <;> nlinarith
    · simp [hXdef, hr]
  · obtain ⟨e1, -, e3, e4, -⟩ := hval σ hσ
    have q1 := (hreach .pairLeft (by decide) σ hσ).1
    have q3 := (hreach .out (by decide) σ hσ).1
    have q4 := (hreach .fanLeft (by decide) σ hσ).1
    simp only [branchOf] at q1 q3 q4
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨-, e2, -, -, e5⟩ := hval σ hσ
    have q2 := (hreach .pairRight (by decide) σ hσ).1
    have q5 := (hreach .fanRight (by decide) σ hσ).1
    simp only [branchOf] at q2 q5
    exact ⟨by linarith, by linarith⟩
  · intro b σ hσ t ht e
    rw [height_loopRibbon (r := .out) (Or.inl (by decide)),
      height_loopRibbon (r := .fanLeft) (Or.inl (by decide))] at e
    have eY : Y .fanLeft t = Y .out σ := hY (by
      rw [hlevel _ (by decide), hlevel _ (by decide), e]; rfl)
    rw [(hval σ hσ).2.2.1, (hval t ht).2.2.2.1]
    linarith [hord .fanLeft .out (by decide) (by decide) rfl t ht σ hσ eY]
  · intro b σ hσ t ht e
    rw [height_loopRibbon (r := .fanRight) (Or.inl (by decide)),
      height_loopRibbon (r := .pairRight) (Or.inl (by decide))] at e
    have eY : Y .fanRight t = Y .pairRight σ := hY (by
      rw [hlevel _ (by decide), hlevel _ (by decide), e]; rfl)
    rw [(hval t ht).2.2.2.2, (hval σ hσ).2.1]
    exact hord .fanRight .pairRight (by decide) (by decide) rfl t ht σ hσ eY
  · intro b σ hσ _
    obtain ⟨h1, h2⟩ := hmem .out (by decide) σ hσ
    simp only [windowEnds, edgeBottom] at h1 h2
    rw [(hval σ hσ).2.2.1]
    linarith [CapPiece.branchReach_spec.2.2.1 (⟨h1, by linarith⟩ : Y .out σ ∈ Ico (4 : ℝ) (11 / 2))]
  · intro b σ hσ hσh
    obtain ⟨-, h2⟩ := hmem .pairRight (by decide) σ hσ
    simp only [windowEnds, edgeBottom] at h2
    rw [height_loopRibbon (Or.inl (by decide))] at hσh
    have hlo : windowLevel ε c (5 - 48 / 625) ≤ windowLevel ε c (Y .pairRight σ) := by
      rw [hlevel _ (by decide), ← hΨ.fan.1]
      show Ψ false (19 / 4) ≤ Ψ true _
      rw [hΨ.agree _ hσh.2]
      exact (strictMono_of_deriv_pos (hΨ.rising false)).monotone hσh.1
    have h1 : (4 : ℝ) ≤ Y .pairRight σ := not_lt.1 fun hlt =>
      absurd hlo (not_le.2 (windowLevel_lt hε hc (by linarith)))
    rw [(hval σ hσ).2.1]
    linarith [CapPiece.branchReach_spec.2.2.1
      (⟨h1, by linarith⟩ : Y .pairRight σ ∈ Ico (4 : ℝ) (11 / 2))]
  all_goals
    obtain ⟨a1, a2, a3, a4, a5⟩ := hval 0 (by simp)
    obtain ⟨b1, b2, b3, b4, b5⟩ := hval 1 (by simp)
  · rw [(hYend .pairLeft (by decide)).1] at a1
    rw [(hYend .pairRight (by decide)).1] at a2
    simp only [windowEnds] at a1 a2
    rw [a1, a2]
    have := (CapPiece.branchReach_spec (y := 773 / 625)).1 ⟨by norm_num, le_rfl⟩
    have q := (CapPiece.branchReach_mem false
      (y := 773 / 625) (by norm_num [branchHeights])).1
    exact ⟨⟨by linarith, by linarith⟩, q, this⟩
  · rw [(hYend .pairLeft (by decide)).2] at b1
    rw [(hYend .out (by decide)).1] at a3
    simp only [windowEnds] at b1 a3
    rw [b1, a3]
    obtain ⟨u1, u2⟩ := (CapPiece.branchReach_spec (y := 3)).2.1 (by norm_num)
    obtain ⟨u3, u4⟩ := (CapPiece.branchReach_spec (y := 4)).2.1 (by norm_num)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [(hYend .fanLeft (by decide)).1] at a4
    rw [(hYend .fanRight (by decide)).1] at a5
    simp only [windowEnds] at a4 a5
    rw [a4, a5]
    have := (CapPiece.branchReach_spec (y := 5 + 48 / 625)).2.2.2.2.2 ⟨by norm_num, le_rfl⟩
    have q := (CapPiece.branchReach_mem true
      (y := 5 + 48 / 625) (by norm_num [branchHeights])).1
    exact ⟨⟨by linarith, by linarith⟩, q, this⟩
  all_goals
    obtain ⟨-, -, k3, k4, k5, -⟩ := CapPiece.branchReach_spec (y := edgeBottom)
    obtain ⟨u1, u2⟩ := k4 (by norm_num [edgeBottom])
    have u3 := k3 (by norm_num [edgeBottom])
    have u4 := k5 (by norm_num [edgeBottom])
  · rw [(hYend .out (by decide)).2] at b3
    rw [(hYend .fanLeft (by decide)).2] at b4
    simp only [windowEnds] at b3 b4
    rw [b3, b4]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  · rw [(hYend .fanRight (by decide)).2] at b5
    rw [(hYend .pairRight (by decide)).2] at b2
    simp only [windowEnds] at b2 b5
    rw [b2, b5]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  -- the figure
  have hloop : ∀ r ∈ loopRibbons,
      (Figure.map (valleyPull ε) (curveFigureOn (Icc (windowEnds r).1 (windowEnds r).2)
        (fun y => windowPlace (!b) c 0 (branchPoint (branchOf r).1 (branchOf r).2 y))
        (fun _ => windowFraming (!b)) 1 A)).1 =
      (curveFigureOn (Icc 0 1) (windowCurve c Ψ X (b, r)) (fun _ => (1, 0, 0)) 1 A).1 := by
    intro r hr
    obtain ⟨-, -, hrise, him⟩ := windowHeight_spec hε hl hΨ hr
    set F : ℝ → ℝ × ℝ × ℝ := fun y => (1 / 2,
      windowSide c b (branchPoint (branchOf r).1 (branchOf r).2 y 0), windowLevel ε c y)
    have hbd : ∀ y ∈ branchHeights (branchOf r).2,
        |branchPoint (branchOf r).1 (branchOf r).2 y 0| ≤ 3 ∧ y ∈ Icc (0 : ℝ) 8 := fun y hy => by
      obtain ⟨r1, r2⟩ := CapPiece.branchReach_mem _ hy
      obtain ⟨y1, y2⟩ := CapPiece.branchHeights_subset _ hy
      refine ⟨?_, by linarith, by linarith⟩
      rw [CapPiece.branchPoint_zero_apply]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hev : ∀ y ∈ Icc (windowEnds r).1 (windowEnds r).2,
        (fun y => valleyPull ε (windowPlace (!b) c 0
          (branchPoint (branchOf r).1 (branchOf r).2 y))) =ᶠ[𝓝 y] F := fun y hy => by
      filter_upwards [isOpen_Ioo.mem_nhds (windowEnds_mem hr hy).1] with t ht
      obtain ⟨t0, t1⟩ := hbd t ht
      exact valleyPull_window hε hε1 hl hlε b t0 t1
    have hgd : ∀ y ∈ Icc (windowEnds r).1 (windowEnds r).2,
        DifferentiableAt ℝ (branchPoint (branchOf r).1 (branchOf r).2) y ∧
          |branchPoint (branchOf r).1 (branchOf r).2 y 0| ≤ 3 ∧
          c * branchPoint (branchOf r).1 (branchOf r).2 y 1 ∈ Icc 0 (25 * ε) := fun y hy => by
      have hy' := (windowEnds_mem hr hy).1
      obtain ⟨t0, t1, t2⟩ := hbd y hy'
      refine ⟨(CapPiece.contDiffAt_branchPoint _ _ hy').differentiableAt (by simp), t0, ?_⟩
      rw [CapPiece.branchPoint_one_apply]
      exact ⟨by positivity, by nlinarith⟩
    rw [map_windowCurve hε hε1 hl hlε (!b) A hgd hev]
    refine curveFigureOn_eq_rising him (fun σ _ => hrise σ) (fun y hy => ?_) (fun σ hσ => ?_) A
    · refine DifferentiableAt.congr_of_eventuallyEq ?_ (hev y hy).symm
      obtain ⟨t0, t1, t2⟩ := hgd y hy
      have h1 := (valleyPull_spec hε hε1 (windowPlace_mem_pullDomain hε hε1 hl hlε (!b) t1
        ⟨t2.1, t2.2.trans (by linarith)⟩)).1
      exact ((h1.hasFDerivAt.comp_hasDerivAt (f := fun y => windowPlace (!b) c 0
        (branchPoint (branchOf r).1 (branchOf r).2 y)) y
          (hasDerivAt_windowPlace (!b) c 0 t0.hasDerivAt)).differentiableAt :)
    · filter_upwards [hXe r hr σ hσ] with t ht
      simp only [windowCurve, Function.comp_apply, F, ht, height_loopRibbon (Or.inl hr)]
      rw [← hlevel r hr t]
  have hu : ∀ (g : CapRibbon → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)),
      (⋃ r ∈ ({.pairLeft, .pairRight, .out, .fanLeft, .fanRight, .exit} : Finset CapRibbon), g r) =
        (⋃ r ∈ loopRibbons, g r) ∪ g .exit := fun g => by
    simp [loopRibbons, union_assoc]
  rw [hu, ← map_exitLine hε hε1 hl hlε hΨ b (X := X) (fun σ => by simp [hXdef, loopRibbons]) A,
    ← iUnion₂_congr hloop]
  simp only [hc', Figure.map, Prod.fst_sup, sup_eq_union, image_union, windowLoop_eq_branches,
    image_iUnion]

/-- **The rectangles of the windows** are upright rectangles of the column. -/
theorem windowBox_isSameCoupon (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hΨ : IsFieldClock ε (l / 16) s Ψ) (b clk : Bool) {a₀ a₁ y₀ y₁ u₀ u₁ : ℝ}
    (ha : a₀ < a₁) (ha₀ : -3 ≤ a₀) (ha₁ : a₁ ≤ 3) (hy : y₀ < y₁) (hy₀ : 0 ≤ y₀) (hy₁ : y₁ ≤ 6)
    (hu : u₀ < u₁) (h₀ : Ψ clk u₀ = windowLevel ε (l / 16) y₀)
    (h₁ : Ψ clk u₁ = windowLevel ε (l / 16) y₁) :
    IsSameCoupon
      (valleyPull ε ∘ fun q : unitSquare => windowPlace (!b) (l / 16) 0
        (affineSquare !₂[a₀, y₀] !₂[a₁ - a₀, 0] !₂[0, y₁ - y₀] q))
      (fun q : unitSquare => ((1 / 2 : ℝ),
        windowSide (l / 16) b (a₀ + (a₁ - a₀) * (q : ℝ × ℝ).1),
        Ψ clk (u₀ + (u₁ - u₀) * (q : ℝ × ℝ).2))) := by
  set c := l / 16 with hc'
  have hc : 0 < c := by positivity
  set W : ℝ → ℝ := fun t => windowLevel ε c (y₀ + (y₁ - y₀) * t)
  set V : ℝ → ℝ := fun t => Ψ clk (u₀ + (u₁ - u₀) * t)
  have hWmono : StrictMono W := fun t t' h => windowLevel_lt hε hc (by nlinarith)
  have hWc : Continuous W := by
    simp only [W, windowLevel, columnLevel]
    fun_prop
  have hVmono : StrictMono V := fun t t' h =>
    strictMono_of_deriv_pos (hΨ.rising clk) (by nlinarith)
  have hVc : Continuous V := (hΨ.smooth clk).continuous.comp (by fun_prop)
  have hV0 : V 0 = W 0 := by simp [V, W, h₀]
  have hV1 : V 1 = W 1 := by simp [V, W, h₁]
  -- the change of the height inside the rectangle
  set τ : ℝ → ℝ := fun t =>
    ((((V t - 1 / 2) * (50 * ε) - valleyTop ε) / c) - y₀) / (y₁ - y₀)
  have hτ : ∀ t, W (τ t) = V t := fun t => by
    have := (sub_pos.2 hy).ne'
    simp only [W, τ, windowLevel, columnLevel]
    field_simp
    ring
  have hτmono : StrictMono τ := fun t t' h => hWmono.lt_iff_lt.1 (by rw [hτ, hτ]; exact hVmono h)
  have hτ0 : τ 0 = 0 := hWmono.injective ((hτ 0).trans hV0)
  have hτ1 : τ 1 = 1 := hWmono.injective ((hτ 1).trans hV1)
  have hτc : Continuous τ := by
    simp only [τ]
    fun_prop
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hτ0 ▸ hτmono.monotone ht.1, hτ1 ▸ hτmono.monotone ht.2⟩
  set R : unitSquare → unitSquare := fun q =>
    ⟨((q : ℝ × ℝ).1, τ (q : ℝ × ℝ).2), q.2.1, hmaps _ q.2.2⟩
  have hRb : Function.Bijective R := by
    refine ⟨fun q q' e => ?_, fun q => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (congrArg Subtype.val e)
      exact Subtype.ext (Prod.ext e1 (hτmono.injective e2))
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hτc.continuousOn
        (show (q : ℝ × ℝ).2 ∈ Icc (τ 0) (τ 1) by rw [hτ0, hτ1]; exact q.2.2)
      exact ⟨⟨((q : ℝ × ℝ).1, t), q.2.1, ht⟩, Subtype.ext (Prod.ext rfl e)⟩
  have hRc : Continuous R :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (hτc.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let ρ : unitSquare ≃ₜ unitSquare :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective R hRb) hRc
  refine ⟨ρ, fun q => ?_, fun q => ⟨?_, ?_⟩, fun q q' _ _ h => h⟩
  · obtain ⟨⟨q1, q2⟩, q3, q4⟩ := (R q).2
    show _ = valleyPull ε (windowPlace (!b) c 0 (affineSquare _ _ _ (R q : ℝ × ℝ)))
    have e : affineSquare !₂[a₀, y₀] !₂[a₁ - a₀, 0] !₂[0, y₁ - y₀] (R q : ℝ × ℝ) =
        !₂[a₀ + (a₁ - a₀) * (R q : ℝ × ℝ).1, y₀ + (y₁ - y₀) * (R q : ℝ × ℝ).2] := by
      ext i
      fin_cases i <;> simp [affineSquare, mul_comm]
    rw [e, valleyPull_window hε hε1 hl hlε b
      (by simp; rw [abs_le]; constructor <;> nlinarith)
      (by simp; constructor <;> nlinarith)]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [R, c]
    · simpa [W, V, R, c] using (hτ (q : ℝ × ℝ).2).symm
  · show τ _ = 0 ↔ _
    exact ⟨fun h => hτmono.injective (h.trans hτ0.symm), fun h => h ▸ hτ0⟩
  · show τ _ = 1 ↔ _
    exact ⟨fun h => hτmono.injective (h.trans hτ1.symm), fun h => h ▸ hτ1⟩

end Horseshoe

end DefectTQFT.FRS

end
