/-
The branches of the loop of a cap over the height.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Window
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The branches of the loop of a cap

Off the heights of its four sites the loop consists of four branches which are graphs over the
height: right or left of the middle, and below or above the two highest points in the order of
the sine.  Along each branch the velocity of the loop is a multiple of that of the graph.

## Main definitions

* `DefectTQFT.FRS.CapPiece.branchPoint`: the point of a branch at a height.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_loop_eq_branchPoint`: the branches lie on the loop.
* `DefectTQFT.FRS.CapPiece.exists_branch`: the loop off its sites is covered by them.
* `DefectTQFT.FRS.CapPiece.branchReach_spec`: where the branches are, band by band of the heights.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane)

/-- The sine of the branch below (`false`) or above the highest points at the height `y`. -/
def branchSin (up : Bool) (y : ℝ) : ℝ :=
  if up then (1 + √(11 - 2 * y)) / 2 else (1 - √(11 - 2 * y)) / 2

/-- The heights of a branch. -/
def branchHeights (up : Bool) : Set ℝ :=
  Ioo (if up then 5 else 1) (11 / 2)

/-- The point of a branch at the height `y`. -/
def branchPoint (right up : Bool) (y : ℝ) : Plane :=
  !₂[(if right then 2 else -2) * √(1 - branchSin up y ^ 2), y]

@[simp]
theorem branchPoint_one_apply (right up : Bool) (y : ℝ) : branchPoint right up y 1 = y := rfl

/-- How far from the middle a branch is at the height `y`. -/
def branchReach (up : Bool) (y : ℝ) : ℝ :=
  2 * √(1 - branchSin up y ^ 2)

theorem branchPoint_zero_apply (right up : Bool) (y : ℝ) :
    branchPoint right up y 0 = if right then branchReach up y else -branchReach up y := by
  show (if right then (2 : ℝ) else -2) * _ = _
  cases right <;> simp [branchReach]

theorem branchHeights_subset (up : Bool) : branchHeights up ⊆ Ioo 1 (11 / 2) := by
  cases up <;> simp only [branchHeights, Bool.false_eq_true, if_false, if_true]
  exacts [subset_rfl, Ioo_subset_Ioo_left (by norm_num)]

theorem branchSin_mem (up : Bool) {y : ℝ} (hy : y ∈ branchHeights up) :
    height (branchSin up y) = y ∧
      branchSin up y ∈ Ioo (if up then 1 / 2 else -1) (if up then 1 else 1 / 2) := by
  obtain ⟨h1, h2⟩ := hy
  have hs := sq_sqrt (show (0 : ℝ) ≤ 11 - 2 * y by linarith)
  have hp := sqrt_pos.2 (show (0 : ℝ) < 11 - 2 * y by linarith)
  cases up <;> simp only [branchSin, height, Bool.false_eq_true, if_false, if_true] at h1 ⊢
  · refine ⟨by nlinarith, ?_, by linarith⟩
    nlinarith
  · refine ⟨by nlinarith, by linarith, ?_⟩
    nlinarith

theorem one_sub_sq_branchSin_pos (up : Bool) {y : ℝ} (hy : y ∈ branchHeights up) :
    0 < 1 - branchSin up y ^ 2 := by
  obtain ⟨-, h1, h2⟩ := branchSin_mem up hy
  cases up <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 <;> nlinarith

theorem contDiffAt_branchPoint (right up : Bool) {y : ℝ} (hy : y ∈ branchHeights up) :
    ContDiffAt ℝ ∞ (branchPoint right up) y := by
  have hs : ContDiffAt ℝ ∞ (fun y => √(11 - 2 * y)) y :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt
      (by linarith [(branchHeights_subset up hy).2] : (11 - 2 * y : ℝ) ≠ 0)
  have hσ : ContDiffAt ℝ ∞ (branchSin up) y := by
    cases up
    · exact (contDiffAt_const.sub hs).div_const 2
    · exact (contDiffAt_const.add hs).div_const 2
  have hx : ContDiffAt ℝ ∞ (fun y => √(1 - branchSin up y ^ 2)) y :=
    (contDiffAt_const.sub (hσ.pow 2)).sqrt (one_sub_sq_branchSin_pos up hy).ne'
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiffAt_const.mul hx
  · exact contDiffAt_id

/-- Near a time off the sites the loop is its branch over its height. -/
theorem loop_eq_branchPoint {t : ℝ} (right up : Bool)
    (hc : 0 < (if right then 1 else -1) * cos t)
    (hs : 0 < (if up then 1 else -1) * (sin t - 1 / 2)) :
    loop t 1 ∈ branchHeights up ∧ branchPoint right up (loop t 1) = loop t := by
  have h := sin_sq_add_cos_sq t
  have hc' : 0 < cos t ^ 2 := by cases right <;> simp at hc <;> nlinarith
  have hlt : sin t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hσ : branchSin up (height (sin t)) = sin t := by
    have e : √(11 - 2 * height (sin t)) = |2 * sin t - 1| := by
      rw [← sqrt_sq_eq_abs]
      congr 1
      simp only [height]
      ring
    cases up <;> simp only [branchSin, e, Bool.false_eq_true, if_false, if_true] at hs ⊢
    · rw [abs_of_neg (by linarith)]
      ring
    · rw [abs_of_pos (by linarith)]
      ring
  rw [loop_one_apply]
  refine ⟨?_, ?_⟩
  · obtain ⟨l1, l2⟩ := hlt
    cases up <;>
      simp only [branchHeights, height, Bool.false_eq_true, if_false, if_true] at hs ⊢ <;>
      constructor <;> nlinarith
  · ext i
    fin_cases i
    · show (if right then (2 : ℝ) else -2) * √(1 - branchSin up (height (sin t)) ^ 2) = 2 * cos t
      rw [hσ, show 1 - sin t ^ 2 = cos t ^ 2 by linarith, sqrt_sq_eq_abs]
      cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hc ⊢
      · rw [abs_of_neg (by linarith)]
        ring
      · rw [abs_of_pos (by linarith)]
    · exact (loop_one_apply t).symm

/-- **The branches lie on the loop**, with velocities along it. -/
theorem exists_loop_eq_branchPoint (right up : Bool) {y : ℝ} (hy : y ∈ branchHeights up) :
    ∃ t, loop t = branchPoint right up y ∧ loopVel t 1 ≠ 0 ∧
      loopVel t = loopVel t 1 • deriv (branchPoint right up) y := by
  obtain ⟨hh, h1, h2⟩ := branchSin_mem up hy
  have hm : branchSin up y ∈ Icc (-1 : ℝ) 1 := by
    cases up <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 <;>
      constructor <;> linarith
  have hpos := sqrt_pos.2 (one_sub_sq_branchSin_pos up hy)
  obtain ⟨t, ht, hct⟩ : ∃ t, sin t = branchSin up y ∧
      cos t = (if right then 1 else -1) * √(1 - branchSin up y ^ 2) := by
    cases right
    · exact ⟨π - arcsin (branchSin up y), by rw [sin_pi_sub, sin_arcsin hm.1 hm.2],
        by rw [cos_pi_sub, cos_arcsin]; simp⟩
    · exact ⟨arcsin (branchSin up y), sin_arcsin hm.1 hm.2, by rw [cos_arcsin]; simp⟩
  have hc : 0 < (if right then 1 else -1) * cos t := by
    rw [hct]
    cases right <;> simp [hpos]
  have hs : 0 < (if up then 1 else -1) * (sin t - 1 / 2) := by
    rw [ht]
    cases up <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢ <;> linarith
  obtain ⟨-, e⟩ := loop_eq_branchPoint right up hc hs
  have hy' : loop t 1 = y := by rw [loop_one_apply, ht, hh]
  rw [hy'] at e
  refine ⟨t, e.symm, ?_, ?_⟩
  · show (2 - 4 * sin t) * cos t ≠ 0
    have := hpos
    refine mul_ne_zero ?_ ?_
    · rw [ht]
      cases up <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 <;> linarith
    · cases right <;> simp at hc <;> linarith
  · have hev : loop =ᶠ[𝓝 t] fun u => branchPoint right up (loop u 1) := by
      have o1 : ∀ᶠ u in 𝓝 t, 0 < (if right then 1 else -1) * cos u :=
        (continuous_const.mul continuous_cos).tendsto t |>.eventually (lt_mem_nhds hc)
      have o2 : ∀ᶠ u in 𝓝 t, 0 < (if up then 1 else -1) * (sin u - 1 / 2) :=
        (continuous_const.mul (continuous_sin.sub continuous_const)).tendsto t
          |>.eventually (lt_mem_nhds hs)
      filter_upwards [o1, o2] with u hu hu' using (loop_eq_branchPoint right up hu hu').2.symm
    have hd1 : HasDerivAt (fun u => loop u 1) (loopVel t 1) t :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_loop t)
    have hd2 := ((contDiffAt_branchPoint right up hy).differentiableAt (by simp)).hasDerivAt
    rw [← hy'] at hd2
    have := (hd2.scomp t hd1).congr_of_eventuallyEq hev
    rw [hy'] at this
    exact (hasDerivAt_loop t).unique this

/-- **The loop off its sites is covered by the branches.** -/
theorem exists_branch {t : ℝ} (h : loopVel t 1 ≠ 0) :
    ∃ right up, loop t 1 ∈ branchHeights up ∧ branchPoint right up (loop t 1) = loop t := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (show (2 - 4 * sin t) * cos t ≠ 0 from h)
  obtain ⟨right, hr⟩ : ∃ right : Bool, 0 < (if right then 1 else -1) * cos t := by
    rcases lt_or_gt_of_ne h2 with h2 | h2
    exacts [⟨false, by simp [h2]⟩, ⟨true, by simp [h2]⟩]
  obtain ⟨up, hu⟩ : ∃ up : Bool, 0 < (if up then 1 else -1) * (sin t - 1 / 2) := by
    rcases lt_or_gt_of_ne h1 with h1 | h1
    exacts [⟨true, by simp; linarith⟩, ⟨false, by simp; linarith⟩]
  exact ⟨right, up, loop_eq_branchPoint right up hr hu⟩

theorem branchReach_mem (up : Bool) {y : ℝ} (hy : y ∈ branchHeights up) :
    branchReach up y ∈ Ioc (0 : ℝ) 2 := by
  have hp := one_sub_sq_branchSin_pos up hy
  refine ⟨mul_pos two_pos (sqrt_pos.2 hp), ?_⟩
  have : √(1 - branchSin up y ^ 2) ≤ 1 := (sqrt_le_one).2 (by nlinarith)
  rw [branchReach]
  linarith

/-- **Where the branches are**: below and above the highest points. -/
theorem branchReach_spec {y : ℝ} :
    (y ∈ Ioc (1 : ℝ) (773 / 625) → branchReach false y < 1) ∧
    (y ∈ Icc (3 : ℝ) 4 → branchReach false y ∈ Ioo (3 / 2 : ℝ) 2) ∧
    (y ∈ Ico (4 : ℝ) (11 / 2) → √3 < branchReach false y) ∧
    (y ∈ Ico (137 / 25 : ℝ) (11 / 2) →
      branchReach false y < √3 + 3 / 20 ∧ √3 - 3 / 20 < branchReach true y) ∧
    (y ∈ Ioo (5 : ℝ) (11 / 2) → branchReach true y < √3) ∧
    (y ∈ Ioc (5 : ℝ) (5 + 48 / 625) → branchReach true y < 29 / 50) := by
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3l : (173 / 100 : ℝ) < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h3u : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have key : ∀ up, y ∈ branchHeights up →
      branchReach up y ^ 2 = 4 * (1 - branchSin up y ^ 2) ∧ 0 < branchReach up y := fun up hy =>
    ⟨by rw [branchReach, mul_pow, sq_sqrt (one_sub_sq_branchSin_pos up hy).le]; ring,
      (branchReach_mem up hy).1⟩
  have mem : ∀ up, (if up then (5 : ℝ) else 1) < y → y < 11 / 2 → y ∈ branchHeights up :=
    fun up h h' => ⟨h, h'⟩
  have root : y < 11 / 2 → √(11 - 2 * y) ^ 2 = 11 - 2 * y ∧ 0 < √(11 - 2 * y) := fun h =>
    ⟨sq_sqrt (by linarith), sqrt_pos.2 (by linarith)⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k1, k2⟩ := key false (mem false h.1 (by linarith [h.2]))
    obtain ⟨r1, r2⟩ := root (by linarith [h.2])
    simp only [branchSin, Bool.false_eq_true, if_false] at k1
    have : 73 / 25 ≤ √(11 - 2 * y) := by nlinarith [h.2]
    nlinarith
  · obtain ⟨k1, k2⟩ := key false
      (mem false (show (1 : ℝ) < y by linarith [h.1]) (by linarith [h.2]))
    obtain ⟨r1, r2⟩ := root (by linarith [h.2])
    simp only [branchSin, Bool.false_eq_true, if_false] at k1
    have : 17 / 10 ≤ √(11 - 2 * y) := by nlinarith [h.2]
    have : √(11 - 2 * y) ≤ 9 / 4 := by nlinarith [h.1]
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨k1, k2⟩ := key false
      (mem false (show (1 : ℝ) < y by linarith [h.1]) h.2)
    obtain ⟨r1, r2⟩ := root h.2
    simp only [branchSin, Bool.false_eq_true, if_false] at k1
    have : √(11 - 2 * y) < 2 := by nlinarith [h.1]
    nlinarith
  · obtain ⟨r1, r2⟩ := root h.2
    have : √(11 - 2 * y) ≤ 1 / 5 := by nlinarith [h.1]
    refine ⟨?_, ?_⟩
    · obtain ⟨k1, k2⟩ := key false (mem false (show (1 : ℝ) < y by linarith [h.1]) h.2)
      simp only [branchSin, Bool.false_eq_true, if_false] at k1
      have : branchReach false y ≤ 184 / 100 := by nlinarith
      linarith
    · obtain ⟨k1, k2⟩ := key true (mem true (show (5 : ℝ) < y by linarith [h.1]) h.2)
      simp only [branchSin, if_true] at k1
      have : 8 / 5 ≤ branchReach true y := by nlinarith
      linarith
  · obtain ⟨k1, k2⟩ := key true (mem true h.1 h.2)
    obtain ⟨r1, r2⟩ := root h.2
    simp only [branchSin, if_true] at k1
    nlinarith
  · obtain ⟨k1, k2⟩ := key true (mem true h.1 (by linarith [h.2]))
    obtain ⟨r1, r2⟩ := root (by linarith [h.2])
    simp only [branchSin, if_true] at k1
    have : 92 / 100 ≤ √(11 - 2 * y) := by nlinarith [h.2]
    nlinarith

end DefectTQFT.FRS.CapPiece

end
