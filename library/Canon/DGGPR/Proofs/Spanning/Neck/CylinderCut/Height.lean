/-
The profile of the height on a ball of a cut cylinder.
-/
import Canon.Lemmas.Bordism.CylinderCollar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The height on the exterior of a ball of a cut cylinder

At the distance `s ∈ (1/√2, 1]` from the centre of the closed unit ball the height is `cutHeight s`.
It is `s² / (4 - 3 s²)` up to `39/40`, which is `r² / (r² + 4)` at the radius `r` of space, so that
the inversion in the sphere of radius two exchanges it with one minus itself; from `99/100` on it
is the height `1 - u / (1 + 2 u)` of the collar at the depth `u = 1 - s`.

## Main definitions

* `DGGPR.Spanning.cutHeight`, and `DGGPR.Spanning.sideHeight` for the two sides.

## Main results

* `DGGPR.Spanning.exists_hasDerivAt_cutHeight`: the derivative is positive.
* `DGGPR.Spanning.strictMonoOn_cutHeight`, `DGGPR.Spanning.surjOn_cutHeight`.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace DGGPR.Spanning

/-- The height of the collar at the distance `s` from the centre. -/
def rimHeight (s : ℝ) : ℝ := (2 - s) / (3 - 2 * s)

/-- The height of the turned collar at the distance `s` from the centre. -/
def shellHeight (s : ℝ) : ℝ := s ^ 2 / (4 - 3 * s ^ 2)

/-- The height at the distance `s` from the centre. -/
def cutHeight (s : ℝ) : ℝ :=
  shellHeight s + smoothTransition ((s - 39 / 40) * (200 / 3)) * (rimHeight s - shellHeight s)

variable {s : ℝ}

theorem den_pos (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 3 - 2 * s ∧ 0 < 4 - 3 * s ^ 2 :=
  ⟨by linarith [hs.2], by nlinarith [hs.1, hs.2]⟩

theorem cutHeight_of_le (hs : s ≤ 39 / 40) : cutHeight s = shellHeight s := by
  rw [cutHeight, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem cutHeight_of_ge (hs : 99 / 100 ≤ s) : cutHeight s = rimHeight s := by
  rw [cutHeight, smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

/-- Near the rim the height is that of the collar of the cylinder. -/
theorem cutHeight_rim {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1 / 100) :
    cutHeight (1 - u) = 1 - BordismB.collarProfile u := by
  have h : 1 + 2 * u ≠ 0 := by linarith
  rw [cutHeight_of_ge (by linarith), rimHeight, BordismB.collarProfile,
    show (3 : ℝ) - 2 * (1 - u) = 1 + 2 * u by ring, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq h]
  ring

theorem shellHeight_le_rimHeight (hs : s ∈ Icc (0 : ℝ) 1) : shellHeight s ≤ rimHeight s := by
  obtain ⟨h1, h2⟩ := den_pos hs
  rw [shellHeight, rimHeight, div_le_div_iff₀ h2 h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2)
    (show (0 : ℝ) ≤ 8 + 4 * s - 5 * s ^ 2 by nlinarith [hs.1, hs.2])]

theorem contDiffAt_cutHeight (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ cutHeight s := by
  obtain ⟨h1, h2⟩ := den_pos hs
  have ha : ContDiffAt ℝ ∞ rimHeight s :=
    (contDiffAt_const.sub contDiffAt_id).div (by fun_prop) h1.ne'
  have hb : ContDiffAt ℝ ∞ shellHeight s :=
    (contDiffAt_id.pow 2).div (by fun_prop) h2.ne'
  exact hb.add ((smoothTransition.contDiff.contDiffAt.comp s (by fun_prop)).mul (ha.sub hb))

/-- The height increases. -/
theorem exists_hasDerivAt_cutHeight (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ d > 0, HasDerivAt cutHeight d s := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  obtain ⟨h1, h2⟩ := den_pos hs'
  have ha : HasDerivAt rimHeight (1 / (3 - 2 * s) ^ 2) s := by
    have h := ((hasDerivAt_id s).const_sub 2).fun_div
      (((hasDerivAt_id s).const_mul 2).const_sub 3) h1.ne'
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hb : HasDerivAt shellHeight (8 * s / (4 - 3 * s ^ 2) ^ 2) s := by
    have h := (hasDerivAt_pow 2 s).fun_div
      (((hasDerivAt_pow 2 s).const_mul 3).const_sub 4) h2.ne'
    refine h.congr_deriv ?_
    field_simp
    ring
  set c : ℝ → ℝ := fun x => smoothTransition ((x - 39 / 40) * (200 / 3))
  have hcd : DifferentiableAt ℝ c s :=
    (smoothTransition.contDiff (n := ⊤)).differentiable (by simp) |>.differentiableAt.comp s
      (by fun_prop)
  have hc0 : 0 ≤ deriv c s :=
    (smoothTransition.monotone.comp fun x y h => by
      show (x - 39 / 40) * (200 / 3) ≤ (y - 39 / 40) * (200 / 3)
      linarith : Monotone c).deriv_nonneg
  refine ⟨_, ?_, hb.add (hcd.hasDerivAt.mul (ha.sub hb))⟩
  have e : c s ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have pa : 0 < 1 / (3 - 2 * s) ^ 2 := by positivity
  have pb : 0 < 8 * s / (4 - 3 * s ^ 2) ^ 2 := div_pos (by linarith [hs.1]) (by positivity)
  have hd := mul_nonneg hc0 (sub_nonneg.2 (shellHeight_le_rimHeight hs'))
  rcases eq_or_lt_of_le e.2 with h | h
  · rw [h]; linarith
  · nlinarith [mul_pos (sub_pos.2 h) pb, mul_nonneg e.1 pa.le]

theorem strictMonoOn_cutHeight : StrictMonoOn cutHeight (Icc (1 / 2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (contDiffAt_cutHeight ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Icc] at hx
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cutHeight (s := x) ⟨by linarith [hx.1], hx.2.le⟩
  rwa [h.deriv]

theorem sqrt_half_mem : √(1 / 2 : ℝ) ∈ Ioo (1 / 2 : ℝ) (39 / 40) :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem cutHeight_sqrt_half : cutHeight √(1 / 2) = 1 / 5 := by
  rw [cutHeight_of_le sqrt_half_mem.2.le, shellHeight, Real.sq_sqrt (by norm_num)]
  norm_num

theorem cutHeight_one : cutHeight 1 = 1 := by
  rw [cutHeight_of_ge (by norm_num), rimHeight]
  norm_num

/-- The values on the exterior of the ball of radius one. -/
theorem cutHeight_mem (hs : s ∈ Ioc √(1 / 2) 1) : cutHeight s ∈ Ioc (1 / 5 : ℝ) 1 := by
  have h := sqrt_half_mem.1
  have hs' : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  exact ⟨cutHeight_sqrt_half ▸
      strictMonoOn_cutHeight ⟨h.le, by linarith [sqrt_half_mem.2]⟩ hs' hs.1,
    cutHeight_one ▸ strictMonoOn_cutHeight.monotoneOn hs' (by norm_num) hs.2⟩

theorem cutHeight_lt_one (hs : s ∈ Ioo √(1 / 2) 1) : cutHeight s < 1 :=
  cutHeight_one ▸ strictMonoOn_cutHeight ⟨by linarith [hs.1, sqrt_half_mem.1], hs.2.le⟩
    (by norm_num) hs.2

theorem surjOn_cutHeight : SurjOn cutHeight (Ioc √(1 / 2) 1) (Ioc (1 / 5 : ℝ) 1) := by
  intro t ht
  have hc : ContinuousOn cutHeight (Icc √(1 / 2) 1) := fun x hx =>
    (contDiffAt_cutHeight
      ⟨by linarith [hx.1, sqrt_half_mem.1], hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by linarith [sqrt_half_mem.2]) hc
    (show t ∈ Icc (cutHeight √(1 / 2)) (cutHeight 1) by
      rw [cutHeight_sqrt_half, cutHeight_one]; exact ⟨ht.1.le, ht.2⟩)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => ht.1.ne' ?_, hx.2⟩, rfl⟩
  rw [← h, cutHeight_sqrt_half]

/-- In the collar of the cut the height is `r² / (r² + 4)` at the radius `r`. -/
theorem cutHeight_sqrt_div {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 16) :
    cutHeight √(q / (q + 1)) = q / (q + 4) := by
  have h1 : 0 < q + 1 := by linarith
  have hle : √(q / (q + 1)) ≤ 39 / 40 := by
    rw [Real.sqrt_le_iff, div_le_iff₀ h1]
    exact ⟨by norm_num, by nlinarith⟩
  have h4 : q + 4 ≠ 0 := by linarith
  rw [cutHeight_of_le hle, shellHeight, Real.sq_sqrt (div_nonneg h0 h1.le),
    show 4 - 3 * (q / (q + 1)) = (q + 4) / (q + 1) by field_simp; ring]
  field_simp

/-- The heights on the sides `out = true` and `out = false`. -/
def sideHeight (out : Bool) (s : ℝ) : ℝ := if out then cutHeight s else 1 - cutHeight s

theorem sideHeight_injOn (out : Bool) : InjOn (sideHeight out) (Ioc √(1 / 2) 1) := by
  intro x hx y hy h
  have h' : cutHeight x = cutHeight y := by cases out <;> simpa [sideHeight] using h
  exact strictMonoOn_cutHeight.injOn ⟨by linarith [hx.1, sqrt_half_mem.1], hx.2⟩
    ⟨by linarith [hy.1, sqrt_half_mem.1], hy.2⟩ h'

theorem sideHeight_mem_Icc (out : Bool) (hs : s ∈ Ioc √(1 / 2) 1) :
    sideHeight out s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := cutHeight_mem hs
  cases out <;> simp [sideHeight] <;> constructor <;> linarith

theorem sideHeight_mem_Ioo (out : Bool) (hs : s ∈ Ioo √(1 / 2) 1) :
    sideHeight out s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, -⟩ := cutHeight_mem ⟨hs.1, hs.2.le⟩
  have h2 := cutHeight_lt_one hs
  cases out <;> simp [sideHeight] <;> constructor <;> linarith

theorem contDiffAt_sideHeight (out : Bool) (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (sideHeight out) s := by
  cases out
  · exact contDiffAt_const.sub (contDiffAt_cutHeight hs)
  · exact contDiffAt_cutHeight hs

theorem exists_hasDerivAt_sideHeight (out : Bool) (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ d ≠ 0, HasDerivAt (sideHeight out) d s := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cutHeight hs
  cases out
  · exact ⟨-d, neg_ne_zero.2 hd.ne', h.const_sub 1⟩
  · exact ⟨d, hd.ne', h⟩

end DGGPR.Spanning

end
