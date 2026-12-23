import Canon.Braid.Box
import Canon.Braid.Geometric
import Canon.Knot.Basic
import Canon.Knot.Standard
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.SmoothMotion
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The serpentine closure of a pure braid word on three strands

An explicit knot that contains the geometric braid of a pure word `w` on three strands. The planar
serpentine is the curve `t ↦ (xi (cos t), 0, height (sin t))`: it runs down the vertical segment
over `0`, below the box to the segment over `1`, up this segment, above the box to the segment
over `2`, down this segment, and back to the top of the first segment around the right side of
the box, through the points `(3, 0, z)`. The serpentine closure of `w` is the planar serpentine
with the three segments replaced by the strands of the geometric braid of `w`.

## Main definitions

* `Braid.Serpentine.xi`, `Braid.Serpentine.height`: the two profiles of the planar serpentine.
* `Braid.Serpentine.curve w`: the serpentine curve of the word `w`.
* `Braid.Serpentine.serpentine w hw`: the serpentine closure of a pure word, a knot.
* `Braid.Serpentine.pushed`: the serpentine closure of the empty word with its way back around the
  strands pushed out of the plane of the picture.

## Main statements

* `Braid.Serpentine.serpentine_carrier_inter_braidBox`: the knot meets the box of the braids on
  three strands exactly in the geometric braid of `w`.
* `Braid.Serpentine.curve_apply_one_of_notMem`: outside the box it lies in the plane of the
  picture.
* `Braid.Serpentine.serpentine_arc_top`, `Braid.Serpentine.serpentine_arc_bottom`,
  `Braid.Serpentine.serpentine_arc_back`: how it runs outside the box.
* `Braid.Serpentine.curve_eq_of_notMem`: the closures of `w` and of the empty word agree wherever
  one of them is outside the box.
* `Braid.Serpentine.serpentine_nil_isotopic_unknot`: the closure of the empty word is a trivial
  knot.
* `Braid.Serpentine.exists_isotopic_serpentine_append_twistWord`: a full twist of the first two
  strands below a word can be undone: the closure of the word followed by the twist is isotopic
  to a knot that contains the geometric braid of the word alone.
* `Braid.Serpentine.pushed_carrier_inter_braidBox`, `Braid.Serpentine.pushed_runs`,
  `Braid.Serpentine.mem_pushed_carrier`: the pushed serpentine meets the box in the trivial braid
  and runs outside it as the planar one does, but it leaves the plane of the picture.
* `Braid.BraidGroup.commutator_σ_sq_ne_one`: the commutator of the two full twists of neighbouring
  strands, a pure braid on three strands, is not trivial.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Braid

namespace Serpentine

open Real

/-! ### A smooth step with a straight middle part -/

/-- A smooth step from `1` to `0`: it is `1` for `u ≤ -1`, `0` for `u ≥ 1`, and equal to
`1 / 2 - u / 4` for `|u| ≤ 1 / 2`. -/
def step (u : ℝ) : ℝ :=
  1 - smoothTransition (2 * u + 2) * (1 - smoothTransition (2 - 2 * u) * (1 / 2 - u / 4))

theorem step_of_le {u : ℝ} (hu : u ≤ -1) : step u = 1 := by
  have h1 : smoothTransition (2 * u + 2) = 0 := smoothTransition.zero_of_nonpos (by linarith)
  rw [step, h1]
  ring

theorem step_of_ge {u : ℝ} (hu : 1 ≤ u) : step u = 0 := by
  have h1 : smoothTransition (2 * u + 2) = 1 := smoothTransition.one_of_one_le (by linarith)
  have h2 : smoothTransition (2 - 2 * u) = 0 := smoothTransition.zero_of_nonpos (by linarith)
  rw [step, h1, h2]
  ring

theorem step_of_mem {u : ℝ} (h1 : -1 / 2 ≤ u) (h2 : u ≤ 1 / 2) : step u = 1 / 2 - u / 4 := by
  have e1 : smoothTransition (2 * u + 2) = 1 := smoothTransition.one_of_one_le (by linarith)
  have e2 : smoothTransition (2 - 2 * u) = 1 := smoothTransition.one_of_one_le (by linarith)
  rw [step, e1, e2]
  ring

theorem step_gt {u : ℝ} (hu : u < -1 / 2) : 5 / 8 < step u := by
  have e2 : smoothTransition (2 - 2 * u) = 1 := smoothTransition.one_of_one_le (by linarith)
  have h0 := smoothTransition.nonneg (2 * u + 2)
  have h1 := smoothTransition.le_one (2 * u + 2)
  rcases le_or_gt u (-1) with h | h
  · rw [step_of_le h]; norm_num
  · rw [step, e2]
    nlinarith

theorem step_lt {u : ℝ} (hu : 1 / 2 < u) : step u < 3 / 8 := by
  have e1 : smoothTransition (2 * u + 2) = 1 := smoothTransition.one_of_one_le (by linarith)
  have h0 := smoothTransition.nonneg (2 - 2 * u)
  have h1 := smoothTransition.le_one (2 - 2 * u)
  rcases le_or_gt 1 u with h | h
  · rw [step_of_ge h]; norm_num
  · rw [step, e1]
    nlinarith

theorem step_antitone : Antitone step := by
  intro u v huv
  have hL : smoothTransition (2 * u + 2) ≤ smoothTransition (2 * v + 2) :=
    smoothTransition.monotone (by linarith)
  have hR : smoothTransition (2 - 2 * v) ≤ smoothTransition (2 - 2 * u) :=
    smoothTransition.monotone (by linarith)
  have hLu0 := smoothTransition.nonneg (2 * u + 2)
  have hLv1 := smoothTransition.le_one (2 * v + 2)
  have hRv0 := smoothTransition.nonneg (2 - 2 * v)
  have hRu1 := smoothTransition.le_one (2 - 2 * u)
  rcases le_or_gt u (-1) with h | h
  · rw [step_of_le h]
    rcases le_or_gt 1 v with h' | h'
    · rw [step_of_ge h']; norm_num
    · -- `step v ≤ 1`
      rcases le_or_gt v (-1) with h'' | h''
      · rw [step_of_le h'']
      · have : 0 ≤ smoothTransition (2 - 2 * v) * (1 / 2 - v / 4) :=
          mul_nonneg hRv0 (by linarith)
        have h3 : smoothTransition (2 - 2 * v) * (1 / 2 - v / 4) ≤ 1 := by nlinarith
        have h4 := smoothTransition.nonneg (2 * v + 2)
        rw [step]
        nlinarith
  · rcases le_or_gt 1 v with h' | h'
    · rw [step_of_ge h']
      -- `0 ≤ step u`
      rcases le_or_gt 1 u with h'' | h''
      · rw [step_of_ge h'']
      · have h3 : smoothTransition (2 - 2 * u) * (1 / 2 - u / 4) ≤ 1 := by nlinarith
        have h4 : 0 ≤ smoothTransition (2 - 2 * u) * (1 / 2 - u / 4) :=
          mul_nonneg (smoothTransition.nonneg _) (by linarith)
        have h5 := smoothTransition.le_one (2 * u + 2)
        rw [step]
        nlinarith
    · -- both in `(-1, 1)`
      have hp : smoothTransition (2 - 2 * v) * (1 / 2 - v / 4) ≤
          smoothTransition (2 - 2 * u) * (1 / 2 - u / 4) :=
        mul_le_mul hR (by linarith) (by linarith) (smoothTransition.nonneg _)
      have hq : smoothTransition (2 - 2 * u) * (1 / 2 - u / 4) ≤ 1 := by nlinarith
      have hq' : 0 ≤ 1 - smoothTransition (2 - 2 * v) * (1 / 2 - v / 4) := by nlinarith
      rw [step, step]
      have := mul_le_mul hL (sub_le_sub_left hp 1) (by linarith) (by linarith)
      linarith

/-- Two different points at which the step takes the same value lie both in the left part
`u ≤ -1 / 2` or both in the right part `u ≥ 1 / 2`. -/
theorem step_eq_imp {u v : ℝ} (huv : u < v) (h : step u = step v) : v ≤ -1 / 2 ∨ 1 / 2 ≤ u := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨hv, hu⟩ := hcon
  rcases lt_or_ge u (-1 / 2) with h1 | h1
  · have := step_gt h1
    rcases le_or_gt v (1 / 2) with h2 | h2
    · rw [step_of_mem hv.le h2] at h; linarith
    · have := step_lt h2; linarith
  · rw [step_of_mem h1 hu.le] at h
    rcases le_or_gt v (1 / 2) with h2 | h2
    · rw [step_of_mem hv.le h2] at h; linarith
    · have := step_lt h2; linarith

theorem contDiff_step : ContDiff ℝ ∞ step := by
  have h1 : ContDiff ℝ ∞ fun u : ℝ => smoothTransition (2 * u + 2) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun u : ℝ => smoothTransition (2 - 2 * u) :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have h3 : ContDiff ℝ ∞ fun u : ℝ => (1 / 2 - u / 4 : ℝ) :=
    contDiff_const.sub (contDiff_id.div_const 4)
  exact contDiff_const.sub (h1.mul (contDiff_const.sub (h2.mul h3)))

/-! ### The horizontal profile -/

/-- The horizontal profile of the serpentine, as a function of `c = cos t`: a smooth decreasing
function with the values `3`, `2`, `1`, `0` on the intervals `c ≤ -99/100`,
`-79/100 ≤ c ≤ -12/25`, `12/25 ≤ c ≤ 79/100`, `99/100 ≤ c`, and straight in between. -/
def xi (c : ℝ) : ℝ :=
  step ((c + 89 / 100) * 10) + step (c * (25 / 12)) + step ((c - 89 / 100) * 10)

theorem xi_of_ge {c : ℝ} (hc : 99 / 100 ≤ c) : xi c = 0 := by
  have e1 : step ((c + 89 / 100) * 10) = 0 := step_of_ge (by linarith)
  have e2 : step (c * (25 / 12)) = 0 := step_of_ge (by linarith)
  have e3 : step ((c - 89 / 100) * 10) = 0 := step_of_ge (by linarith)
  rw [xi, e1, e2, e3]
  norm_num

theorem xi_eq_one {c : ℝ} (h1 : 12 / 25 ≤ c) (h2 : c ≤ 79 / 100) : xi c = 1 := by
  have e1 : step ((c + 89 / 100) * 10) = 0 := step_of_ge (by linarith)
  have e2 : step (c * (25 / 12)) = 0 := step_of_ge (by linarith)
  have e3 : step ((c - 89 / 100) * 10) = 1 := step_of_le (by linarith)
  rw [xi, e1, e2, e3]
  norm_num

theorem xi_eq_two {c : ℝ} (h1 : -79 / 100 ≤ c) (h2 : c ≤ -12 / 25) : xi c = 2 := by
  have e1 : step ((c + 89 / 100) * 10) = 0 := step_of_ge (by linarith)
  have e2 : step (c * (25 / 12)) = 1 := step_of_le (by linarith)
  have e3 : step ((c - 89 / 100) * 10) = 1 := step_of_le (by linarith)
  rw [xi, e1, e2, e3]
  norm_num

theorem xi_of_le {c : ℝ} (hc : c ≤ -99 / 100) : xi c = 3 := by
  have e1 : step ((c + 89 / 100) * 10) = 1 := step_of_le (by linarith)
  have e2 : step (c * (25 / 12)) = 1 := step_of_le (by linarith)
  have e3 : step ((c - 89 / 100) * 10) = 1 := step_of_le (by linarith)
  rw [xi, e1, e2, e3]
  norm_num

theorem xi_of_mem_middle {c : ℝ} (h1 : -6 / 25 ≤ c) (h2 : c ≤ 6 / 25) :
    xi c = 3 / 2 - 25 / 48 * c := by
  have e1 : step ((c + 89 / 100) * 10) = 0 := step_of_ge (by linarith)
  have e2 : step (c * (25 / 12)) = 1 / 2 - c * (25 / 12) / 4 :=
    step_of_mem (by linarith) (by linarith)
  have e3 : step ((c - 89 / 100) * 10) = 1 := step_of_le (by linarith)
  rw [xi, e1, e2, e3]
  ring

theorem xi_of_mem_right {c : ℝ} (h1 : 21 / 25 ≤ c) (h2 : c ≤ 47 / 50) :
    xi c = 1 / 2 - 5 / 2 * (c - 89 / 100) := by
  have e1 : step ((c + 89 / 100) * 10) = 0 := step_of_ge (by linarith)
  have e2 : step (c * (25 / 12)) = 0 := step_of_ge (by linarith)
  have e3 : step ((c - 89 / 100) * 10) = 1 / 2 - (c - 89 / 100) * 10 / 4 :=
    step_of_mem (by linarith) (by linarith)
  rw [xi, e1, e2, e3]
  ring

theorem xi_of_mem_left {c : ℝ} (h1 : -47 / 50 ≤ c) (h2 : c ≤ -21 / 25) :
    xi c = 5 / 2 - 5 / 2 * (c + 89 / 100) := by
  have e1 : step ((c + 89 / 100) * 10) = 1 / 2 - (c + 89 / 100) * 10 / 4 :=
    step_of_mem (by linarith) (by linarith)
  have e2 : step (c * (25 / 12)) = 1 := step_of_le (by linarith)
  have e3 : step ((c - 89 / 100) * 10) = 1 := step_of_le (by linarith)
  rw [xi, e1, e2, e3]
  ring

/-- Two points, the first smaller than the second, at which the horizontal profile takes the
same value lie in one of four intervals around the flat parts. -/
theorem xi_eq_imp {c c' : ℝ} (hlt : c < c') (h : xi c = xi c') :
    c' ≤ -47 / 50 ∨ (-21 / 25 ≤ c ∧ c' ≤ -6 / 25) ∨ (6 / 25 ≤ c ∧ c' ≤ 21 / 25) ∨
      47 / 50 ≤ c := by
  have a1 := step_antitone (show (c + 89 / 100) * 10 ≤ (c' + 89 / 100) * 10 by linarith)
  have a2 := step_antitone (show c * (25 / 12) ≤ c' * (25 / 12) by linarith)
  have a3 := step_antitone (show (c - 89 / 100) * 10 ≤ (c' - 89 / 100) * 10 by linarith)
  simp only [xi] at h
  have b1 := step_eq_imp (show (c + 89 / 100) * 10 < (c' + 89 / 100) * 10 by linarith)
    (by linarith)
  have b2 := step_eq_imp (show c * (25 / 12) < c' * (25 / 12) by linarith) (by linarith)
  have b3 := step_eq_imp (show (c - 89 / 100) * 10 < (c' - 89 / 100) * 10 by linarith)
    (by linarith)
  rcases b1 with b1 | b1
  · left; linarith
  · rcases b2 with b2 | b2
    · right; left; constructor <;> linarith
    · rcases b3 with b3 | b3
      · right; right; left; constructor <;> linarith
      · right; right; right; linarith

/-- Two different points at which the horizontal profile takes the same value lie in one of four
intervals around the flat parts. -/
theorem xi_eq_imp' {c c' : ℝ} (hne : c ≠ c') (h : xi c = xi c') :
    (c ≤ -47 / 50 ∧ c' ≤ -47 / 50) ∨
      (-21 / 25 ≤ c ∧ c ≤ -6 / 25 ∧ -21 / 25 ≤ c' ∧ c' ≤ -6 / 25) ∨
      (6 / 25 ≤ c ∧ c ≤ 21 / 25 ∧ 6 / 25 ≤ c' ∧ c' ≤ 21 / 25) ∨
      (47 / 50 ≤ c ∧ 47 / 50 ≤ c') := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rcases xi_eq_imp hlt h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · left; exact ⟨by linarith, h1⟩
    · right; left; exact ⟨h1, by linarith, by linarith, h2⟩
    · right; right; left; exact ⟨h1, by linarith, by linarith, h2⟩
    · right; right; right; exact ⟨h1, by linarith⟩
  · rcases xi_eq_imp hlt h.symm with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · left; exact ⟨h1, by linarith⟩
    · right; left; exact ⟨by linarith, h2, h1, by linarith⟩
    · right; right; left; exact ⟨by linarith, h2, h1, by linarith⟩
    · right; right; right; exact ⟨by linarith, h1⟩

theorem contDiff_xi : ContDiff ℝ ∞ xi := by
  have h1 : ContDiff ℝ ∞ fun c : ℝ => step ((c + 89 / 100) * 10) :=
    contDiff_step.comp ((contDiff_id.add contDiff_const).mul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun c : ℝ => step (c * (25 / 12)) :=
    contDiff_step.comp (contDiff_id.mul contDiff_const)
  have h3 : ContDiff ℝ ∞ fun c : ℝ => step ((c - 89 / 100) * 10) :=
    contDiff_step.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  exact (h1.add h2).add h3

/-! ### The height profile -/

/-- The height of the serpentine, as a function of `s = sin t`: the polynomial
`-s (3 - 2 s²)² + 5 s⁴`. -/
def height (s : ℝ) : ℝ := -s * (3 - 2 * s ^ 2) ^ 2 + 5 * s ^ 4

theorem hasDerivAt_height (s : ℝ) :
    HasDerivAt height (-9 + 36 * s ^ 2 + 20 * s ^ 3 - 20 * s ^ 4) s := by
  have e : height = fun s : ℝ => -9 * s + 12 * s ^ 3 + 5 * s ^ 4 - 4 * s ^ 5 := by
    funext s
    simp only [height]
    ring
  rw [e]
  have h := ((((hasDerivAt_id s).const_mul (-9)).add ((hasDerivAt_pow 3 s).const_mul 12)).add
    ((hasDerivAt_pow 4 s).const_mul 5)).sub ((hasDerivAt_pow 5 s).const_mul 4)
  exact h.congr_deriv (by norm_num; ring)

theorem contDiff_height : ContDiff ℝ ∞ height := by
  unfold height
  fun_prop

theorem deriv_height_neg {s : ℝ} (hs : s ≤ 2 / 5) :
    -9 + 36 * s ^ 2 + 20 * s ^ 3 - 20 * s ^ 4 < 0 := by
  rcases le_or_gt s 0 with h | h
  · have h1 : 0 ≤ 20 * s ^ 2 - 46 * s + 307 / 20 := by nlinarith
    have h2 := mul_nonneg (sq_nonneg (s + 13 / 20)) h1
    nlinarith
  · have h1 : s ^ 2 ≤ 4 / 25 := by nlinarith
    have h2 : s ^ 3 ≤ 8 / 125 := by nlinarith
    have h3 : 0 ≤ s ^ 4 := by positivity
    nlinarith

theorem deriv_height_pos {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 1) :
    0 < -9 + 36 * s ^ 2 + 20 * s ^ 3 - 20 * s ^ 4 := by
  have e : -9 + 36 * s ^ 2 + 20 * s ^ 3 - 20 * s ^ 4 =
      36 * (s - 1 / 2) * (s + 1 / 2) + 20 * s ^ 3 * (1 - s) := by ring
  have h3 : 36 * (s - 1 / 2) ≤ 36 * (s - 1 / 2) * (s + 1 / 2) := by nlinarith
  have h4 : (1 / 8 : ℝ) ≤ s ^ 3 := by nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg s]
  have h5 : 20 * (1 / 8) * (1 - s) ≤ 20 * s ^ 3 * (1 - s) := by nlinarith
  rw [e]
  nlinarith

theorem strictAntiOn_height : StrictAntiOn height (Set.Iic (2 / 5)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) contDiff_height.continuous.continuousOn ?_
  intro s hs
  rw [interior_Iic] at hs
  rw [(hasDerivAt_height s).deriv]
  exact deriv_height_neg (le_of_lt hs)

theorem strictMonoOn_height : StrictMonoOn height (Set.Icc (1 / 2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_height.continuous.continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_height s).deriv]
  exact deriv_height_pos hs.1.le hs.2.le

theorem height_neg_sub (s : ℝ) : height (-s) - height s = 2 * s * (3 - 2 * s ^ 2) ^ 2 := by
  simp only [height]
  ring

theorem height_zero : height 0 = 0 := by
  norm_num [height]

theorem height_neg_of_mem {s : ℝ} (h1 : 2 / 5 ≤ s) (h2 : s ≤ 1 / 2) : height s < 0 := by
  have h3 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have h4 : 5 / 2 ≤ 3 - 2 * s ^ 2 := by linarith
  have h5 : 25 / 4 ≤ (3 - 2 * s ^ 2) ^ 2 := by nlinarith
  have h6 : s ^ 4 ≤ 1 / 16 := by nlinarith
  have h7 : 2 / 5 * (25 / 4) ≤ s * (3 - 2 * s ^ 2) ^ 2 := by nlinarith
  rw [height]
  nlinarith

/-- The height is in `[0, 1]` only for `s` in `[-1/8, 0]` or in `[4/5, 7/8]`. -/
theorem height_mem_imp {s : ℝ} (hs1 : s ≤ 1) (h0 : 0 ≤ height s) (h1 : height s ≤ 1) :
    (-1 / 8 ≤ s ∧ s ≤ 0) ∨ (4 / 5 ≤ s ∧ s ≤ 7 / 8) := by
  have v1 : 1 < height (-1 / 8) := by norm_num [height]
  have v2 : height (4 / 5) < 0 := by norm_num [height]
  have v3 : 1 < height (7 / 8) := by norm_num [height]
  rcases lt_or_ge s (-1 / 8) with c1 | c1
  · have := strictAntiOn_height (show s ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; linarith)
      (show (-1 / 8 : ℝ) ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; norm_num) c1
    linarith
  rcases le_or_gt s 0 with c2 | c2
  · exact Or.inl ⟨c1, c2⟩
  rcases le_or_gt s (2 / 5) with c3 | c3
  · have := strictAntiOn_height (show (0 : ℝ) ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; norm_num)
      (show s ∈ Set.Iic (2 / 5 : ℝ) from c3) c2
    rw [height_zero] at this
    linarith
  rcases lt_or_ge s (1 / 2) with c4 | c4
  · have := height_neg_of_mem c3.le c4.le
    linarith
  rcases lt_or_ge s (4 / 5) with c5 | c5
  · have := strictMonoOn_height (show s ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨c4, hs1⟩)
      (show (4 / 5 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 by constructor <;> norm_num) c5
    linarith
  rcases le_or_gt s (7 / 8) with c6 | c6
  · exact Or.inr ⟨c5, c6⟩
  · have := strictMonoOn_height
      (show (7 / 8 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 by constructor <;> norm_num)
      (show s ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨c4, hs1⟩) c6
    linarith

/-! ### Injectivity of the planar curve -/

private theorem aux2 {s s' : ℝ} (hs'1 : s' ≤ 1) (hs2 : 184 / 625 ≤ s ^ 2)
    (hs'2 : 184 / 625 ≤ s' ^ 2) (hs'3 : s' ^ 2 ≤ 589 / 625) (hs : s < 1 / 2) (hs' : 2 / 5 < s')
    (hz : height s = height s') : False := by
  have a1 : s ≤ -27 / 50 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show 0 < s + 27 / 50 by linarith) (show 0 < 27 / 50 - s by linarith)]
  have a2 : 27 / 50 ≤ s' := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show 0 < 27 / 50 - s' by linarith) (show 0 < 27 / 50 + s' by linarith)]
  have a3 : s' ≤ 971 / 1000 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show 0 < s' - 971 / 1000 by linarith)
      (show 0 < s' + 971 / 1000 by linarith)]
  have b1 : height (-27 / 50) ≤ height s :=
    strictAntiOn_height.antitoneOn (show s ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; linarith)
      (show (-27 / 50 : ℝ) ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; norm_num) a1
  have b2 : height s' ≤ height (971 / 1000) :=
    strictMonoOn_height.monotoneOn ⟨by linarith, hs'1⟩ ⟨by norm_num, by norm_num⟩ a3
  have b3 : height (971 / 1000) < height (-27 / 50) := by norm_num [height]
  linarith

private theorem aux {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (hx : xi c = xi c') (hz : height s = height s') (hlt : s < s') : False := by
  have hs1 : -1 ≤ s := by nlinarith [sq_nonneg c]
  have hs'1 : s' ≤ 1 := by nlinarith [sq_nonneg c']
  have hs' : 2 / 5 < s' := by
    by_contra hcon
    rw [not_lt] at hcon
    have := strictAntiOn_height (show s ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; linarith)
      (show s' ∈ Set.Iic (2 / 5 : ℝ) from hcon) hlt
    linarith
  have hs : s < 1 / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have := strictMonoOn_height (show s ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨hcon, by linarith⟩)
      (show s' ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨by linarith, hs'1⟩) hlt
    linarith
  by_cases hc : c = c'
  · subst hc
    have e : (s - s') * (s + s') = 0 := by nlinarith
    have e' : s = -s' := by
      rcases mul_eq_zero.1 e with e1 | e1
      · linarith
      · linarith
    rw [e'] at hz
    have h3 := height_neg_sub s'
    have h4 : 0 < s' := by linarith
    have h5 : s' ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
    have h6 : 0 < 3 - 2 * s' ^ 2 := by linarith
    have h7 : 0 < 2 * s' * (3 - 2 * s' ^ 2) ^ 2 := by positivity
    linarith
  · rcases xi_eq_imp' hc hx with ⟨a, b⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a, b⟩
    · have e1 := mul_nonneg (show 0 ≤ -47 / 50 - c' by linarith) (show 0 ≤ 47 / 50 - c' by linarith)
      have e2 := mul_pos (show 0 < s' - 2 / 5 by linarith) (show 0 < s' + 2 / 5 by linarith)
      nlinarith
    · have e1 := mul_nonneg (show 0 ≤ c + 21 / 25 by linarith) (show 0 ≤ 21 / 25 - c by linarith)
      have e2 := mul_nonneg (show 0 ≤ c' + 21 / 25 by linarith) (show 0 ≤ 21 / 25 - c' by linarith)
      have e3 := mul_nonneg (show 0 ≤ -6 / 25 - c' by linarith) (show 0 ≤ 6 / 25 - c' by linarith)
      exact aux2 hs'1 (by nlinarith) (by nlinarith) (by nlinarith) hs hs' hz
    · have e1 := mul_nonneg (show 0 ≤ c + 21 / 25 by linarith) (show 0 ≤ 21 / 25 - c by linarith)
      have e2 := mul_nonneg (show 0 ≤ c' + 21 / 25 by linarith) (show 0 ≤ 21 / 25 - c' by linarith)
      have e3 := mul_nonneg (show 0 ≤ c' - 6 / 25 by linarith) (show 0 ≤ c' + 6 / 25 by linarith)
      exact aux2 hs'1 (by nlinarith) (by nlinarith) (by nlinarith) hs hs' hz
    · have e1 := mul_nonneg (show 0 ≤ c' - 47 / 50 by linarith) (show 0 ≤ c' + 47 / 50 by linarith)
      have e2 := mul_pos (show 0 < s' - 2 / 5 by linarith) (show 0 < s' + 2 / 5 by linarith)
      nlinarith

/-- A point `(c, s)` of the unit circle is determined by the values of the horizontal profile at
`c` and of the height at `s`. -/
theorem planar_injective {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (hx : xi c = xi c') (hz : height s = height s') : c = c' ∧ s = s' := by
  have hss : s = s' := by
    rcases lt_trichotomy s s' with hlt | heq | hgt
    · exact (aux h h' hx hz hlt).elim
    · exact heq
    · exact (aux h' h hx.symm hz.symm hgt).elim
  subst hss
  refine ⟨?_, rfl⟩
  by_contra hc
  have e : (c - c') * (c + c') = 0 := by nlinarith
  have e' : c = -c' := by
    rcases mul_eq_zero.1 e with e1 | e1
    · exact absurd (by linarith) hc
    · linarith
  rcases xi_eq_imp' hc hx with ⟨a, b⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a, b⟩ <;> linarith

/-! ### The levels of the strands -/

theorem xi_eq_zero_of {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs1 : -1 / 8 ≤ s)
    (hs2 : s ≤ 0) : xi c = 0 := by
  refine xi_of_ge ?_
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_nonneg (show 0 ≤ s + 1 / 8 by linarith) (show 0 ≤ -s by linarith)]

theorem xi_eq_three_of {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hc : c ≤ 0) (hs1 : -1 / 8 ≤ s)
    (hs2 : s ≤ 0) : xi c = 3 := by
  refine xi_of_le ?_
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_nonneg (show 0 ≤ s + 1 / 8 by linarith) (show 0 ≤ -s by linarith)]

theorem xi_eq_one_of {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs1 : 4 / 5 ≤ s)
    (hs2 : s ≤ 7 / 8) : xi c = 1 := by
  refine xi_eq_one ?_ ?_
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_nonneg (show 0 ≤ 7 / 8 - s by linarith) (show 0 ≤ 7 / 8 + s by linarith)]
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_nonneg (show 0 ≤ s - 4 / 5 by linarith) (show 0 ≤ s + 4 / 5 by linarith)]

theorem xi_eq_two_of {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hc : c ≤ 0) (hs1 : 4 / 5 ≤ s)
    (hs2 : s ≤ 7 / 8) : xi c = 2 := by
  refine xi_eq_two ?_ ?_
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_nonneg (show 0 ≤ s - 4 / 5 by linarith) (show 0 ≤ s + 4 / 5 by linarith)]
  · by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_nonneg (show 0 ≤ 7 / 8 - s by linarith) (show 0 ≤ 7 / 8 + s by linarith)]

/-- At a point of the unit circle where the height is in `[0, 1]` the horizontal profile takes
one of the values `0`, `1`, `2`, `3`. -/
theorem xi_cases {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h0 : 0 ≤ height s) (h1 : height s ≤ 1) :
    xi c = 0 ∨ xi c = 1 ∨ xi c = 2 ∨ xi c = 3 := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  rcases height_mem_imp hs1 h0 h1 with ⟨a, b⟩ | ⟨a, b⟩
  · rcases le_total 0 c with hc | hc
    · exact Or.inl (xi_eq_zero_of h hc a b)
    · exact Or.inr (Or.inr (Or.inr (xi_eq_three_of h hc a b)))
  · rcases le_total 0 c with hc | hc
    · exact Or.inr (Or.inl (xi_eq_one_of h hc a b))
    · exact Or.inr (Or.inr (Or.inl (xi_eq_two_of h hc a b)))

/-- Where the height is stationary along the curve, it is outside `[0, 1]`. -/
theorem height_not_mem_of_deriv_eq_zero {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (hd : (-9 + 36 * s ^ 2 + 20 * s ^ 3 - 20 * s ^ 4) * c = 0) : height s < 0 ∨ 1 < height s := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  rcases mul_eq_zero.1 hd with hd | hc
  · left
    have a1 : 2 / 5 < s := by
      by_contra hcon
      rw [not_lt] at hcon
      have := deriv_height_neg hcon
      linarith
    have a2 : s < 1 / 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      have := deriv_height_pos hcon hs1
      linarith
    exact height_neg_of_mem a1.le a2.le
  · right
    rw [hc] at h
    have e : (s - 1) * (s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 e with e1 | e1
    · have : s = 1 := by linarith
      rw [this]; norm_num [height]
    · have : s = -1 := by linarith
      rw [this]; norm_num [height]

/-! ### The velocity of the horizontal profile -/

/-- Where the height is stationary along the curve, the horizontal profile is not. -/
theorem deriv_xi_cos_ne_zero {t : ℝ}
    (hd : (-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t = 0) :
    deriv (fun u => xi (cos u)) t ≠ 0 := by
  have hcs : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
  rcases mul_eq_zero.1 hd with hd | hc
  · have a1 : 2 / 5 < sin t := by
      by_contra hcon
      rw [not_lt] at hcon
      have := deriv_height_neg hcon
      linarith
    have a2 : sin t < 1 / 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      have := deriv_height_pos hcon (sin_le_one t)
      linarith
    have hs2 : sin t ^ 2 < 1 / 4 := by nlinarith
    have hs3 : 4 / 25 < sin t ^ 2 := by nlinarith
    rcases le_total 0 (cos t) with hc | hc
    · have b1 : 21 / 25 < cos t := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith [mul_nonneg hc (show 0 ≤ 21 / 25 - cos t by linarith)]
      have b2 : cos t < 47 / 50 := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      have hev : (fun u => xi (cos u)) =ᶠ[nhds t]
          fun u => 1 / 2 - 5 / 2 * (cos u - 89 / 100) := by
        have h1 : ∀ᶠ u in nhds t, 21 / 25 < cos u :=
          continuous_cos.continuousAt.eventually (lt_mem_nhds b1)
        have h2 : ∀ᶠ u in nhds t, cos u < 47 / 50 :=
          continuous_cos.continuousAt.eventually (gt_mem_nhds b2)
        filter_upwards [h1, h2] with u hu1 hu2
        exact xi_of_mem_right hu1.le hu2.le
      have hder : HasDerivAt (fun u => 1 / 2 - 5 / 2 * (cos u - 89 / 100)) (5 / 2 * sin t) t := by
        have := (((hasDerivAt_cos t).sub_const (89 / 100)).const_mul (5 / 2)).const_sub (1 / 2)
        exact this.congr_deriv (by ring)
      rw [hev.deriv_eq, hder.deriv]
      intro h0
      linarith
    · have b1 : cos t < -21 / 25 := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith [mul_nonneg (show 0 ≤ -cos t by linarith) (show 0 ≤ 21 / 25 + cos t by linarith)]
      have b2 : -47 / 50 < cos t := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      have hev : (fun u => xi (cos u)) =ᶠ[nhds t]
          fun u => 5 / 2 - 5 / 2 * (cos u + 89 / 100) := by
        have h1 : ∀ᶠ u in nhds t, -47 / 50 < cos u :=
          continuous_cos.continuousAt.eventually (lt_mem_nhds b2)
        have h2 : ∀ᶠ u in nhds t, cos u < -21 / 25 :=
          continuous_cos.continuousAt.eventually (gt_mem_nhds b1)
        filter_upwards [h1, h2] with u hu1 hu2
        exact xi_of_mem_left hu1.le hu2.le
      have hder : HasDerivAt (fun u => 5 / 2 - 5 / 2 * (cos u + 89 / 100)) (5 / 2 * sin t) t := by
        have := (((hasDerivAt_cos t).add_const (89 / 100)).const_mul (5 / 2)).const_sub (5 / 2)
        exact this.congr_deriv (by ring)
      rw [hev.deriv_eq, hder.deriv]
      intro h0
      linarith
  · have hev : (fun u => xi (cos u)) =ᶠ[nhds t] fun u => 3 / 2 - 25 / 48 * cos u := by
      have h1 : ∀ᶠ u in nhds t, -6 / 25 < cos u :=
        continuous_cos.continuousAt.eventually (lt_mem_nhds (by rw [hc]; norm_num))
      have h2 : ∀ᶠ u in nhds t, cos u < 6 / 25 :=
        continuous_cos.continuousAt.eventually (gt_mem_nhds (by rw [hc]; norm_num))
      filter_upwards [h1, h2] with u hu1 hu2
      exact xi_of_mem_middle hu1.le hu2.le
    have hder : HasDerivAt (fun u => 3 / 2 - 25 / 48 * cos u) (25 / 48 * sin t) t := by
      have := ((hasDerivAt_cos t).const_mul (25 / 48)).const_sub (3 / 2)
      exact this.congr_deriv (by ring)
    rw [hev.deriv_eq, hder.deriv]
    intro h0
    have h3 : sin t = 0 := by linarith
    rw [hc, h3] at hcs
    norm_num at hcs

/-! ### The strands and the arcs between them -/

/-- Every height in `[0, 1]` is reached where the horizontal profile is `0`. -/
theorem exists_strand_zero {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ∃ t, xi (cos t) = 0 ∧ height (sin t) = z := by
  have v1 : 1 < height (-1 / 8) := by norm_num [height]
  have hz : z ∈ Set.Icc (height 0) (height (-1 / 8)) :=
    ⟨by rw [height_zero]; exact h0, by linarith⟩
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := intermediate_value_Icc' (show (-1 / 8 : ℝ) ≤ 0 by norm_num)
    contDiff_height.continuous.continuousOn hz
  have e : sin (arcsin s) = s := sin_arcsin (by linarith) (by linarith)
  have hcs := cos_sq_add_sin_sq (arcsin s)
  rw [e] at hcs
  exact ⟨arcsin s, xi_eq_zero_of hcs (cos_arcsin_nonneg s) hs1 hs2, by rw [e]⟩

/-- Every height in `[0, 1]` is reached where the horizontal profile is `1`. -/
theorem exists_strand_one {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ∃ t, xi (cos t) = 1 ∧ height (sin t) = z := by
  have v2 : height (4 / 5) < 0 := by norm_num [height]
  have v3 : 1 < height (7 / 8) := by norm_num [height]
  have hz : z ∈ Set.Icc (height (4 / 5)) (height (7 / 8)) := ⟨by linarith, by linarith⟩
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 7 / 8 by norm_num)
    contDiff_height.continuous.continuousOn hz
  have e : sin (arcsin s) = s := sin_arcsin (by linarith) (by linarith)
  have hcs := cos_sq_add_sin_sq (arcsin s)
  rw [e] at hcs
  exact ⟨arcsin s, xi_eq_one_of hcs (cos_arcsin_nonneg s) hs1 hs2, by rw [e]⟩

/-- Every height in `[0, 1]` is reached where the horizontal profile is `2`. -/
theorem exists_strand_two {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ∃ t, xi (cos t) = 2 ∧ height (sin t) = z := by
  have v2 : height (4 / 5) < 0 := by norm_num [height]
  have v3 : 1 < height (7 / 8) := by norm_num [height]
  have hz : z ∈ Set.Icc (height (4 / 5)) (height (7 / 8)) := ⟨by linarith, by linarith⟩
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 7 / 8 by norm_num)
    contDiff_height.continuous.continuousOn hz
  have e : sin (arcsin s) = s := sin_arcsin (by linarith) (by linarith)
  have hcs := cos_sq_add_sin_sq (arcsin s)
  rw [e] at hcs
  refine ⟨π - arcsin s, ?_, by rw [sin_pi_sub, e]⟩
  rw [cos_pi_sub]
  exact xi_eq_two_of (by rw [neg_sq]; exact hcs) (by linarith [cos_arcsin_nonneg s]) hs1 hs2

private theorem height_neg_of_pos_of_lt {s s₀ : ℝ} (h0 : 0 < s) (hlt : s < s₀) (h1 : 1 / 2 ≤ s₀)
    (h2 : s₀ ≤ 1) (hz : height s₀ = 0) : height s < 0 := by
  rcases le_or_gt s (2 / 5) with c1 | c1
  · have := strictAntiOn_height (show (0 : ℝ) ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; norm_num)
      (show s ∈ Set.Iic (2 / 5 : ℝ) from c1) h0
    rw [height_zero] at this
    exact this
  rcases lt_or_ge s (1 / 2) with c2 | c2
  · exact height_neg_of_mem c1.le c2.le
  · have := strictMonoOn_height (show s ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨c2, by linarith⟩)
      (show s₀ ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨h1, h2⟩) hlt
    linarith

/-- From the top of the strand `1` to the top of the strand `2` the curve runs above the level
`1`. -/
theorem arc_top :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ (xi (cos t₁) = 1 ∧ height (sin t₁) = 1) ∧
      (xi (cos t₂) = 2 ∧ height (sin t₂) = 1) ∧ ∀ u ∈ Set.Ioo t₁ t₂, 1 < height (sin u) := by
  have v2 : height (4 / 5) < 0 := by norm_num [height]
  have v3 : 1 < height (7 / 8) := by norm_num [height]
  have hz : (1 : ℝ) ∈ Set.Icc (height (4 / 5)) (height (7 / 8)) := ⟨by linarith, by linarith⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 7 / 8 by norm_num)
    contDiff_height.continuous.continuousOn hz
  have e : sin (arcsin s) = s := sin_arcsin (by linarith) (by linarith)
  have hcs := cos_sq_add_sin_sq (arcsin s)
  rw [e] at hcs
  have hα1 : arcsin s < π / 2 := arcsin_lt_pi_div_two.2 (by linarith)
  have hα0 : 0 < arcsin s := arcsin_pos.2 (by linarith)
  refine ⟨arcsin s, π - arcsin s, by linarith, ⟨xi_eq_one_of hcs (cos_arcsin_nonneg s) hs1 hs2,
    by rw [e, hs]⟩, ⟨?_, by rw [sin_pi_sub, e, hs]⟩, ?_⟩
  · rw [cos_pi_sub]
    exact xi_eq_two_of (by rw [neg_sq]; exact hcs) (by linarith [cos_arcsin_nonneg s]) hs1 hs2
  · rintro u ⟨hu1, hu2⟩
    have hsu : s < sin u := by
      rcases le_or_gt u (π / 2) with h | h
      · have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h hu1
        rwa [e] at this
      · have := sin_lt_sin_of_lt_of_le_pi_div_two (x := arcsin s) (y := π - u) (by linarith)
          (by linarith) (by linarith)
        rwa [e, sin_pi_sub] at this
    have := strictMonoOn_height (show s ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show sin u ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨by linarith, sin_le_one u⟩) hsu
    rwa [hs] at this

/-- From the bottom of the strand `0` to the bottom of the strand `1` the curve runs below the
level `0`. -/
theorem arc_bottom :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ (xi (cos t₁) = 0 ∧ height (sin t₁) = 0) ∧
      (xi (cos t₂) = 1 ∧ height (sin t₂) = 0) ∧ ∀ u ∈ Set.Ioo t₁ t₂, height (sin u) < 0 := by
  have v2 : height (4 / 5) < 0 := by norm_num [height]
  have v3 : 1 < height (7 / 8) := by norm_num [height]
  have hz : (0 : ℝ) ∈ Set.Icc (height (4 / 5)) (height (7 / 8)) := ⟨by linarith, by linarith⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 7 / 8 by norm_num)
    contDiff_height.continuous.continuousOn hz
  have e : sin (arcsin s) = s := sin_arcsin (by linarith) (by linarith)
  have hcs := cos_sq_add_sin_sq (arcsin s)
  rw [e] at hcs
  have hα1 : arcsin s < π / 2 := arcsin_lt_pi_div_two.2 (by linarith)
  have hα0 : 0 < arcsin s := arcsin_pos.2 (by linarith)
  refine ⟨0, arcsin s, hα0, ⟨?_, by rw [sin_zero, height_zero]⟩,
    ⟨xi_eq_one_of hcs (cos_arcsin_nonneg s) hs1 hs2, by rw [e, hs]⟩, ?_⟩
  · rw [cos_zero]
    exact xi_of_ge (by norm_num)
  · rintro u ⟨hu1, hu2⟩
    have h0 : 0 < sin u := sin_pos_of_pos_of_lt_pi hu1 (by linarith [pi_pos])
    have hlt : sin u < s := by
      have := sin_lt_sin_of_lt_of_le_pi_div_two (x := u) (y := arcsin s) (by linarith [pi_pos])
        (by linarith) hu2
      rwa [e] at this
    exact height_neg_of_pos_of_lt h0 hlt (by linarith) (by linarith) hs

/-- From the bottom of the strand `2` to the top of the strand `0` the curve runs below the level
`0`, then along the line where the horizontal profile is `3`, then above the level `1`. -/
theorem arc_back :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ (xi (cos t₁) = 2 ∧ height (sin t₁) = 0) ∧
      (xi (cos t₂) = 0 ∧ height (sin t₂) = 1) ∧
      ∀ u ∈ Set.Ioo t₁ t₂, height (sin u) < 0 ∨ 1 < height (sin u) ∨ xi (cos u) = 3 := by
  have v1 : 1 < height (-1 / 8) := by norm_num [height]
  have v2 : height (4 / 5) < 0 := by norm_num [height]
  have v3 : 1 < height (7 / 8) := by norm_num [height]
  have hz : (0 : ℝ) ∈ Set.Icc (height (4 / 5)) (height (7 / 8)) := ⟨by linarith, by linarith⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 7 / 8 by norm_num)
    contDiff_height.continuous.continuousOn hz
  have hz' : (1 : ℝ) ∈ Set.Icc (height 0) (height (-1 / 8)) :=
    ⟨by rw [height_zero]; norm_num, by linarith⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Icc' (show (-1 / 8 : ℝ) ≤ 0 by norm_num)
    contDiff_height.continuous.continuousOn hz'
  have e : sin (arcsin s) = s := sin_arcsin (by linarith) (by linarith)
  have hcs := cos_sq_add_sin_sq (arcsin s)
  rw [e] at hcs
  have hα1 : arcsin s < π / 2 := arcsin_lt_pi_div_two.2 (by linarith)
  have hα0 : 0 < arcsin s := arcsin_pos.2 (by linarith)
  have e' : sin (arcsin r) = r := sin_arcsin (by linarith) (by linarith)
  have hcs' := cos_sq_add_sin_sq (arcsin r)
  rw [e'] at hcs'
  have hβ1 : arcsin r ≤ 0 := arcsin_nonpos.2 hr2
  have hβ0 : -(π / 2) ≤ arcsin r := neg_pi_div_two_le_arcsin r
  have hpi := pi_pos
  refine ⟨π - arcsin s, arcsin r + 2 * π, by linarith, ⟨?_, by rw [sin_pi_sub, e, hs]⟩,
    ⟨?_, by rw [sin_add_two_pi, e', hr]⟩, ?_⟩
  · rw [cos_pi_sub]
    exact xi_eq_two_of (by rw [neg_sq]; exact hcs) (by linarith [cos_arcsin_nonneg s]) hs1 hs2
  · rw [cos_add_two_pi]
    exact xi_eq_zero_of hcs' (cos_arcsin_nonneg r) hr1 hr2
  · rintro u ⟨hu1, hu2⟩
    rcases lt_or_ge u π with hu | hu
    · left
      have h0 : 0 < sin (π - u) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hlt : sin (π - u) < s := by
        have := sin_lt_sin_of_lt_of_le_pi_div_two (x := π - u) (y := arcsin s) (by linarith)
          (by linarith) (by linarith)
        rwa [e] at this
      rw [sin_pi_sub] at h0 hlt
      exact height_neg_of_pos_of_lt h0 hlt (by linarith) (by linarith) hs
    · right
      have hsv : sin (u - 2 * π) = sin u := sin_sub_two_pi u
      have hcv : cos (u - 2 * π) = cos u := cos_sub_two_pi u
      have hv0 : sin (u - 2 * π) ≤ 0 :=
        sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      rw [hsv] at hv0
      rcases lt_or_ge (sin u) r with hlt | hge
      · left
        have := strictAntiOn_height (show sin u ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; linarith)
          (show r ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; linarith) hlt
        rwa [hr] at this
      · right
        have hcu : cos u ≤ 0 := by
          by_contra hpos
          rw [not_le] at hpos
          have hv : -(π / 2) < u - 2 * π := by
            by_contra hcon
            rw [not_lt] at hcon
            have := cos_nonpos_of_pi_div_two_le_of_le (x := -(u - 2 * π)) (by linarith)
              (by linarith)
            rw [cos_neg, hcv] at this
            linarith
          have h3 : arcsin (sin (u - 2 * π)) = u - 2 * π := arcsin_sin hv.le (by linarith)
          have h4 : arcsin r ≤ arcsin (sin (u - 2 * π)) := by
            rw [hsv]
            exact monotone_arcsin hge
          linarith
        exact xi_eq_three_of (cos_sq_add_sin_sq u) hcu (by linarith) hv0

/-- Every height in `[0, 1]` is reached where the horizontal profile is `3`. -/
theorem exists_strand_three {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ∃ t, xi (cos t) = 3 ∧ height (sin t) = z := by
  have v1 : 1 < height (-1 / 8) := by norm_num [height]
  have hz : z ∈ Set.Icc (height 0) (height (-1 / 8)) :=
    ⟨by rw [height_zero]; exact h0, by linarith⟩
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := intermediate_value_Icc' (show (-1 / 8 : ℝ) ≤ 0 by norm_num)
    contDiff_height.continuous.continuousOn hz
  have e : sin (arcsin s) = s := sin_arcsin (by linarith) (by linarith)
  have hcs := cos_sq_add_sin_sq (arcsin s)
  rw [e] at hcs
  refine ⟨π - arcsin s, ?_, by rw [sin_pi_sub, e]⟩
  rw [cos_pi_sub]
  exact xi_eq_three_of (by rw [neg_sq]; exact hcs) (by linarith [cos_arcsin_nonneg s]) hs1 hs2

/-! ### The serpentine closure of a word on three strands -/

/-- A smooth bump: `1` at `0` and `0` outside `(-1/2, 1/2)`. -/
def bump (x : ℝ) : ℝ := smoothTransition (2 - 4 * x) * smoothTransition (2 + 4 * x)

theorem bump_zero : bump 0 = 1 := by
  have h : smoothTransition (2 : ℝ) = 1 := smoothTransition.one_of_one_le (by norm_num)
  simp [bump, h]

theorem bump_of_le {x : ℝ} (hx : x ≤ -1 / 2) : bump x = 0 := by
  have h : smoothTransition (2 + 4 * x) = 0 := smoothTransition.zero_of_nonpos (by linarith)
  rw [bump, h, mul_zero]

theorem bump_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : bump x = 0 := by
  have h : smoothTransition (2 - 4 * x) = 0 := smoothTransition.zero_of_nonpos (by linarith)
  rw [bump, h, zero_mul]

theorem contDiff_bump : ContDiff ℝ ∞ bump := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (2 - 4 * x) :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have h2 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (2 + 4 * x) :=
    smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  exact h1.mul h2

theorem bump_sub (j k : Fin 3) : bump ((j.val : ℝ) - k.val) = if k = j then 1 else 0 := by
  have b1 : bump (1 : ℝ) = 0 := bump_of_ge (by norm_num)
  have b2 : bump (2 : ℝ) = 0 := bump_of_ge (by norm_num)
  have b3 : bump (-1 : ℝ) = 0 := bump_of_le (by norm_num)
  have b4 : bump (-2 : ℝ) = 0 := bump_of_le (by norm_num)
  fin_cases j <;> fin_cases k <;> norm_num [bump_zero, b1, b2, b3, b4]

theorem bump_three_sub (k : Fin 3) : bump ((3 : ℝ) - k.val) = 0 := by
  refine bump_of_ge ?_
  have : (k.val : ℝ) ≤ 2 := by
    have := k.isLt
    have h2 : k.val ≤ 2 := by omega
    exact_mod_cast h2
  linarith

/-- The serpentine curve of a word `w` on three strands: the planar serpentine
`t ↦ (xi (cos t), 0, height (sin t))`, whose three vertical segments over the points `0`, `1`,
`2`, between the heights `0` and `1`, are replaced by the strands of the geometric braid of
`w`. -/
def curve (w : List (Fin (3 - 1) × Bool)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[xi (cos t) + ∑ k : Fin 3, bump (xi (cos t) - k.val) *
      ((strand w k (w.length * (1 - height (sin t)))).re - k.val),
    ∑ k : Fin 3, bump (xi (cos t) - k.val) * (strand w k (w.length * (1 - height (sin t)))).im,
    height (sin t)]

theorem curve_apply_two (w : List (Fin (3 - 1) × Bool)) (t : ℝ) :
    curve w t 2 = height (sin t) := rfl

/-- Outside the levels between `0` and `1` the serpentine curve of a pure word is the planar
serpentine. -/
theorem curve_of_height {w : List (Fin (3 - 1) × Bool)} (hw : strandPerm w = 1) {t : ℝ}
    (h : height (sin t) ≤ 0 ∨ 1 ≤ height (sin t)) :
    curve w t = !₂[xi (cos t), 0, height (sin t)] := by
  have hk : ∀ k : Fin 3, strand w k (w.length * (1 - height (sin t))) = (k.val : ℂ) := by
    intro k
    have hL : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    rcases h with h | h
    · rw [strand_of_length_le w k (by nlinarith), hw]
      rfl
    · exact strand_of_nonpos w k (by nlinarith)
  simp [curve, hk]

/-- Where the horizontal profile is `j`, the serpentine curve is on the strand `j`. -/
theorem curve_of_xi_eq (w : List (Fin (3 - 1) × Bool)) {t : ℝ} (j : Fin 3)
    (h : xi (cos t) = j.val) :
    curve w t = !₂[(strand w j (w.length * (1 - height (sin t)))).re,
      (strand w j (w.length * (1 - height (sin t)))).im, height (sin t)] := by
  simp only [curve, h, bump_sub, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  congr 2
  ring

/-- Where the horizontal profile is `3`, the serpentine curve is on a vertical line. -/
theorem curve_of_xi_eq_three (w : List (Fin (3 - 1) × Bool)) {t : ℝ} (h : xi (cos t) = 3) :
    curve w t = !₂[3, 0, height (sin t)] := by
  simp [curve, h, bump_three_sub]

theorem curve_nil (t : ℝ) :
    curve ([] : List (Fin (3 - 1) × Bool)) t = !₂[xi (cos t), 0, height (sin t)] := by
  simp [curve]

theorem contDiff_curve (w : List (Fin (3 - 1) × Bool)) : ContDiff ℝ ∞ (curve w) := by
  have hx : ContDiff ℝ ∞ fun t : ℝ => xi (cos t) := contDiff_xi.comp contDiff_cos
  have hz : ContDiff ℝ ∞ fun t : ℝ => height (sin t) := contDiff_height.comp contDiff_sin
  have hb : ∀ k : Fin 3, ContDiff ℝ ∞ fun t : ℝ => bump (xi (cos t) - k.val) := fun k =>
    contDiff_bump.comp (hx.sub contDiff_const)
  have hs : ∀ k : Fin 3, ContDiff ℝ ∞ fun t : ℝ =>
      strand w k (w.length * (1 - height (sin t))) := fun k =>
    (contDiff_strand w k).comp (contDiff_const.mul (contDiff_const.sub hz))
  have hre : ∀ k : Fin 3, ContDiff ℝ ∞ fun t : ℝ =>
      (strand w k (w.length * (1 - height (sin t)))).re := fun k =>
    Complex.reCLM.contDiff.comp (hs k)
  have him : ∀ k : Fin 3, ContDiff ℝ ∞ fun t : ℝ =>
      (strand w k (w.length * (1 - height (sin t)))).im := fun k =>
    Complex.imCLM.contDiff.comp (hs k)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hx.add
      (ContDiff.sum (s := Finset.univ) fun k _ => (hb k).mul ((hre k).sub contDiff_const))
  · exact ContDiff.sum (s := Finset.univ) fun k _ => (hb k).mul (him k)
  · exact hz

theorem periodic_curve (w : List (Fin (3 - 1) × Bool)) :
    Function.Periodic (curve w) (2 * π) := by
  intro t
  simp only [curve, cos_add_two_pi, sin_add_two_pi]

/-- The alternatives for a point of the circle at a level in `[0, 1]`. -/
theorem xi_cases' {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h0 : 0 ≤ height s) (h1 : height s ≤ 1) :
    (∃ j : Fin 3, xi c = j.val) ∨ xi c = 3 := by
  rcases xi_cases h h0 h1 with e | e | e | e
  · exact Or.inl ⟨0, by rw [e]; simp⟩
  · exact Or.inl ⟨1, by rw [e]; simp⟩
  · exact Or.inl ⟨2, by rw [e]; simp⟩
  · exact Or.inr e

/-- The serpentine curve of a pure word is injective modulo its period. -/
theorem curve_injective {w : List (Fin (3 - 1) × Bool)} (hw : strandPerm w = 1) {t t' : ℝ}
    (h : curve w t = curve w t') : ∃ k : ℤ, t - t' = k * (2 * π) := by
  have hz : height (sin t) = height (sin t') := congrFun (congrArg WithLp.ofLp h) 2
  have hcs := cos_sq_add_sin_sq t
  have hcs' := cos_sq_add_sin_sq t'
  have key : xi (cos t) = xi (cos t') := by
    by_cases hout : height (sin t) ≤ 0 ∨ 1 ≤ height (sin t)
    · rw [curve_of_height hw hout, curve_of_height hw (hz ▸ hout)] at h
      exact congrFun (congrArg WithLp.ofLp h) 0
    · rw [not_or, not_le, not_le] at hout
      have hre : ∀ (j : Fin 3) (τ : ℝ), (strand w j τ).re ≤ 2 := by
        intro j τ
        have := (strand_re_mem w j τ).2
        norm_num at this
        exact this
      rcases xi_cases' hcs hout.1.le hout.2.le with ⟨j, hj⟩ | hj
      · rcases xi_cases' hcs' (hz ▸ hout.1.le) (hz ▸ hout.2.le) with ⟨j', hj'⟩ | hj'
        · rw [curve_of_xi_eq w j hj, curve_of_xi_eq w j' hj', ← hz] at h
          have h0 := congrFun (congrArg WithLp.ofLp h) 0
          have h1 := congrFun (congrArg WithLp.ofLp h) 1
          have hjj : j = j' := strand_injective w (w.length * (1 - height (sin t)))
            (Complex.ext h0 h1)
          rw [hj, hj', hjj]
        · rw [curve_of_xi_eq w j hj, curve_of_xi_eq_three w hj'] at h
          have h0 : (strand w j (w.length * (1 - height (sin t)))).re = 3 :=
            congrFun (congrArg WithLp.ofLp h) 0
          have := hre j (w.length * (1 - height (sin t)))
          linarith
      · rcases xi_cases' hcs' (hz ▸ hout.1.le) (hz ▸ hout.2.le) with ⟨j', hj'⟩ | hj'
        · rw [curve_of_xi_eq_three w hj, curve_of_xi_eq w j' hj'] at h
          have h0 : (3 : ℝ) = (strand w j' (w.length * (1 - height (sin t')))).re :=
            congrFun (congrArg WithLp.ofLp h) 0
          have := hre j' (w.length * (1 - height (sin t')))
          linarith
        · rw [hj, hj']
  obtain ⟨e1, e2⟩ := planar_injective hcs hcs' key hz
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e1 e2

/-- The velocity of the serpentine curve of a pure word vanishes nowhere. -/
theorem deriv_curve_ne_zero {w : List (Fin (3 - 1) × Bool)} (hw : strandPerm w = 1) (t : ℝ) :
    deriv (curve w) t ≠ 0 := by
  have hdiff : DifferentiableAt ℝ (curve w) t := (contDiff_curve w).differentiable (by simp) t
  have hco := Knot.hasDerivAt_euclidean_iff.1 hdiff.hasDerivAt
  have h2 : deriv (curve w) t 2 =
      (-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t := by
    have h' : HasDerivAt (fun u => height (sin u))
        ((-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t) t :=
      (hasDerivAt_height (sin t)).comp t (hasDerivAt_sin t)
    exact (hco 2).unique h'
  intro h0
  have hz : (-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t = 0 := by
    rw [← h2, h0]
    rfl
  have hcont : Continuous fun u : ℝ => height (sin u) :=
    contDiff_height.continuous.comp continuous_sin
  have hev : (fun u => curve w u 0) =ᶠ[nhds t] fun u => xi (cos u) := by
    rcases height_not_mem_of_deriv_eq_zero (cos_sq_add_sin_sq t) hz with h | h
    · have : ∀ᶠ u in nhds t, height (sin u) < 0 := hcont.continuousAt.eventually (gt_mem_nhds h)
      filter_upwards [this] with u hu
      rw [curve_of_height hw (Or.inl hu.le)]
      rfl
    · have : ∀ᶠ u in nhds t, 1 < height (sin u) := hcont.continuousAt.eventually (lt_mem_nhds h)
      filter_upwards [this] with u hu
      rw [curve_of_height hw (Or.inr hu.le)]
      rfl
  have h1 : deriv (fun u => xi (cos u)) t = deriv (curve w) t 0 := by
    rw [← hev.deriv_eq]
    exact (hco 0).deriv
  refine deriv_xi_cos_ne_zero hz ?_
  rw [h1, h0]
  rfl

/-- The serpentine closure of a pure word `w` on three strands: the knot that is the geometric
braid of `w` inside the box of the braid and the planar serpentine outside. -/
def serpentine (w : List (Fin (3 - 1) × Bool)) (hw : strandPerm w = 1) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve w) (fun _ => contDiff_curve w)
    (fun _ => periodic_curve w) (fun _ => deriv_curve_ne_zero hw)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective hw h⟩)

theorem serpentine_apply (w : List (Fin (3 - 1) × Bool)) (hw : strandPerm w = 1) (i : Fin 1)
    (t : ℝ) : serpentine w hw i t = curve w t := rfl

/-! ### The serpentine closure and the box of the braid -/

theorem mem_braidBox_three {x y z : ℝ} :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ braidBox 3 ↔
      -1 / 2 ≤ x ∧ x ≤ 5 / 2 ∧ -1 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 := by
  show (-1 / 2 ≤ x ∧ x ≤ ((3 : ℕ) : ℝ) - 1 / 2 ∧ -1 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1) ↔ _
  norm_num

/-- The points of the strands between the levels `0` and `1` are in the box. -/
theorem strand_point_mem_braidBox (w : List (Fin (3 - 1) × Bool)) (j : Fin 3) (τ : ℝ) {z : ℝ}
    (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    (!₂[(strand w j τ).re, (strand w j τ).im, z] : EuclideanSpace ℝ (Fin 3)) ∈ braidBox 3 := by
  rw [mem_braidBox_three]
  have h := strand_re_mem w j τ
  have h' := abs_le.1 (strand_abs_im_le w j τ)
  norm_num at h
  exact ⟨by linarith, by linarith, by linarith, by linarith, h0, h1⟩

/-- The serpentine closure of a pure word meets the box of the braids on three strands exactly in
the geometric braid of the word. -/
theorem serpentine_carrier_inter_braidBox (w : List (Fin (3 - 1) × Bool))
    (hw : strandPerm w = 1) : (serpentine w hw).carrier ∩ braidBox 3 = geometricBraid w := by
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨hp, hbox⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    rw [serpentine_apply] at hbox ⊢
    have hz0 : 0 ≤ height (sin t) := hbox.2.2.2.2.1
    have hz1 : height (sin t) ≤ 1 := hbox.2.2.2.2.2
    rcases xi_cases' (cos_sq_add_sin_sq t) hz0 hz1 with ⟨j, hj⟩ | hj
    · rw [curve_of_xi_eq w j hj]
      refine ⟨j, 1 - height (sin t), by linarith, by linarith, ?_⟩
      rw [sub_sub_cancel]
    · rw [curve_of_xi_eq_three w hj, mem_braidBox_three] at hbox
      linarith [hbox.2.1]
  · rintro ⟨k, s, hs0, hs1, rfl⟩
    have ht : ∃ t, xi (cos t) = k.val ∧ height (sin t) = 1 - s := by
      fin_cases k
      · simpa using exists_strand_zero (z := 1 - s) (by linarith) (by linarith)
      · simpa using exists_strand_one (z := 1 - s) (by linarith) (by linarith)
      · simpa using exists_strand_two (z := 1 - s) (by linarith) (by linarith)
    obtain ⟨t, ht1, ht2⟩ := ht
    have hval : curve w t = !₂[(strand w k (w.length * s)).re,
        (strand w k (w.length * s)).im, 1 - s] := by
      rw [curve_of_xi_eq w k ht1, ht2, sub_sub_cancel]
    exact ⟨Knot.Link.mem_carrier.2 ⟨0, t, hval⟩,
      strand_point_mem_braidBox w k _ (by linarith) (by linarith)⟩

/-- Outside the box the serpentine closure lies in the plane of vanishing second coordinate. -/
theorem curve_apply_one_of_notMem {w : List (Fin (3 - 1) × Bool)} (hw : strandPerm w = 1)
    {t : ℝ} (h : curve w t ∉ braidBox 3) : curve w t 1 = 0 := by
  by_cases hout : height (sin t) ≤ 0 ∨ 1 ≤ height (sin t)
  · rw [curve_of_height hw hout]
    rfl
  · rw [not_or, not_le, not_le] at hout
    rcases xi_cases' (cos_sq_add_sin_sq t) hout.1.le hout.2.le with ⟨j, hj⟩ | hj
    · refine absurd ?_ h
      rw [curve_of_xi_eq w j hj]
      exact strand_point_mem_braidBox w j _ hout.1.le hout.2.le
    · rw [curve_of_xi_eq_three w hj]
      rfl

/-- Below the level `0`, above the level `1`, and where the horizontal profile is `3`, the
serpentine curve of a pure word is the planar serpentine and is outside the box. -/
theorem curve_outside {w : List (Fin (3 - 1) × Bool)} (hw : strandPerm w = 1) {t : ℝ}
    (h : height (sin t) < 0 ∨ 1 < height (sin t) ∨ xi (cos t) = 3) :
    curve w t = !₂[xi (cos t), 0, height (sin t)] ∧ curve w t ∉ braidBox 3 := by
  rcases h with h | h | h
  · rw [curve_of_height hw (Or.inl h.le), mem_braidBox_three]
    exact ⟨rfl, fun hb => by linarith [hb.2.2.2.2.1]⟩
  · rw [curve_of_height hw (Or.inr h.le), mem_braidBox_three]
    exact ⟨rfl, fun hb => by linarith [hb.2.2.2.2.2]⟩
  · rw [curve_of_xi_eq_three w h, h, mem_braidBox_three]
    exact ⟨rfl, fun hb => by linarith [hb.2.1]⟩

/-- The serpentine closure runs outside the box from the top end `1` to the top end `2`. -/
theorem serpentine_arc_top (w : List (Fin (3 - 1) × Bool)) (hw : strandPerm w = 1) :
    ∃ s t : ℝ, s < t ∧ serpentine w hw 0 s = !₂[(1 : ℝ), 0, 1] ∧
      serpentine w hw 0 t = !₂[(2 : ℝ), 0, 1] ∧
      ∀ u ∈ Set.Ioo s t, serpentine w hw 0 u ∉ braidBox 3 := by
  obtain ⟨t₁, t₂, hlt, ⟨a1, a2⟩, ⟨b1, b2⟩, hb⟩ := arc_top
  refine ⟨t₁, t₂, hlt, ?_, ?_, fun u hu => (curve_outside hw (Or.inr (Or.inl (hb u hu)))).2⟩
  · rw [serpentine_apply, curve_of_height hw (Or.inr a2.ge), a1, a2]
  · rw [serpentine_apply, curve_of_height hw (Or.inr b2.ge), b1, b2]

/-- The serpentine closure runs outside the box from the bottom end `0` to the bottom end `1`. -/
theorem serpentine_arc_bottom (w : List (Fin (3 - 1) × Bool)) (hw : strandPerm w = 1) :
    ∃ s t : ℝ, s < t ∧ serpentine w hw 0 s = !₂[(0 : ℝ), 0, 0] ∧
      serpentine w hw 0 t = !₂[(1 : ℝ), 0, 0] ∧
      ∀ u ∈ Set.Ioo s t, serpentine w hw 0 u ∉ braidBox 3 := by
  obtain ⟨t₁, t₂, hlt, ⟨a1, a2⟩, ⟨b1, b2⟩, hb⟩ := arc_bottom
  refine ⟨t₁, t₂, hlt, ?_, ?_, fun u hu => (curve_outside hw (Or.inl (hb u hu))).2⟩
  · rw [serpentine_apply, curve_of_height hw (Or.inl a2.le), a1, a2]
  · rw [serpentine_apply, curve_of_height hw (Or.inl b2.le), b1, b2]

/-- The serpentine closure runs outside the box from the bottom end `2` to the top end `0`. -/
theorem serpentine_arc_back (w : List (Fin (3 - 1) × Bool)) (hw : strandPerm w = 1) :
    ∃ s t : ℝ, s < t ∧ serpentine w hw 0 s = !₂[(2 : ℝ), 0, 0] ∧
      serpentine w hw 0 t = !₂[(0 : ℝ), 0, 1] ∧
      ∀ u ∈ Set.Ioo s t, serpentine w hw 0 u ∉ braidBox 3 := by
  obtain ⟨t₁, t₂, hlt, ⟨a1, a2⟩, ⟨b1, b2⟩, hb⟩ := arc_back
  refine ⟨t₁, t₂, hlt, ?_, ?_, fun u hu => (curve_outside hw (hb u hu)).2⟩
  · rw [serpentine_apply, curve_of_height hw (Or.inl a2.le), a1, a2]
  · rw [serpentine_apply, curve_of_height hw (Or.inr b2.ge), b1, b2]

/-- At every parameter at which the serpentine closure of a pure word or that of the empty word
is outside the box, the two are at the same point. -/
theorem curve_eq_of_notMem {w : List (Fin (3 - 1) × Bool)} (hw : strandPerm w = 1) {t : ℝ}
    (h : curve w t ∉ braidBox 3 ∨ curve [] t ∉ braidBox 3) : curve w t = curve [] t := by
  by_cases hout : height (sin t) ≤ 0 ∨ 1 ≤ height (sin t)
  · rw [curve_of_height hw hout, curve_nil]
  · rw [not_or, not_le, not_le] at hout
    rcases xi_cases' (cos_sq_add_sin_sq t) hout.1.le hout.2.le with ⟨j, hj⟩ | hj
    · exfalso
      rcases h with h | h
      · refine h ?_
        rw [curve_of_xi_eq w j hj]
        exact strand_point_mem_braidBox w j _ hout.1.le hout.2.le
      · refine h ?_
        rw [curve_of_xi_eq [] j hj]
        exact strand_point_mem_braidBox [] j _ hout.1.le hout.2.le
    · rw [curve_of_xi_eq_three w hj, curve_of_xi_eq_three [] hj]

/-- The serpentine closure passes through the points `(3, 0, z)` with `0 ≤ z ≤ 1`, on the right
of the box. -/
theorem mem_serpentine_carrier (w : List (Fin (3 - 1) × Bool)) (hw : strandPerm w = 1) {z : ℝ}
    (h0 : 0 ≤ z) (h1 : z ≤ 1) : !₂[(3 : ℝ), 0, z] ∈ (serpentine w hw).carrier := by
  obtain ⟨t, ht1, ht2⟩ := exists_strand_three h0 h1
  exact Knot.Link.mem_carrier.2
    ⟨0, t, by rw [serpentine_apply, curve_of_xi_eq_three w ht1, ht2]⟩

/-- A word on three strands whose braid is pure does not permute the strands. -/
theorem strandPerm_eq_one_of_mem {w : List (Fin (3 - 1) × Bool)}
    (h : BraidGroup.mk 3 (FreeGroup.mk w) ∈ PureBraidGroup 3) : strandPerm w = 1 := by
  rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 h, inv_one]

/-! ### The serpentine closure of the empty word is trivial -/

/-- A family of closed curves from the planar serpentine, at `u = 0`, to the unit circle of the
horizontal plane, at `u = 1`: the serpentine is flattened while it is pulled apart in the
direction of the second coordinate. -/
def unfold (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - u) * xi (cos t) - cos (π * u) * u * cos t, u * sin t,
    sin (π * u) * u * cos t + (1 - u) * height (sin t)]

theorem contDiff_unfold : ContDiff ℝ ∞ fun p : ℝ × ℝ => unfold p.1 p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hcu : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (π * p.1) :=
    contDiff_cos.comp (contDiff_const.mul hu)
  have hsu : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (π * p.1) :=
    contDiff_sin.comp (contDiff_const.mul hu)
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => xi (cos p.2) := contDiff_xi.comp hc
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => height (sin p.2) := contDiff_height.comp hs
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_const.sub hu).mul hx).sub ((hcu.mul hu).mul hc)
  · exact hu.mul hs
  · exact ((hsu.mul hu).mul hc).add ((contDiff_const.sub hu).mul hz)

theorem contDiff_unfold_right (u : ℝ) : ContDiff ℝ ∞ (unfold u) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  exact contDiff_unfold.comp h

theorem periodic_unfold (u : ℝ) : Function.Periodic (unfold u) (2 * π) := by
  intro t
  simp only [unfold, cos_add_two_pi, sin_add_two_pi]

theorem unfold_zero (t : ℝ) : unfold 0 t = curve [] t := by
  rw [curve_nil]
  simp [unfold]

theorem unfold_one (t : ℝ) : unfold 1 t = Knot.unknotCurve t := by
  simp [unfold, Knot.unknotCurve]

/-- For `u` in `[0, 1]` the curve of the family is injective modulo its period. -/
theorem unfold_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {s t : ℝ}
    (h : unfold u s = unfold u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · rw [← hu0, unfold_zero, unfold_zero] at h
    exact curve_injective strandPerm_nil h
  · have h1 : u * sin s = u * sin t := congrFun (congrArg WithLp.ofLp h) 1
    have hs : sin s = sin t := mul_left_cancel₀ hu0.ne' h1
    refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hs
    rcases eq_or_lt_of_le hu.2 with hu1 | hu1
    · rw [hu1, unfold_one, unfold_one] at h
      exact congrFun (congrArg WithLp.ofLp h) 0
    · have h2 : sin (π * u) * u * cos s + (1 - u) * height (sin s) =
          sin (π * u) * u * cos t + (1 - u) * height (sin t) :=
        congrFun (congrArg WithLp.ofLp h) 2
      rw [hs] at h2
      have hpos : 0 < sin (π * u) * u :=
        mul_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])) hu0
      have h3 : sin (π * u) * u * (cos s - cos t) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hpos.ne'
      · linarith

/-- For `u` in `[0, 1]` the velocity of the curve of the family vanishes nowhere. -/
theorem deriv_unfold_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (unfold u) t ≠ 0 := by
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · have e : unfold u = curve [] := by
      funext t'
      rw [← hu0, unfold_zero]
    rw [e]
    exact deriv_curve_ne_zero strandPerm_nil t
  · have hdiff : DifferentiableAt ℝ (unfold u) t :=
      (contDiff_unfold_right u).differentiable (by simp) t
    have hco := Knot.hasDerivAt_euclidean_iff.1 hdiff.hasDerivAt
    intro h0
    have d1 : deriv (unfold u) t 1 = u * cos t :=
      (hco 1).unique ((hasDerivAt_sin t).const_mul u)
    have hc : cos t = 0 := by
      have : u * cos t = 0 := by
        rw [← d1, h0]
        rfl
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hu0.ne'
      · exact h
    have hs : sin t ^ 2 = 1 := by
      have := sin_sq_add_cos_sq t
      rw [hc] at this
      linarith
    rcases eq_or_lt_of_le hu.2 with hu1 | hu1
    · have d0 : deriv (unfold u) t 0 = -sin t := by
        have hf : (fun s => unfold u s 0) = fun s => cos s := by
          funext s
          rw [hu1, unfold_one]
          rfl
        have := hco 0
        rw [hf] at this
        exact this.unique (hasDerivAt_cos t)
      have : -sin t = 0 := by
        rw [← d0, h0]
        rfl
      have hs0 : sin t = 0 := by linarith
      rw [hs0] at hs
      norm_num at hs
    · have d2 : deriv (unfold u) t 2 = sin (π * u) * u * (-sin t) +
          (1 - u) * ((-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t) :=
        (hco 2).unique (((hasDerivAt_cos t).const_mul (sin (π * u) * u)).add
          (((hasDerivAt_height (sin t)).comp t (hasDerivAt_sin t)).const_mul (1 - u)))
      have : sin (π * u) * u * (-sin t) +
          (1 - u) * ((-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t) = 0 := by
        rw [← d2, h0]
        rfl
      rw [hc] at this
      have hpos : 0 < sin (π * u) * u :=
        mul_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])) hu0
      have h3 : sin (π * u) * u * sin t = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hpos.ne'
      · rw [h4] at hs
        norm_num at hs

/-- The serpentine closure of the empty word, three vertical segments joined in turn by planar
arcs, is a trivial knot. -/
theorem serpentine_nil_isotopic_unknot :
    (serpentine [] strandPerm_nil).IsotopicB Knot.unknot :=
  Knot.Link.isotopic_of_curveFamily _ _ (fun u _ => unfold u) (fun _ => contDiff_unfold)
    (fun u _ _ => periodic_unfold u) (fun _ hu _ => deriv_unfold_ne_zero hu)
    (fun _ hu i j _ _ h => ⟨Subsingleton.elim i j, unfold_injective hu h⟩)
    (fun _ t => unfold_zero t) (fun _ t => unfold_one t)

/-! ### The profile below the box -/

theorem xi_antitone : Antitone xi := fun c c' h =>
  add_le_add (add_le_add (step_antitone (by linarith)) (step_antitone (by linarith)))
    (step_antitone (by linarith))

theorem xi_nonneg (c : ℝ) : 0 ≤ xi c := by
  have h := xi_antitone (le_max_left c 1)
  rwa [xi_of_ge (le_trans (by norm_num) (le_max_right c 1))] at h

/-- At a point of the unit circle where the height is not positive the horizontal profile is at
most `1` or at least `2`: below the box the serpentine runs from the strand `0` to the strand `1`
and from the strand `2` to the right. -/
theorem xi_le_one_or_two_le {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hz : height s ≤ 0) :
    xi c ≤ 1 ∨ 2 ≤ xi c := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  have hs0 : 0 ≤ s := by
    by_contra hneg
    rw [not_le] at hneg
    have := strictAntiOn_height (show s ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; linarith)
      (show (0 : ℝ) ∈ Set.Iic (2 / 5 : ℝ) by rw [Set.mem_Iic]; norm_num) hneg
    rw [height_zero] at this
    linarith
  have hs2 : s ≤ 17 / 20 := by
    by_contra hgt
    rw [not_le] at hgt
    have v : 0 < height (17 / 20) := by norm_num [height]
    have := strictMonoOn_height (show (17 / 20 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 by
      rw [Set.mem_Icc]; norm_num) (show s ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨by linarith, hs1⟩) hgt
    linarith
  have hc : 12 / 25 ≤ c ∨ c ≤ -12 / 25 := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    nlinarith [mul_nonneg hs0 (show 0 ≤ 17 / 20 - s by linarith),
      mul_pos (show 0 < 12 / 25 - c by linarith) (show 0 < c + 12 / 25 by linarith)]
  rcases hc with hc | hc
  · left
    have := xi_antitone hc
    rwa [xi_eq_one le_rfl (by norm_num)] at this
  · right
    have := xi_antitone hc
    rwa [xi_eq_two (by norm_num) le_rfl] at this

/-! ### A full twist of the first two strands below a word -/

/-- The word of the full twist of the first two of three strands, or of its inverse. -/
def twistWord (ε : Bool) : List (Fin (3 - 1) × Bool) := [(0, ε), (0, ε)]

/-- The angle through which the first two strands have turned about each other at the depth `σ`
of a full twist. -/
def twistAngle (ε : Bool) (σ : ℝ) : ℝ := turnAngle ε σ + turnAngle ε (σ - 1)

theorem contDiff_twistAngle (ε : Bool) : ContDiff ℝ ∞ (twistAngle ε) :=
  (contDiff_turnAngle ε).add ((contDiff_turnAngle ε).comp (contDiff_id.sub contDiff_const))

theorem twistAngle_of_nonpos (ε : Bool) {σ : ℝ} (h : σ ≤ 0) : twistAngle ε σ = 0 := by
  rw [twistAngle, turnAngle_of_nonpos ε h, turnAngle_of_nonpos ε (by linarith), add_zero]

theorem cos_twistAngle_of_two_le (ε : Bool) {σ : ℝ} (h : 2 ≤ σ) : cos (twistAngle ε σ) = 1 := by
  cases ε
  · rw [twistAngle, turnAngle_false_of_one_le (by linarith),
      turnAngle_false_of_one_le (by linarith), ← two_mul, cos_two_pi]
  · rw [twistAngle, turnAngle_true_of_one_le (by linarith),
      turnAngle_true_of_one_le (by linarith), ← neg_add, cos_neg, ← two_mul, cos_two_pi]

theorem sin_twistAngle_of_two_le (ε : Bool) {σ : ℝ} (h : 2 ≤ σ) : sin (twistAngle ε σ) = 0 := by
  cases ε
  · rw [twistAngle, turnAngle_false_of_one_le (by linarith),
      turnAngle_false_of_one_le (by linarith), ← two_mul, sin_two_pi]
  · rw [twistAngle, turnAngle_true_of_one_le (by linarith),
      turnAngle_true_of_one_le (by linarith), ← neg_add, sin_neg, ← two_mul, sin_two_pi,
      neg_zero]

private theorem exp_twistAngle (ε : Bool) (σ : ℝ) :
    Complex.exp (turnAngle ε σ * Complex.I) * Complex.exp (turnAngle ε (σ - 1) * Complex.I) =
      Complex.exp ((twistAngle ε σ : ℝ) * Complex.I) := by
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  rfl

private theorem strand_twistWord_aux (ε : Bool) (σ : ℝ) :
    strand (twistWord ε) 0 σ =
        ((1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.exp ((twistAngle ε σ : ℝ) * Complex.I) ∧
      strand (twistWord ε) 1 σ =
        ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((twistAngle ε σ : ℝ) * Complex.I) ∧
      strand (twistWord ε) 2 σ = 2 := by
  have s0 : BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) 0 = 1 := by decide
  have s1 : BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) 1 = 0 := by decide
  have s2 : BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) 2 = 2 := by decide
  have hl : ∀ τ : ℝ, halfTurn ((0 : Fin (3 - 1)), ε) (0 : Fin 3) τ =
      1 / 2 - 1 / 2 * Complex.exp (turnAngle ε τ * Complex.I) := by
    intro τ
    rw [halfTurn_left _ (by rfl)]
    simp
  have hr : ∀ τ : ℝ, halfTurn ((0 : Fin (3 - 1)), ε) (1 : Fin 3) τ =
      1 / 2 + 1 / 2 * Complex.exp (turnAngle ε τ * Complex.I) := by
    intro τ
    rw [halfTurn_right _ (by rfl)]
    simp
  have ho : ∀ τ : ℝ, halfTurn ((0 : Fin (3 - 1)), ε) (2 : Fin 3) τ = 2 := by
    intro τ
    rw [halfTurn_other _ (by simp) (by simp)]
    rfl
  have e : ∀ (k : Fin 3) (τ : ℝ), strand (twistWord ε) k τ = halfTurn ((0 : Fin (3 - 1)), ε) k τ +
      (halfTurn ((0 : Fin (3 - 1)), ε) (BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) k) (τ - 1) -
        ((BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) k).val : ℂ)) := by
    intro k τ
    rw [twistWord, strand_cons_eq_add, strand_cons_eq_add, strand_nil, sub_self, add_zero]
  have c0 : (((0 : Fin 3).val : ℕ) : ℂ) = 0 := by simp
  have c1 : (((1 : Fin 3).val : ℕ) : ℂ) = 1 := by simp
  rw [← exp_twistAngle]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, s0, hl, hr, c1]
    rcases le_total σ 1 with h | h
    · rw [exp_turnAngle_of_nonpos ε (sub_nonpos.2 h)]
      push_cast
      ring
    · rw [exp_turnAngle_of_one_le ε h]
      push_cast
      ring
  · rw [e, s1, hr, hl, c0]
    rcases le_total σ 1 with h | h
    · rw [exp_turnAngle_of_nonpos ε (sub_nonpos.2 h)]
      push_cast
      ring
    · rw [exp_turnAngle_of_one_le ε h]
      push_cast
      ring
  · rw [e, s2, ho, ho]
    simp

/-- During a full twist the strand `0` and the strand `1` stay opposite to each other on the
circle of radius `1 / 2` about `1 / 2`, at the angle `twistAngle ε σ`, and the strand `2` does
not move. -/
theorem strand_twistWord (ε : Bool) (σ : ℝ) :
    (strand (twistWord ε) 0 σ).re = 1 / 2 + -1 / 2 * cos (twistAngle ε σ) ∧
      (strand (twistWord ε) 0 σ).im = -1 / 2 * sin (twistAngle ε σ) ∧
      (strand (twistWord ε) 1 σ).re = 1 / 2 + 1 / 2 * cos (twistAngle ε σ) ∧
      (strand (twistWord ε) 1 σ).im = 1 / 2 * sin (twistAngle ε σ) ∧
      strand (twistWord ε) 2 σ = 2 := by
  obtain ⟨t0, t1, t2⟩ := strand_twistWord_aux ε σ
  refine ⟨?_, ?_, ?_, ?_, t2⟩
  · rw [t0, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  · rw [t0, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, zero_add]
  · rw [t1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  · rw [t1, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, zero_add]

/-- **Untwisting below a word.** The serpentine closure of a pure word `w` on three strands
followed by a full twist of the first two strands, which are joined below the box, is isotopic to
a knot `K'` that meets the box exactly in the geometric braid of `w`, lies in the plane of
vanishing second coordinate outside the box, and has the same parameters as the closure wherever
the closure is outside the box or at the height of its top or of its bottom: the arc below the
box is turned once about the vertical line between the two strands. -/
theorem exists_isotopic_serpentine_append_twistWord (w : List (Fin (3 - 1) × Bool)) (ε : Bool)
    (hw : strandPerm w = 1) (hw' : strandPerm (w ++ twistWord ε) = 1) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (serpentine (w ++ twistWord ε) hw').IsotopicB K' ∧
      K'.carrier ∩ braidBox 3 = geometricBraid w ∧
      (∀ p ∈ K'.carrier, p ∉ braidBox 3 → p 1 = 0) ∧
      (∀ t, curve (w ++ twistWord ε) t ∉ braidBox 3 → K' 0 t = curve (w ++ twistWord ε) t) ∧
      ∀ t, height (sin t) = 0 ∨ height (sin t) = 1 → K' 0 t = curve (w ++ twistWord ε) t := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = w.length := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ Nat.cast_nonneg _
  have hlen : ((w ++ twistWord ε).length : ℝ) = L + 2 := by
    rw [List.length_append, twistWord, hL]
    push_cast
    simp
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, A = fun z => twistAngle ε ((L + 2) * (1 - z) - L) := ⟨_, rfl⟩
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = fun ρ => cutoff (ρ + 7 / 16) := ⟨_, rfl⟩
  have hA : ContDiff ℝ ∞ A := by
    rw [hAdef]
    exact (contDiff_twistAngle ε).comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const)
  have hχ : ContDiff ℝ ∞ χ := by
    rw [hχdef]
    exact contDiff_cutoff.comp (contDiff_id.add contDiff_const)
  have hAapp : ∀ z, A z = twistAngle ε ((L + 2) * (1 - z) - L) := fun z => by rw [hAdef]
  have hA0 : ∀ z, (L + 2) * (1 - z) ≤ L → A z = 0 := fun z hz => by
    rw [hAapp]
    exact twistAngle_of_nonpos ε (by linarith)
  have hA2 : ∀ z, z ≤ 0 → cos (A z) = 1 ∧ sin (A z) = 0 := fun z hz => by
    have h2 : 2 ≤ (L + 2) * (1 - z) - L := by nlinarith
    rw [hAapp]
    exact ⟨cos_twistAngle_of_two_le ε h2, sin_twistAngle_of_two_le ε h2⟩
  have hχ1 : ∀ ρ, ρ ≤ 9 / 16 → χ ρ = 1 := fun ρ h => by
    rw [hχdef]
    exact cutoff_of_le_one (by linarith)
  have hχ0 : ∀ ρ, 25 / 16 ≤ ρ → χ ρ = 0 := fun ρ h => by
    rw [hχdef]
    exact cutoff_of_two_le (by linarith)
  -- points that the twist does not move
  have hfix : ∀ a b h : ℝ, (A h = 0 ∨ 25 / 16 ≤ (a - 1 / 2) ^ 2 + b ^ 2 ∨
      ((a - 1 / 2) ^ 2 + b ^ 2 ≤ 9 / 16 ∧ h ≤ 0)) →
      twistMap (1 / 2) A χ !₂[a, b, h] = !₂[a, b, h] := by
    intro a b h hcase
    apply twistMap_mk_of_cos_sin
    · rcases hcase with h0 | h0 | ⟨h0, h1⟩
      · rw [h0, zero_mul, cos_zero]
      · rw [hχ0 _ h0, mul_zero, cos_zero]
      · rw [hχ1 _ h0, mul_one, (hA2 h h1).1]
    · rcases hcase with h0 | h0 | ⟨h0, h1⟩
      · rw [h0, zero_mul, sin_zero]
      · rw [hχ0 _ h0, mul_zero, sin_zero]
      · rw [hχ1 _ h0, mul_one, (hA2 h h1).2]
  -- points of the two twisted strands
  have hcirc : ∀ q h : ℝ, q ^ 2 = 1 / 4 →
      twistMap (1 / 2) A χ !₂[1 / 2 + q * cos (A h), q * sin (A h), h] = !₂[1 / 2 + q, 0, h] := by
    intro q h hq
    have hρ : (1 / 2 + q * cos (A h) - 1 / 2) ^ 2 + (q * sin (A h)) ^ 2 = 1 / 4 := by
      linear_combination q ^ 2 * cos_sq_add_sin_sq (A h) + hq
    rw [twistMap_mk, hρ, hχ1 _ (by norm_num), mul_one]
    ext i
    fin_cases i
    · show 1 / 2 + (1 / 2 + q * cos (A h) - 1 / 2) * cos (A h) + q * sin (A h) * sin (A h) =
        1 / 2 + q
      linear_combination q * cos_sq_add_sin_sq (A h)
    · show -(1 / 2 + q * cos (A h) - 1 / 2) * sin (A h) + q * sin (A h) * cos (A h) = 0
      ring
    · rfl
  obtain ⟨K₁, hiso₁, hK₁⟩ :=
    exists_isotopic_twistMap (serpentine (w ++ twistWord ε) hw') (1 / 2) hA hχ
  simp only [serpentine_apply] at hK₁
  -- the twisted knot, parameter by parameter
  have F1 : ∀ t, height (sin t) ≤ 0 ∨ 1 ≤ height (sin t) →
      K₁ 0 t = curve (w ++ twistWord ε) t := by
    intro t hout
    rw [hK₁ t, curve_of_height hw' hout]
    apply hfix
    rcases hout with h | h
    · rcases xi_le_one_or_two_le (cos_sq_add_sin_sq t) h with hx | hx
      · exact Or.inr (Or.inr ⟨by nlinarith [xi_nonneg (cos t)], h⟩)
      · exact Or.inr (Or.inl (by nlinarith))
    · exact Or.inl (hA0 _ (by nlinarith))
  have F3 : ∀ t, xi (cos t) = 3 → K₁ 0 t = curve (w ++ twistWord ε) t := by
    intro t hx
    rw [hK₁ t, curve_of_xi_eq_three _ hx]
    exact hfix _ _ _ (Or.inr (Or.inl (by norm_num)))
  have F2 : ∀ t, 0 ≤ height (sin t) → height (sin t) ≤ 1 → ∀ j : Fin 3, xi (cos t) = j.val →
      K₁ 0 t = !₂[(strand w j ((L + 2) * (1 - height (sin t)))).re,
        (strand w j ((L + 2) * (1 - height (sin t)))).im, height (sin t)] := by
    intro t h0 h1 j hx
    rw [hK₁ t, curve_of_xi_eq _ j hx, hlen]
    rcases le_total ((L + 2) * (1 - height (sin t))) L with hτ | hτ
    · rw [strand_append_of_le w _ j (hL ▸ hτ)]
      exact hfix _ _ _ (Or.inl (hA0 _ hτ))
    · rw [strand_append_of_ge w _ j (hL ▸ hτ), hw, Equiv.Perm.one_apply,
        strand_of_length_le w j (hL ▸ hτ), hw, Equiv.Perm.one_apply, ← hL]
      obtain ⟨r0, i0, r1, i1, t2⟩ := strand_twistWord ε ((L + 2) * (1 - height (sin t)) - L)
      rw [← hAapp] at r0 i0 r1 i1
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl
      · rw [r0, i0, hcirc (-1 / 2) _ (by norm_num)]
        ext i
        fin_cases i <;> simp
        norm_num
      · rw [r1, i1, hcirc (1 / 2) _ (by norm_num)]
        ext i
        fin_cases i <;> simp
        norm_num
      · rw [t2]
        have : twistMap (1 / 2) A χ !₂[(2 : ℂ).re, (2 : ℂ).im, height (sin t)] =
            !₂[(2 : ℂ).re, (2 : ℂ).im, height (sin t)] :=
          hfix _ _ _ (Or.inr (Or.inl (by norm_num)))
        rw [this]
        simp
  -- the family of braids that runs through the strands of `w` at varying speed
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ → Fin 3 → ℝ → ℂ,
      Γ = fun v k s => strand w k (((1 - v) * (L + 2) + v * L) * s) := ⟨_, rfl⟩
  have hΓ0 : ∀ k s, Γ 0 k s = strand w k ((L + 2) * s) := fun k s => by
    rw [hΓdef]
    simp
  have hspeed : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → L ≤ (1 - v) * (L + 2) + v * L := fun v h0 h1 => by
    nlinarith
  have hend : ∀ (k : Fin 3) (τ : ℝ), L ≤ τ → strand w k τ = (k.val : ℂ) := fun k τ hτ => by
    rw [strand_of_length_le w k (hL ▸ hτ), hw, Equiv.Perm.one_apply]
  have hmem₁ : ∀ t, K₁ 0 t ∈ K₁.carrier := fun t => Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩
  have hex₁ : ∀ p ∈ K₁.carrier, ∃ t, K₁ 0 t = p := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩
  have hz₁ : ∀ t, K₁ 0 t 2 = height (sin t) := fun t => by
    rw [hK₁ t, twistMap_apply_two, curve_apply_two]
  have G1 : K₁.carrier ∩ braidBox 3 = {p | ∃ (k : Fin 3) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} := by
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨hp, hbox⟩
      obtain ⟨t, rfl⟩ := hex₁ p hp
      have hz0 : 0 ≤ height (sin t) := by
        have := hbox.2.2.2.2.1
        rwa [hz₁ t] at this
      have hz1 : height (sin t) ≤ 1 := by
        have := hbox.2.2.2.2.2
        rwa [hz₁ t] at this
      rcases xi_cases' (cos_sq_add_sin_sq t) hz0 hz1 with ⟨j, hj⟩ | hj
      · refine ⟨j, 1 - height (sin t), by linarith, by linarith, ?_⟩
        rw [F2 t hz0 hz1 j hj, hΓ0, sub_sub_cancel]
      · rw [F3 t hj, curve_of_xi_eq_three _ hj, mem_braidBox_three] at hbox
        linarith [hbox.2.1]
    · rintro ⟨k, s, hs0, hs1, rfl⟩
      have ht : ∃ t, xi (cos t) = k.val ∧ height (sin t) = 1 - s := by
        fin_cases k
        · simpa using exists_strand_zero (z := 1 - s) (by linarith) (by linarith)
        · simpa using exists_strand_one (z := 1 - s) (by linarith) (by linarith)
        · simpa using exists_strand_two (z := 1 - s) (by linarith) (by linarith)
      obtain ⟨t, ht1, ht2⟩ := ht
      have hval : K₁ 0 t = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s] := by
        rw [F2 t (by linarith) (by linarith) k ht1, hΓ0, ht2, sub_sub_cancel]
      rw [hΓ0]
      rw [hΓ0] at hval
      exact ⟨Knot.Link.mem_carrier.2 ⟨0, t, hval⟩,
        strand_point_mem_braidBox w k _ (by linarith) (by linarith)⟩
  have G3 : ∀ t, curve (w ++ twistWord ε) t ∉ braidBox 3 →
      K₁ 0 t = curve (w ++ twistWord ε) t := by
    intro t hnot
    by_cases hout : height (sin t) ≤ 0 ∨ 1 ≤ height (sin t)
    · exact F1 t hout
    · rw [not_or, not_le, not_le] at hout
      rcases xi_cases' (cos_sq_add_sin_sq t) hout.1.le hout.2.le with ⟨j, hj⟩ | hj
      · refine absurd ?_ hnot
        rw [curve_of_xi_eq _ j hj]
        exact strand_point_mem_braidBox _ j _ hout.1.le hout.2.le
      · exact F3 t hj
  have G2 : ∀ p ∈ K₁.carrier, p ∉ braidBox 3 → p 1 = 0 := by
    intro p hp hnot
    obtain ⟨t, rfl⟩ := hex₁ p hp
    by_cases hout : height (sin t) ≤ 0 ∨ 1 ≤ height (sin t)
    · rw [F1 t hout, curve_of_height hw' hout]
      rfl
    · rw [not_or, not_le, not_le] at hout
      rcases xi_cases' (cos_sq_add_sin_sq t) hout.1.le hout.2.le with ⟨j, hj⟩ | hj
      · refine absurd ?_ hnot
        rw [F2 t hout.1.le hout.2.le j hj]
        exact strand_point_mem_braidBox w j _ hout.1.le hout.2.le
      · rw [F3 t hj, curve_of_xi_eq_three _ hj]
        rfl
  obtain ⟨K₂, hiso₂, hbox₂, hplane₂, hout₂, hfix₂⟩ :=
    exists_isotopic_of_braid_family_strand (w' := w) K₁ Γ
      (fun k => by
        rw [hΓdef]
        exact (contDiff_strand w k).comp
          ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul contDiff_const)).mul contDiff_snd))
      (fun v h0 h1 k s hs => by
        rw [hΓdef]
        exact strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos
          (hL0.trans (hspeed v h0 h1)) hs))
      (fun v h0 h1 k s hs => by
        rw [hΓ0, hΓdef]
        show strand w k (((1 - v) * (L + 2) + v * L) * s) = _
        rw [hend k _ (by nlinarith [hspeed v h0 h1]), hend k _ (by linarith)])
      (fun v _ _ s => by
        rw [hΓdef]
        exact strand_injective w _)
      (fun v _ _ k s => by
        rw [hΓdef]
        exact strand_re_mem w k _)
      G1 G2
      (fun k s => by
        rw [hΓdef, hL]
        simp)
  refine ⟨K₂, hiso₁.trans hiso₂, hbox₂, hplane₂, fun t ht => ?_, fun t ht => ?_⟩
  · have e := G3 t ht
    rw [hout₂ t (by rw [e]; exact ht), e]
  · have e : K₁ 0 t = curve (w ++ twistWord ε) t :=
      F1 t (ht.elim (fun h => Or.inl h.le) (fun h => Or.inr h.ge))
    rw [hfix₂ t (by rw [hz₁ t]; exact ht), e]

/-! ### A closure that leaves the plane of the picture -/

/-- The planar serpentine with its way back pushed out of the plane of the picture: the vertical
segment over the point `3`, between the heights `0` and `1`, is replaced by an arc through the
point `(3, 1, 1 / 2)`. -/
def pushedCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[xi (cos t), bump (xi (cos t) - 3) * bump (height (sin t) - 1 / 2), height (sin t)]

/-- Where the horizontal profile is at most `5 / 2`, the pushed serpentine is the planar one. -/
theorem pushedCurve_of_le {t : ℝ} (h : xi (cos t) ≤ 5 / 2) : pushedCurve t = curve [] t := by
  rw [curve_nil, pushedCurve, bump_of_le (by linarith), zero_mul]

/-- Where the pushed serpentine or the planar serpentine is in the box of the braids on three
strands, the two are at the same point. -/
theorem pushedCurve_eq_of_mem {t : ℝ}
    (h : pushedCurve t ∈ braidBox 3 ∨ curve [] t ∈ braidBox 3) : pushedCurve t = curve [] t := by
  refine pushedCurve_of_le ?_
  rcases h with h | h
  · exact (mem_braidBox_three.1 h).2.1
  · rw [curve_nil] at h
    exact (mem_braidBox_three.1 h).2.1

theorem contDiff_pushedCurve : ContDiff ℝ ∞ pushedCurve := by
  have hx : ContDiff ℝ ∞ fun t : ℝ => xi (cos t) := contDiff_xi.comp contDiff_cos
  have hz : ContDiff ℝ ∞ fun t : ℝ => height (sin t) := contDiff_height.comp contDiff_sin
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hx
  · exact (contDiff_bump.comp (hx.sub contDiff_const)).mul
      (contDiff_bump.comp (hz.sub contDiff_const))
  · exact hz

theorem periodic_pushedCurve : Function.Periodic pushedCurve (2 * π) := by
  intro t
  simp only [pushedCurve, cos_add_two_pi, sin_add_two_pi]

/-- The pushed serpentine is injective modulo its period. -/
theorem pushedCurve_injective {t t' : ℝ} (h : pushedCurve t = pushedCurve t') :
    ∃ k : ℤ, t - t' = k * (2 * π) := by
  have hx : xi (cos t) = xi (cos t') := congrFun (congrArg WithLp.ofLp h) 0
  have hz : height (sin t) = height (sin t') := congrFun (congrArg WithLp.ofLp h) 2
  obtain ⟨e1, e2⟩ := planar_injective (cos_sq_add_sin_sq t) (cos_sq_add_sin_sq t') hx hz
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e1 e2

/-- The velocity of the pushed serpentine vanishes nowhere. -/
theorem deriv_pushedCurve_ne_zero (t : ℝ) : deriv pushedCurve t ≠ 0 := by
  have hdiff : DifferentiableAt ℝ pushedCurve t :=
    contDiff_pushedCurve.differentiable (by simp) t
  have hco := Knot.hasDerivAt_euclidean_iff.1 hdiff.hasDerivAt
  have h2 : deriv pushedCurve t 2 =
      (-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t := by
    have h' : HasDerivAt (fun u => height (sin u))
        ((-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t) t :=
      (hasDerivAt_height (sin t)).comp t (hasDerivAt_sin t)
    exact (hco 2).unique h'
  intro h0
  have hz : (-9 + 36 * sin t ^ 2 + 20 * sin t ^ 3 - 20 * sin t ^ 4) * cos t = 0 := by
    rw [← h2, h0]
    rfl
  have h1 : deriv (fun u => xi (cos u)) t = deriv pushedCurve t 0 := (hco 0).deriv
  refine deriv_xi_cos_ne_zero hz ?_
  rw [h1, h0]
  rfl

/-- The pushed serpentine: the serpentine closure of the empty word on three strands, with its way
back around the three strands pushed out of the plane of the picture. -/
def pushed : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => pushedCurve) (fun _ => contDiff_pushedCurve)
    (fun _ => periodic_pushedCurve) (fun _ => deriv_pushedCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, pushedCurve_injective h⟩)

theorem pushed_apply (i : Fin 1) (t : ℝ) : pushed i t = pushedCurve t := rfl

/-- The pushed serpentine meets the box of the braids on three strands exactly in the trivial
braid. -/
theorem pushed_carrier_inter_braidBox :
    pushed.carrier ∩ braidBox 3 = geometricBraid ([] : List (Fin (3 - 1) × Bool)) := by
  rw [← serpentine_carrier_inter_braidBox [] strandPerm_nil]
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨hp, hbox⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    rw [pushed_apply] at hbox ⊢
    have e := pushedCurve_eq_of_mem (Or.inl hbox)
    rw [e] at hbox ⊢
    exact ⟨Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩, hbox⟩
  · rintro ⟨hp, hbox⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    rw [serpentine_apply] at hbox ⊢
    have e := pushedCurve_eq_of_mem (Or.inr hbox)
    rw [← e] at hbox ⊢
    exact ⟨Knot.Link.mem_carrier.2 ⟨0, t, rfl⟩, hbox⟩

/-- The pushed serpentine runs outside the box between two points of the box whenever the planar
serpentine does. -/
theorem pushed_runs {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ braidBox 3) (hb : b ∈ braidBox 3)
    (h : ∃ s t : ℝ, s < t ∧ serpentine [] strandPerm_nil 0 s = a ∧
      serpentine [] strandPerm_nil 0 t = b ∧
      ∀ u ∈ Set.Ioo s t, serpentine [] strandPerm_nil 0 u ∉ braidBox 3) :
    ∃ s t : ℝ, s < t ∧ pushed 0 s = a ∧ pushed 0 t = b ∧
      ∀ u ∈ Set.Ioo s t, pushed 0 u ∉ braidBox 3 := by
  obtain ⟨s, t, hst, hs, ht, hu⟩ := h
  rw [serpentine_apply] at hs ht
  refine ⟨s, t, hst, ?_, ?_, fun u hu' hmem => ?_⟩
  · rw [pushed_apply, pushedCurve_eq_of_mem (Or.inr (hs ▸ ha)), hs]
  · rw [pushed_apply, pushedCurve_eq_of_mem (Or.inr (ht ▸ hb)), ht]
  · rw [pushed_apply] at hmem
    have e := pushedCurve_eq_of_mem (Or.inl hmem)
    rw [e] at hmem
    exact hu u hu' hmem

/-- The pushed serpentine passes through the point `(3, 1, 1 / 2)`, which is not in the plane of
the picture. -/
theorem mem_pushed_carrier : !₂[(3 : ℝ), 1, 1 / 2] ∈ pushed.carrier := by
  obtain ⟨t, ht1, ht2⟩ := exists_strand_three (z := 1 / 2) (by norm_num) (by norm_num)
  refine Knot.Link.mem_carrier.2 ⟨0, t, ?_⟩
  rw [pushed_apply, pushedCurve, ht1, ht2, sub_self, sub_self, bump_zero, mul_one]

end Serpentine

/-! ### A non-trivial pure braid on three strands -/

namespace BraidGroup

open scoped commutatorElement

/-- The two elementary matrices `!![1, 1; 0, 1]` and `!![1, 0; -1, 1]` of `SL(2, ℤ)` satisfy the
braid relation, so they are the images of the two generators under a homomorphism from the braid
group on three strands. -/
theorem exists_hom_specialLinearGroup :
    ∃ φ : BraidGroup 3 →* Matrix.SpecialLinearGroup (Fin 2) ℤ,
      φ (σ (0 : Fin (3 - 1))) = ⟨!![1, 1; 0, 1], by decide⟩ ∧
        φ (σ (1 : Fin (3 - 1))) = ⟨!![1, 0; -1, 1], by decide⟩ := by
  let f : Fin (3 - 1) → Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ![⟨!![1, 1; 0, 1], by decide⟩, ⟨!![1, 0; -1, 1], by decide⟩]
  refine ⟨lift f ?_ ?_, ?_, ?_⟩
  · intro i j h
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j h
    have hi : i = 0 := by
      apply Fin.ext
      have := j.isLt
      simp only [Fin.val_zero]
      omega
    have hj : j = 1 := by
      apply Fin.ext
      have := j.isLt
      have h0 : i.val = 0 := by rw [hi]; rfl
      show j.val = 1
      omega
    subst hi hj
    decide
  · rw [lift_σ]; rfl
  · rw [lift_σ]; rfl

/-- The commutator of the full twists of the first two and of the last two of three strands is
not the trivial braid: its image in `SL(2, ℤ)` is not the unit matrix. -/
theorem commutator_σ_sq_ne_one :
    ⁅σ (0 : Fin (3 - 1)) ^ 2, σ (1 : Fin (3 - 1)) ^ 2⁆ ≠ (1 : BraidGroup 3) := by
  obtain ⟨φ, h0, h1⟩ := exists_hom_specialLinearGroup
  intro h
  have h2 := congrArg φ h
  rw [map_commutatorElement, map_pow, map_pow, h0, h1, map_one] at h2
  revert h2
  decide

end BraidGroup

end Braid
