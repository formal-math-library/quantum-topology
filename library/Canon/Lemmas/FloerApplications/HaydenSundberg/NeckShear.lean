/-
The shear that straightens the outer band at the neck.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.PlanarShear
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowStrands
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The shear of the outer band at the neck

The outer band at the neck runs from the strand `x = 200` at `y = 3265` to the strand `x = 500`
at `y = 3235`, and goes down between the two turns of the inner band, at the height zero there.
It is the image of a straight band under one shear of space.

## Main definitions

* `FarFloer.HaydenSundberg.smoothRamp`, `FarFloer.HaydenSundberg.neckLift`,
  `FarFloer.HaydenSundberg.neckHeight`,
  `FarFloer.HaydenSundberg.neckShear`.
* `FarFloer.HaydenSundberg.outerWindow`: the window of the straight band.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FarFloer.HaydenSundberg

/-- The identity of `[0, 1]`, continued by `0` and `1` and rounded within `1 / 200` of the ends. -/
def smoothRamp (u : ℝ) : ℝ :=
  (1 - Real.smoothTransition (200 * u - 199)) * (u * Real.smoothTransition (200 * u)) +
    Real.smoothTransition (200 * u - 199)

theorem contDiff_smoothRamp : ContDiff ℝ ∞ smoothRamp := by
  have h : ∀ a b : ℝ, ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (a * u - b) := fun a b =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h0 := h 200 0
  simp only [sub_zero] at h0
  exact ((contDiff_const.sub (h 200 199)).mul (contDiff_id.mul h0)).add (h 200 199)

theorem smoothRamp_of_nonpos {u : ℝ} (h : u ≤ 0) : smoothRamp u = 0 := by
  rw [smoothRamp, Real.smoothTransition.zero_of_nonpos (show 200 * u - 199 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 200 * u ≤ 0 by linarith)]
  ring

theorem smoothRamp_of_one_le {u : ℝ} (h : 1 ≤ u) : smoothRamp u = 1 := by
  rw [smoothRamp, Real.smoothTransition.one_of_one_le (show 1 ≤ 200 * u - 199 by linarith)]
  ring

theorem abs_smoothRamp_sub_le {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) :
    |smoothRamp u - u| ≤ 1 / 200 := by
  have a0 := Real.smoothTransition.nonneg (200 * u)
  have a1 := Real.smoothTransition.le_one (200 * u)
  have b0 := Real.smoothTransition.nonneg (200 * u - 199)
  have b1 := Real.smoothTransition.le_one (200 * u - 199)
  rcases le_or_gt u (1 / 200) with hu | hu
  · rw [smoothRamp, Real.smoothTransition.zero_of_nonpos (show 200 * u - 199 ≤ 0 by linarith),
      abs_le]
    constructor <;> nlinarith [h.1]
  rw [smoothRamp, Real.smoothTransition.one_of_one_le (show 1 ≤ 200 * u by linarith)]
  rcases le_or_gt u (199 / 200) with hu' | hu'
  · rw [Real.smoothTransition.zero_of_nonpos (show 200 * u - 199 ≤ 0 by linarith)]
    norm_num
  · rw [abs_le]
    constructor <;> nlinarith [h.2]

theorem smoothRamp_mem (u : ℝ) : smoothRamp u ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt u 0 with h0 | h0
  · rw [smoothRamp_of_nonpos h0]; norm_num
  rcases le_or_gt 1 u with h1 | h1
  · rw [smoothRamp_of_one_le h1]; norm_num
  have a0 := Real.smoothTransition.nonneg (200 * u)
  have a1 := Real.smoothTransition.le_one (200 * u)
  have b0 := Real.smoothTransition.nonneg (200 * u - 199)
  have b1 := Real.smoothTransition.le_one (200 * u - 199)
  have hp : 0 ≤ u * Real.smoothTransition (200 * u) := mul_nonneg h0.le a0
  have hq : u * Real.smoothTransition (200 * u) ≤ 1 := by nlinarith
  rw [smoothRamp]
  constructor <;> nlinarith

/-- How far the band is moved along the second axis: `15` up to `389`, `-15` from `401` on, and
linearly in between except near the two ends. -/
def neckLift (x : ℝ) : ℝ :=
  15 - 30 * smoothRamp ((x - 389) / 12)

theorem contDiff_neckLift : ContDiff ℝ ∞ neckLift :=
  contDiff_const.sub (contDiff_const.mul
    (contDiff_smoothRamp.comp ((contDiff_id.sub contDiff_const).div_const 12)))

theorem neckLift_of_le {x : ℝ} (h : x ≤ 389) : neckLift x = 15 := by
  rw [neckLift, smoothRamp_of_nonpos (by linarith), mul_zero, sub_zero]

theorem neckLift_of_ge {x : ℝ} (h : 401 ≤ x) : neckLift x = -15 := by
  rw [neckLift, smoothRamp_of_one_le (by linarith), mul_one]
  norm_num

theorem abs_neckLift_le (x : ℝ) : |neckLift x| ≤ 15 := by
  obtain ⟨h0, h1⟩ := smoothRamp_mem ((x - 389) / 12)
  rw [neckLift, abs_le]
  constructor <;> linarith

/-- In between the band is within `3 / 20` of the straight line. -/
theorem abs_neckLift_sub_le {x : ℝ} (h : x ∈ Icc (389 : ℝ) 401) :
    |neckLift x - (15 - 5 / 2 * (x - 389))| ≤ 3 / 20 := by
  have hb := abs_le.1 (abs_smoothRamp_sub_le (u := (x - 389) / 12)
    ⟨by linarith [h.1], by linarith [h.2]⟩)
  rw [neckLift, abs_le]
  constructor <;> linarith [hb.1, hb.2]

/-- The height of the band over a point: that of the left strand up to `370`, zero on
`[376, 414]`, that of the right strand from `420` on. -/
def neckHeight (q : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition ((q.1 - 370) / 6)) * (1 - (3310 - q.2) / 660) +
    Real.smoothTransition ((q.1 - 414) / 6) * (1 - (q.2 - 2990) / 550)

theorem contDiff_neckHeight : ContDiff ℝ ∞ neckHeight := by
  have h : ∀ a : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition ((q.1 - a) / 6) :=
    fun a => Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const 6)
  exact ((contDiff_const.sub (h 370)).mul
    (contDiff_const.sub ((contDiff_const.sub contDiff_snd).div_const 660))).add
    ((h 414).mul (contDiff_const.sub ((contDiff_snd.sub contDiff_const).div_const 550)))

theorem neckHeight_of_le {q : ℝ × ℝ} (h : q.1 ≤ 370) :
    neckHeight q = 1 - (3310 - q.2) / 660 := by
  rw [neckHeight, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem neckHeight_of_ge {q : ℝ × ℝ} (h : 420 ≤ q.1) :
    neckHeight q = 1 - (q.2 - 2990) / 550 := by
  rw [neckHeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem neckHeight_of_mem {q : ℝ × ℝ} (h : q.1 ∈ Icc (376 : ℝ) 414) : neckHeight q = 0 := by
  rw [neckHeight, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [h.2])]
  ring

/-- The shear of space that carries the straight band to the outer band at the neck. -/
def neckShear : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) :=
  planarShear contDiff_neckLift contDiff_neckHeight

theorem neckShear_apply (x : EuclideanSpace ℝ (Fin 3)) :
    neckShear x =
      !₂[x 0, x 1 + neckLift (x 0), x 2 + neckHeight (x 0, x 1 + neckLift (x 0))] :=
  rfl

theorem neckShear_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    neckShear.symm x = !₂[x 0, x 1 - neckLift (x 0), x 2 - neckHeight (x 0, x 1)] :=
  rfl

/-- The window of the straight band: centre `(350, 3250)`, half width `160`, unit of length
along the strands `1`. -/
def outerWindow : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[350 + 160 * v 0, 3250 + v 1]
  invFun w := !₂[(w 0 - 350) / 160, w 1 - 3250]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> (simp; try ring)
  linear :=
    { toFun := fun v => !₂[160 * v 0, v 1]
      invFun := fun w => !₂[w 0 / 160, w 1]
      map_add' := fun v w => by ext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun r v => by ext i; fin_cases i <;> (simp; try ring)
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun w => by ext i; fin_cases i <;> simp; ring }
  map_vadd' p v := by ext i; fin_cases i <;> simp <;> ring

theorem windowCoord_outerWindow (q : ℝ × ℝ) :
    windowCoord outerWindow q 0 = (q.1 - 350) / 160 ∧
      windowCoord outerWindow q 1 = q.2 - 3250 := by
  constructor <;> simp [windowCoord, outerWindow, AffineEquiv.symm]

/-- A point is over the window of the straight band. -/
theorem over_outerWindow_iff (q : ℝ × ℝ) :
    |windowCoord outerWindow q 0| ≤ 1 ∧ |windowCoord outerWindow q 1| ≤ 3 / 2 ↔
      q.1 ∈ Icc (190 : ℝ) 510 ∧ |q.2 - 3250| ≤ 3 / 2 := by
  obtain ⟨h0, h1⟩ := windowCoord_outerWindow q
  rw [h0, h1, abs_div, abs_of_pos (show (0 : ℝ) < 160 by norm_num),
    div_le_one (show (0 : ℝ) < 160 by norm_num), abs_le, mem_Icc]
  exact and_congr_left fun _ => ⟨fun h => ⟨by linarith, by linarith⟩,
    fun h => ⟨by linarith, by linarith⟩⟩

end FarFloer.HaydenSundberg

end
