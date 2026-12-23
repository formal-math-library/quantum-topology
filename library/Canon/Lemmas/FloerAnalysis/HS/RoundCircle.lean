/-
Circles with centres on the real axis.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Circles with real centres

The model of a handleslide uses only round circles with centres on the real axis.  Such a circle
is given by the ends `x`, `y` of its diameter on the axis; it is the zero set of
`roundForm x y z = |z|² - (x + y) re z + x y`, which is negative inside it.  Real translations and
inversions carry these forms to multiples of one another.

## Main results

* `FloerAnalysis.HS.roundForm_translate`, `FloerAnalysis.HS.roundForm_inversion`: the changes of
  coordinates.
* `FloerAnalysis.HS.discWithHoles_two_eq`: the standard pair of pants by three forms.
* `FloerAnalysis.HS.exists_roundForm_meet`: two interlaced circles meet in two conjugate points.
-/

noncomputable section

open Complex Set

namespace FloerAnalysis.HS

/-- The form that vanishes on the circle with diameter `[x, y]` and is negative inside. -/
def roundForm (x y : ℝ) (z : ℂ) : ℝ :=
  normSq z - (x + y) * z.re + x * y

/-- The form does not depend on the order of the ends of the diameter. -/
theorem roundForm_comm (x y : ℝ) (z : ℂ) : roundForm x y z = roundForm y x z := by
  unfold roundForm
  ring

/-- The form is the squared distance to the centre less the squared radius. -/
theorem roundForm_eq_norm (x y : ℝ) (z : ℂ) :
    roundForm x y z = ‖z - ((x + y) / 2 : ℝ)‖ ^ 2 - ((y - x) / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, roundForm]
  simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

/-- The form in the coordinates of the plane. -/
theorem roundForm_eq (x y : ℝ) (z : ℂ) :
    roundForm x y z = (z.re - x) * (z.re - y) + z.im ^ 2 := by
  simp only [roundForm, normSq_apply]
  ring

/-- The zero set of the form is the circle with diameter `[x, y]`. -/
theorem roundForm_eq_zero_iff {x y : ℝ} (h : x ≤ y) (z : ℂ) :
    roundForm x y z = 0 ↔ z ∈ Metric.sphere (((x + y) / 2 : ℝ) : ℂ) ((y - x) / 2) := by
  rw [roundForm_eq_norm, sub_eq_zero, mem_sphere_iff_norm]
  exact sq_eq_sq₀ (norm_nonneg _) (by linarith)

/-- A real affine change of coordinate. -/
theorem roundForm_translate (k l x y : ℝ) (hk : k ≠ 0) (w : ℂ) :
    roundForm x y (l + k * w) = k ^ 2 * roundForm ((x - l) / k) ((y - l) / k) w := by
  simp only [roundForm, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  field_simp
  ring

/-- A real inversion. -/
theorem roundForm_inversion (k l x y : ℝ) (hx : x ≠ l) (hy : y ≠ l) {w : ℂ}
    (hw : w ≠ 0) :
    roundForm x y (l + k / w) * normSq w =
      (x - l) * (y - l) * roundForm (k / (x - l)) (k / (y - l)) w := by
  have hn : normSq w ≠ 0 := (normSq_pos.2 hw).ne'
  have hx' := sub_ne_zero.2 hx
  have hy' := sub_ne_zero.2 hy
  have h1 : ((k : ℂ) / w).re = k * w.re / normSq w := by simp [div_re]
  have h2 : ((k : ℂ) / w).im = -(k * w.im) / normSq w := by simp [div_im]; ring
  rw [roundForm_eq, roundForm_eq]
  simp only [add_re, add_im, ofReal_re, ofReal_im, h1, h2]
  field_simp
  simp only [normSq_apply]
  ring

/-- The standard pair of pants is cut out by three forms. -/
theorem discWithHoles_two_eq (z : ℂ) :
    (‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖) ↔
      roundForm (-3) 3 z ≤ 0 ∧ 0 ≤ roundForm (-(1 / 4)) (1 / 4) z ∧
        0 ≤ roundForm (3 / 4) (5 / 4) z := by
  have h1 : roundForm (-3) 3 z = ‖z‖ ^ 2 - 3 ^ 2 := by rw [roundForm_eq_norm]; norm_num
  have h2 : roundForm (-(1 / 4)) (1 / 4) z = ‖z‖ ^ 2 - (1 / 4) ^ 2 := by
    rw [roundForm_eq_norm]; norm_num
  have h3 : roundForm (3 / 4) (5 / 4) z = ‖z - 1‖ ^ 2 - (1 / 4) ^ 2 := by
    rw [roundForm_eq_norm]; norm_num
  rw [h1, h2, h3, sub_nonpos, sub_nonneg, sub_nonneg, sq_le_sq₀ (norm_nonneg z) (by norm_num),
    sq_le_sq₀ (by norm_num) (norm_nonneg z), sq_le_sq₀ (by norm_num) (norm_nonneg (z - 1))]

/-- Two circles with interlaced diameters meet in exactly two conjugate points off the axis. -/
theorem exists_roundForm_meet {x y x' y' : ℝ} (h1 : x < x') (h2 : x' < y) (h3 : y < y') :
    ∃ u v : ℝ, 0 < v ∧ ∀ z : ℂ, roundForm x y z = 0 ∧ roundForm x' y' z = 0 ↔
      z = ⟨u, v⟩ ∨ z = ⟨u, -v⟩ := by
  have hs : 0 < x' + y' - (x + y) := by linarith
  set u := (x' * y' - x * y) / (x' + y' - (x + y)) with hu
  have hu1 : x' < u := by
    rw [hu, lt_div_iff₀ hs]
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  have hu2 : u < y := by
    rw [hu, div_lt_iff₀ hs]
    nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]
  have hpos : 0 < -((u - x) * (u - y)) := by
    nlinarith [mul_pos (sub_pos.2 (h1.trans hu1)) (sub_pos.2 hu2)]
  have key : (x' + y' - (x + y)) * u = x' * y' - x * y := mul_div_cancel₀ _ hs.ne'
  refine ⟨u, Real.sqrt (-((u - x) * (u - y))), Real.sqrt_pos.2 hpos, fun z => ?_⟩
  constructor
  · rintro ⟨hz, hz'⟩
    rw [roundForm_eq] at hz hz'
    have hre : z.re = u := mul_left_cancel₀ hs.ne' (by linear_combination hz - hz' - key)
    rw [hre] at hz
    have him : z.im ^ 2 = Real.sqrt (-((u - x) * (u - y))) ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 him).imp (fun h => Complex.ext hre h)
      fun h => Complex.ext hre h
  · rintro (rfl | rfl) <;> simp only [roundForm_eq, neg_sq, Real.sq_sqrt hpos.le] <;>
      refine ⟨by ring, ?_⟩ <;> linear_combination -key

end FloerAnalysis.HS
