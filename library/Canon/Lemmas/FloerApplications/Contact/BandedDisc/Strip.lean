/-
Strips across the bands of a disc with bands.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Strips across the bands

In the coordinates of a band the body is `|δ| ≤ halfWidth d t` for small heights `t`.  So a
rectangle crosses each band from edge to edge.

## Main definitions

* `FarFloer.Contact.BandedDisc.stripCoord`, `stripInv`: the rectangle in the band and its inverse.
-/

open Set Function Filter Complex
open scoped Topology ContDiff Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

/-- Half the width of the body in a band at the height `t`. -/
def halfWidth (d : ℕ) (t : ℝ) : ℝ := Real.arccos (-(t ^ 2 / 2)) / (2 * d)

/-- The rectangle that crosses a band. -/
def stripCoord (d : ℕ) (p : ℝ × ℝ) : ℂ := ⟨(2 * p.1 - 1) * halfWidth d (p.2 / 4), p.2 / 4⟩

/-- The coordinates of the rectangle. -/
def stripInv (d : ℕ) (z : ℂ) : ℝ × ℝ := ((z.re / halfWidth d z.im + 1) / 2, 4 * z.im)

variable {d : ℕ}

theorem neg_one_lt_neg_sq {t : ℝ} (ht : |t| < 1) : -1 < -(t ^ 2 / 2) := by
  nlinarith [sq_lt_one_iff_abs_lt_one t |>.2 ht]

/-- The half width is positive. -/
theorem halfWidth_pos (hd : 0 < d) (t : ℝ) : 0 < halfWidth d t :=
  div_pos (Real.arccos_pos.2 (by nlinarith [sq_nonneg t])) (by positivity)

/-- The half width stays inside the band. -/
theorem halfWidth_lt (hd : 0 < d) {t : ℝ} (ht : |t| < 1) : halfWidth d t < π / (2 * d) :=
  div_lt_div_of_pos_right (lt_of_le_of_ne (Real.arccos_le_pi _) fun h =>
    (neg_one_lt_neg_sq ht).not_ge (Real.arccos_eq_pi.1 h)) (by positivity)

/-- At height zero the half width is a quarter period. -/
theorem halfWidth_zero (d : ℕ) : halfWidth d 0 = π / (4 * d) := by
  simp [halfWidth]
  ring

/-- In a band the body is between the half widths. -/
theorem nonneg_bandProfile_iff (hd : 0 < d) {z : ℂ} (hre : |z.re| ≤ π / (2 * d))
    (him : |z.im| < 1) : 0 ≤ bandProfile d z ↔ |z.re| ≤ halfWidth d z.im := by
  have h2 : (0 : ℝ) < 2 * d := by positivity
  rw [halfWidth, le_div_iff₀ h2, bandProfile, ← Real.cos_abs, abs_mul, abs_of_pos h2,
    mul_comm |z.re|]
  have hy : -1 ≤ -(z.im ^ 2 / 2) := (neg_one_lt_neg_sq him).le
  have hy' : -(z.im ^ 2 / 2) ≤ 1 := by nlinarith [sq_nonneg z.im]
  conv_lhs => rw [show z.im ^ 2 / 2 = -Real.cos (Real.arccos (-(z.im ^ 2 / 2))) by
    rw [Real.cos_arccos hy hy', neg_neg], ← sub_eq_add_neg, sub_nonneg]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨by positivity, by
      have := mul_le_mul_of_nonneg_left hre h2.le
      rwa [mul_div_cancel₀ _ h2.ne'] at this⟩

/-- In a band the edge of the body is at the half widths. -/
theorem bandProfile_eq_zero_iff (hd : 0 < d) {z : ℂ} (hre : |z.re| ≤ π / (2 * d))
    (him : |z.im| < 1) : bandProfile d z = 0 ↔ |z.re| = halfWidth d z.im := by
  have h2 : (0 : ℝ) < 2 * d := by positivity
  rw [halfWidth, eq_div_iff h2.ne', bandProfile, ← Real.cos_abs, abs_mul, abs_of_pos h2,
    mul_comm |z.re|, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    rw [← h, Real.arccos_cos (by positivity) (by
      have := mul_le_mul_of_nonneg_left hre h2.le
      rwa [mul_div_cancel₀ _ h2.ne'] at this)]
  · intro h
    rw [h, Real.cos_arccos (neg_one_lt_neg_sq him).le (by nlinarith [sq_nonneg z.im])]

/-- The edge of the body in a band is regular. -/
theorem fderiv_bandProfile_ne_zero (hd : 0 < d) {z : ℂ} (him : |z.im| < 1)
    (h0 : bandProfile d z = 0) :
    fderiv ℝ (bandProfile d) z ≠ 0 := by
  intro hzero
  have hs : Real.sin (2 * d * z.re) ≠ 0 := fun hs => by
    have hc := Real.sin_sq_add_cos_sq (2 * d * z.re)
    rw [hs] at hc
    have h1 := sq_lt_one_iff_abs_lt_one z.im |>.2 him
    rw [bandProfile] at h0
    nlinarith
  have h1 : HasFDerivAt (bandProfile d)
      ((-Real.sin (2 * d * z.re)) • ((2 * d : ℝ) • reCLM) + ((1 / 2 : ℝ) * (2 * z.im)) • imCLM)
      z := by
    refine (((reCLM.hasFDerivAt (x := z)).const_mul (2 * d : ℝ)).cos.add
      (((imCLM.hasFDerivAt (x := z)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun w => by simp [bandProfile]; ring)
    ext v
    simp
    ring
  have h2 := congrArg (fun T : ℂ →L[ℝ] ℝ => T 1) (h1.fderiv.symm.trans hzero)
  simp at h2
  rcases h2 with h | h
  exacts [hs h, hd.ne' h]

/-- The imaginary part of the crossing rectangle. -/
theorem stripCoord_im (d : ℕ) (p : ℝ × ℝ) : (stripCoord d p).im = p.2 / 4 := rfl

/-- The real part of the crossing rectangle. -/
theorem abs_stripCoord_re (hd : 0 < d) (p : ℝ × ℝ) :
    |(stripCoord d p).re| = |2 * p.1 - 1| * halfWidth d (p.2 / 4) := by
  rw [show (stripCoord d p).re = (2 * p.1 - 1) * halfWidth d (p.2 / 4) from rfl, abs_mul,
    abs_of_pos (halfWidth_pos hd _)]

/-- The crossing rectangle lies in the band. -/
theorem stripCoord_mem (hd : 0 < d) {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) (hp' : |p.2| < 2) :
    stripCoord d p ∈ band d ∧ |(stripCoord d p).im| < 1 / 2 ∧
      0 ≤ bandProfile d (stripCoord d p) ∧
      (bandProfile d (stripCoord d p) = 0 ↔ p.1 = 0 ∨ p.1 = 1) := by
  have him : |(stripCoord d p).im| < 1 / 2 := by
    rw [stripCoord_im, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have him' : |(stripCoord d p).im| < 1 := him.trans (by norm_num)
  have hle : |(stripCoord d p).re| ≤ halfWidth d (stripCoord d p).im := by
    rw [abs_stripCoord_re hd, stripCoord_im]
    exact mul_le_of_le_one_left (halfWidth_pos hd _).le
      (abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  have hlt := hle.trans_lt (halfWidth_lt hd him')
  refine ⟨⟨hlt, him'⟩, him, (nonneg_bandProfile_iff hd hlt.le him').2 hle, ?_⟩
  rw [bandProfile_eq_zero_iff hd hlt.le him', abs_stripCoord_re hd, stripCoord_im,
    mul_eq_right₀ (halfWidth_pos hd _).ne', abs_eq zero_le_one]
  constructor <;> rintro (h | h)
  exacts [Or.inr (by linarith), Or.inl (by linarith), Or.inr (by linarith), Or.inl (by linarith)]

/-- The rectangle coordinates invert the crossing rectangle. -/
theorem stripInv_stripCoord (hd : 0 < d) (p : ℝ × ℝ) : stripInv d (stripCoord d p) = p := by
  refine Prod.ext ?_ ?_
  · show ((2 * p.1 - 1) * halfWidth d (p.2 / 4) / halfWidth d (p.2 / 4) + 1) / 2 = p.1
    rw [mul_div_cancel_right₀ _ (halfWidth_pos hd _).ne']
    ring
  · show 4 * (p.2 / 4) = p.2
    ring

/-- A point of the body in a band at a small height is in the crossing rectangle. -/
theorem stripInv_mem (hd : 0 < d) {z : ℂ} (hre : |z.re| ≤ π / (2 * d)) (him : |z.im| < 1 / 2)
    (h0 : 0 ≤ bandProfile d z) :
    (stripInv d z).1 ∈ Icc (0 : ℝ) 1 ∧ |(stripInv d z).2| < 2 ∧
      stripCoord d (stripInv d z) = z := by
  have h := (nonneg_bandProfile_iff hd hre (him.trans (by norm_num))).1 h0
  have hw := halfWidth_pos hd z.im
  have h1 := abs_le.1 (show |z.re / halfWidth d z.im| ≤ 1 by
    rwa [abs_div, abs_of_pos hw, div_le_one hw])
  refine ⟨⟨?_, ?_⟩, ?_, Complex.ext ?_ ?_⟩
  · show 0 ≤ (z.re / halfWidth d z.im + 1) / 2
    linarith [h1.1]
  · show (z.re / halfWidth d z.im + 1) / 2 ≤ 1
    linarith [h1.2]
  · show |4 * z.im| < 2
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  · show (2 * ((z.re / halfWidth d z.im + 1) / 2) - 1) * halfWidth d (4 * z.im / 4) = z.re
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    field_simp
    ring
  · show 4 * z.im / 4 = z.im
    ring

/-- The half width is smooth. -/
theorem contDiffAt_halfWidth (d : ℕ) {t : ℝ} (ht : |t| < 1) :
    ContDiffAt ℝ ∞ (halfWidth d) t :=
  (ContDiffAt.comp t (g := Real.arccos) (f := fun t : ℝ => -(t ^ 2 / 2))
    (Real.contDiffAt_arccos (neg_one_lt_neg_sq ht).ne' (by nlinarith [sq_nonneg t]))
    (((contDiffAt_id (𝕜 := ℝ) (x := t)).pow 2).div_const 2).neg).div_const _

/-- The crossing rectangle is smooth. -/
theorem contDiffAt_stripCoord (d : ℕ) {p : ℝ × ℝ} (hp : |p.2| < 4) :
    ContDiffAt ℝ ∞ (stripCoord d) p := by
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => halfWidth d (q.2 / 4)) p :=
    (contDiffAt_halfWidth d
      (by rw [abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)]; linarith)).comp p
        (contDiffAt_snd.div_const 4)
  exact (equivRealProdCLM.symm.contDiff.contDiffAt (x := _)).comp p
    ((((contDiffAt_fst.const_smul (2 : ℝ)).sub (contDiffAt_const (c := (1 : ℝ)))).mul hw).prodMk
      (contDiffAt_snd.div_const 4))

/-- The rectangle coordinates are smooth. -/
theorem contDiffAt_stripInv (hd : 0 < d) {z : ℂ} (hz : |z.im| < 1) :
    ContDiffAt ℝ ∞ (stripInv d) z :=
  (((reCLM.contDiff.contDiffAt.div ((contDiffAt_halfWidth d hz).comp z imCLM.contDiff.contDiffAt)
    (halfWidth_pos hd _).ne').add contDiffAt_const).div_const 2).prodMk
      (contDiffAt_const.mul imCLM.contDiff.contDiffAt)

end FarFloer.Contact.BandedDisc
