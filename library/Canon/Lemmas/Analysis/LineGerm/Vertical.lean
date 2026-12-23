/-
A vertical contraction of the plane near the line `t = 0`, cut off in a collar.
-/
import Canon.Lemmas.Analysis.LineGerm.Bijective
import Canon.Lemmas.Analysis.LineGerm.Cutoff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Sign.Basic

/-!
# Vertical contractions cut off in a collar

For a smooth function `c` on the line with values in `(0, 1]` and a positive smooth width `ε`,
the map `LineGerm.vert c ε` of the plane `ℝ × ℝ` is the vertical contraction
`(s, t) ↦ (s, c s * t)` on the collar `|t| ≤ ε s / 2` of the line `t = 0` and the identity where
`ε s ≤ |t|`.  It moves every point along its vertical line, and it is a diffeomorphism of the
plane: on every vertical line it is increasing, because the cut-off function does not increase
with `|t|` and `c ≤ 1`; no bound on the width is needed.

## Main definitions and results

* `LineGerm.vert c ε`: the map.
* `LineGerm.vert_of_abs_le`, `LineGerm.vert_of_le_abs`: its values near the line and far from it.
* `LineGerm.sign_vert_snd`: it preserves the two half-planes and the line.
* `LineGerm.exists_homeomorph_vert`: it is a homeomorphism of the plane with smooth inverse.
-/

open scoped ContDiff Topology
open Set

namespace LineGerm

/-- The vertical contraction `(s, t) ↦ (s, c s * t)` of the plane, cut off outside the collar of
width `ε` around the line `t = 0`. -/
noncomputable def vert (c ε : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 * (1 - (1 - c p.1) * cutoff ε p))

variable {c ε : ℝ → ℝ}

/-- The cut-off vertical contraction is smooth. -/
theorem contDiff_vert (hc : ContDiff ℝ ∞ c) (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s) :
    ContDiff ℝ ∞ (vert c ε) :=
  contDiff_fst.prodMk (contDiff_snd.mul (contDiff_const.sub
    ((contDiff_const.sub (hc.comp contDiff_fst)).mul (contDiff_cutoff hε hpos))))

/-- Near the line the map is the vertical contraction. -/
theorem vert_of_abs_le (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : |p.2| ≤ ε p.1 / 2) :
    vert c ε p = (p.1, c p.1 * p.2) := by
  refine Prod.ext rfl ?_
  simp only [vert, cutoff_of_abs_le hpos h]
  ring

/-- Far from the line the map is the identity. -/
theorem vert_of_le_abs (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : ε p.1 ≤ |p.2|) :
    vert c ε p = p := by
  refine Prod.ext rfl ?_
  simp [vert, cutoff_of_le_abs hpos h]

/-- The factor of the vertical coordinate is at least `c`. -/
theorem le_vertFactor (hc1 : ∀ s, c s ≤ 1) (p : ℝ × ℝ) :
    c p.1 ≤ 1 - (1 - c p.1) * cutoff ε p := by
  nlinarith [cutoff_nonneg ε p, cutoff_le_one ε p, hc1 p.1]

/-- The factor of the vertical coordinate is at most `1`. -/
theorem vertFactor_le_one (hc1 : ∀ s, c s ≤ 1) (p : ℝ × ℝ) :
    1 - (1 - c p.1) * cutoff ε p ≤ 1 := by
  nlinarith [cutoff_nonneg ε p, hc1 p.1]

/-- The map preserves the sign of the vertical coordinate: it preserves the upper half-plane,
the lower half-plane and the line. -/
theorem sign_vert_snd (hc0 : ∀ s, 0 < c s) (hc1 : ∀ s, c s ≤ 1) (p : ℝ × ℝ) :
    SignType.sign (vert c ε p).2 = SignType.sign p.2 := by
  have h : 0 < 1 - (1 - c p.1) * cutoff ε p := (hc0 p.1).trans_le (le_vertFactor hc1 p)
  simp only [vert, sign_mul, sign_pos h, mul_one]

/-- The derivative of the map along a vertical line. -/
theorem hasDerivAt_vert_snd (hpos : ∀ s, 0 < ε s) (s t : ℝ) :
    HasDerivAt (fun t' => (vert c ε (s, t')).2)
      (1 - (1 - c s) * cutoff ε (s, t) - (1 - c s) * (t * cutoffSnd ε (s, t))) t := by
  have h1 := hasDerivAt_cutoff_snd hpos s t
  have h2 : HasDerivAt (fun t' => 1 - (1 - c s) * cutoff ε (s, t'))
      (-((1 - c s) * cutoffSnd ε (s, t))) t := by
    simpa using (h1.const_mul (1 - c s)).const_sub 1
  have h3 := (hasDerivAt_id' t).mul h2
  refine h3.congr_deriv ?_
  ring

/-- The derivative of the map along a vertical line is at least `c`. -/
theorem le_deriv_vert_snd (hpos : ∀ s, 0 < ε s) (hc1 : ∀ s, c s ≤ 1) (s t : ℝ) :
    c s ≤ 1 - (1 - c s) * cutoff ε (s, t) - (1 - c s) * (t * cutoffSnd ε (s, t)) := by
  have h1 := le_vertFactor (ε := ε) hc1 (s, t)
  have h2 := mul_cutoffSnd_nonpos hpos (s, t)
  have h3 : (1 - c s) * (t * cutoffSnd ε (s, t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hc1 s]) h2
  simp only at h1
  linarith

/-- The map moves no point by more than the width of the collar. -/
theorem abs_vert_snd_sub_le (hpos : ∀ s, 0 < ε s) (hc0 : ∀ s, 0 < c s) (hc1 : ∀ s, c s ≤ 1)
    (s t : ℝ) : |(vert c ε (s, t)).2 - t| ≤ ε s := by
  rcases le_or_gt (ε s) |t| with h | h
  · rw [vert_of_le_abs hpos (p := (s, t)) h]
    simpa using (hpos s).le
  · have h1 := le_vertFactor (ε := ε) hc1 (s, t)
    have h2 := vertFactor_le_one (ε := ε) hc1 (s, t)
    simp only at h1 h2
    have h3 : (vert c ε (s, t)).2 - t = -(t * ((1 - c s) * cutoff ε (s, t))) := by
      simp only [vert]
      ring
    rw [h3, abs_neg, abs_mul]
    have h4 : |(1 - c s) * cutoff ε (s, t)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [hc0 s]
    calc |t| * |(1 - c s) * cutoff ε (s, t)| ≤ |t| * 1 :=
          mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      _ ≤ ε s := by linarith

/-- The cut-off vertical contraction is a homeomorphism of the plane with smooth inverse. -/
theorem exists_homeomorph_vert (hc : ContDiff ℝ ∞ c) (hc0 : ∀ s, 0 < c s) (hc1 : ∀ s, c s ≤ 1)
    (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ⇑e = vert c ε ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  have hsm := contDiff_vert hc hε hpos
  have hv : Differentiable ℝ fun p : ℝ × ℝ => (vert c ε p).2 :=
    (contDiff_snd.comp hsm).differentiable (by simp)
  have hbij : Function.Bijective (vert c ε) := by
    refine bijective_vertical (v := fun p => (vert c ε p).2) fun s => ?_
    refine bijective_of_deriv_pos (C := ε s)
      (fun t => (hasDerivAt_vert_snd hpos s t).differentiableAt) (fun t => ?_)
      (fun t => abs_vert_snd_sub_le hpos hc0 hc1 s t)
    rw [(hasDerivAt_vert_snd hpos s t).deriv]
    exact (hc0 s).trans_le (le_deriv_vert_snd hpos hc1 s t)
  have hinj : ∀ p, Function.Injective (fderiv ℝ (vert c ε) p) := fun p =>
    injective_fderiv_vertical (v := fun p => (vert c ε p).2) hv
      (hasDerivAt_vert_snd hpos p.1 p.2)
      ((hc0 p.1).trans_le (le_deriv_vert_snd hpos hc1 p.1 p.2)).ne'
  obtain ⟨e, he, hes⟩ := exists_homeomorph_of_bijective hsm hbij hinj
  exact ⟨e, he, he ▸ hsm, hes⟩

end LineGerm
