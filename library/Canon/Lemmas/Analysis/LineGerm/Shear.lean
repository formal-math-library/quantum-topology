/-
A horizontal shear of the plane near the line `t = 0`, cut off in a collar.
-/
import Canon.Lemmas.Analysis.LineGerm.Bijective
import Canon.Lemmas.Analysis.LineGerm.Cutoff
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Horizontal shears cut off in a collar

For a smooth function `γ` on the line and a positive smooth width `ε`, the map
`LineGerm.shear γ ε` of the plane `ℝ × ℝ` is the shear `(s, t) ↦ (s - γ s * t, t)` on the collar
`|t| ≤ ε s / 2` of the line `t = 0` and the identity where `ε s ≤ |t|`.  It moves every point
along its horizontal line.  When the width and its derivative are small against `γ` and its
derivative, the map is increasing on every horizontal line, and it is a diffeomorphism of the
plane.

## Main definitions and results

* `LineGerm.shear γ ε`: the map.
* `LineGerm.shear_of_abs_le`, `LineGerm.shear_of_le_abs`: its values near the line and far from
  it.
* `LineGerm.exists_homeomorph_shear`: it is a homeomorphism of the plane with smooth inverse.
-/

open scoped ContDiff Topology
open Set

namespace LineGerm

/-- The shear `(s, t) ↦ (s - γ s * t, t)` of the plane, cut off outside the collar of width `ε`
around the line `t = 0`. -/
noncomputable def shear (γ ε : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - γ p.1 * p.2 * cutoff ε p, p.2)

variable {γ ε : ℝ → ℝ}

/-- The cut-off shear is smooth. -/
theorem contDiff_shear (hγ : ContDiff ℝ ∞ γ) (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s) :
    ContDiff ℝ ∞ (shear γ ε) :=
  (contDiff_fst.sub (((hγ.comp contDiff_fst).mul contDiff_snd).mul
    (contDiff_cutoff hε hpos))).prodMk contDiff_snd

/-- The cut-off shear moves every point along its horizontal line. -/
@[simp] theorem shear_snd (γ ε : ℝ → ℝ) (p : ℝ × ℝ) : (shear γ ε p).2 = p.2 :=
  rfl

/-- Near the line the map is the shear. -/
theorem shear_of_abs_le (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : |p.2| ≤ ε p.1 / 2) :
    shear γ ε p = (p.1 - γ p.1 * p.2, p.2) := by
  refine Prod.ext ?_ rfl
  simp [shear, cutoff_of_abs_le hpos h]

/-- Far from the line the map is the identity. -/
theorem shear_of_le_abs (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : ε p.1 ≤ |p.2|) :
    shear γ ε p = p := by
  refine Prod.ext ?_ rfl
  simp [shear, cutoff_of_le_abs hpos h]

/-- The derivative of the map along a horizontal line. -/
theorem hasDerivAt_shear_fst (hγ : ContDiff ℝ ∞ γ) (hε : ContDiff ℝ ∞ ε)
    (hpos : ∀ s, 0 < ε s) (s t : ℝ) :
    HasDerivAt (fun s' => (shear γ ε (s', t)).1)
      (1 - (deriv γ s * t * cutoff ε (s, t) + γ s * t * cutoffFst ε (s, t))) s := by
  have hγd : HasDerivAt γ (deriv γ s) s := ((hγ.differentiable (by simp)) s).hasDerivAt
  exact (hasDerivAt_id' s).sub ((hγd.mul_const t).mul (hasDerivAt_cutoff_fst hε hpos s t))

/-- The map moves no point by more than `1` when the width is small against `γ`. -/
theorem abs_shear_fst_sub_le (hpos : ∀ s, 0 < ε s) (h3 : ∀ s, ε s * |γ s| ≤ 1) (s t : ℝ) :
    |(shear γ ε (s, t)).1 - s| ≤ 1 := by
  rcases le_or_gt (ε s) |t| with h | h
  · rw [shear_of_le_abs hpos (p := (s, t)) h]
    simp
  · have h1 : (shear γ ε (s, t)).1 - s = -(γ s * t * cutoff ε (s, t)) := by
      simp only [shear]
      ring
    rw [h1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg ε (s, t))]
    have h2 : |γ s| * |t| ≤ 1 := by
      calc |γ s| * |t| ≤ |γ s| * ε s := mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
        _ = ε s * |γ s| := mul_comm _ _
        _ ≤ 1 := h3 s
    calc |γ s| * |t| * cutoff ε (s, t) ≤ 1 * 1 :=
          mul_le_mul h2 (cutoff_le_one ε (s, t)) (cutoff_nonneg ε (s, t)) zero_le_one
      _ = 1 := one_mul 1

/-- The derivative of the map along a horizontal line is at least `1 / 2` when the width and its
derivative are small against `γ` and its derivative. -/
theorem half_le_deriv_shear_fst (hpos : ∀ s, 0 < ε s) (h1 : ∀ s, ε s * |deriv γ s| ≤ 1 / 4)
    (h2 : ∀ s, 8 * |γ s| * |deriv ε s| ≤ 1 / 4) (s t : ℝ) :
    1 / 2 ≤ 1 - (deriv γ s * t * cutoff ε (s, t) + γ s * t * cutoffFst ε (s, t)) := by
  have ha : |deriv γ s * t * cutoff ε (s, t)| ≤ 1 / 4 := by
    rcases le_or_gt (ε s) |t| with h | h
    · rw [cutoff_of_le_abs hpos (p := (s, t)) h, mul_zero, abs_zero]
      norm_num
    · rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg ε (s, t))]
      have h3 : |deriv γ s| * |t| ≤ 1 / 4 := by
        calc |deriv γ s| * |t| ≤ |deriv γ s| * ε s :=
              mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
          _ = ε s * |deriv γ s| := mul_comm _ _
          _ ≤ 1 / 4 := h1 s
      calc |deriv γ s| * |t| * cutoff ε (s, t) ≤ 1 / 4 * 1 :=
            mul_le_mul h3 (cutoff_le_one ε (s, t)) (cutoff_nonneg ε (s, t)) (by norm_num)
        _ = 1 / 4 := mul_one _
  have hb : |γ s * t * cutoffFst ε (s, t)| ≤ 1 / 4 := by
    rcases le_or_gt (ε s) |t| with h | h
    · rw [cutoffFst_of_le_abs hpos (p := (s, t)) h, mul_zero, abs_zero]
      norm_num
    · rw [abs_mul, abs_mul]
      have h3 := abs_cutoffFst_le hpos (s, t)
      simp only at h3
      have hε0 := hpos s
      have h4 : |t| * |cutoffFst ε (s, t)| ≤ 8 * |deriv ε s| := by
        calc |t| * |cutoffFst ε (s, t)| ≤ ε s * (8 * |deriv ε s| / ε s) :=
              mul_le_mul h.le h3 (abs_nonneg _) hε0.le
          _ = 8 * |deriv ε s| := by field_simp
      calc |γ s| * |t| * |cutoffFst ε (s, t)| = |γ s| * (|t| * |cutoffFst ε (s, t)|) := by ring
        _ ≤ |γ s| * (8 * |deriv ε s|) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = 8 * |γ s| * |deriv ε s| := by ring
        _ ≤ 1 / 4 := h2 s
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  linarith [ha'.2, hb'.2]

/-- The cut-off shear is a homeomorphism of the plane with smooth inverse, when the width and its
derivative are small against `γ` and its derivative. -/
theorem exists_homeomorph_shear (hγ : ContDiff ℝ ∞ γ) (hε : ContDiff ℝ ∞ ε)
    (hpos : ∀ s, 0 < ε s) (h1 : ∀ s, ε s * |deriv γ s| ≤ 1 / 4)
    (h2 : ∀ s, 8 * |γ s| * |deriv ε s| ≤ 1 / 4) (h3 : ∀ s, ε s * |γ s| ≤ 1) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ⇑e = shear γ ε ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  have hsm := contDiff_shear hγ hε hpos
  have hu : Differentiable ℝ fun p : ℝ × ℝ => (shear γ ε p).1 :=
    (contDiff_fst.comp hsm).differentiable (by simp)
  have hd : ∀ s t : ℝ,
      0 < 1 - (deriv γ s * t * cutoff ε (s, t) + γ s * t * cutoffFst ε (s, t)) := fun s t =>
    lt_of_lt_of_le (by norm_num) (half_le_deriv_shear_fst hpos h1 h2 s t)
  have hbij : Function.Bijective (shear γ ε) := by
    refine bijective_horizontal (u := fun p => (shear γ ε p).1) fun t => ?_
    refine bijective_of_deriv_pos (C := 1)
      (fun s => (hasDerivAt_shear_fst hγ hε hpos s t).differentiableAt) (fun s => ?_)
      (fun s => abs_shear_fst_sub_le hpos h3 s t)
    rw [(hasDerivAt_shear_fst hγ hε hpos s t).deriv]
    exact hd s t
  have hinj : ∀ p, Function.Injective (fderiv ℝ (shear γ ε) p) := fun p =>
    injective_fderiv_horizontal (u := fun p => (shear γ ε p).1) hu
      (hasDerivAt_shear_fst hγ hε hpos p.1 p.2) (hd p.1 p.2).ne'
  obtain ⟨e, he, hes⟩ := exists_homeomorph_of_bijective hsm hbij hinj
  exact ⟨e, he, he ▸ hsm, hes⟩

end LineGerm
