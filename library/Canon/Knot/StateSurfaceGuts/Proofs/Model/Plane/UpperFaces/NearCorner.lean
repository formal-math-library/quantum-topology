/-
The levels next to the near corners of the bands.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces.Corner
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LevelPlace

/-!
# The levels next to the near corners

A level leaves the band next to a state circle on the outer side of its leaf, so just inside the
near corner `p = σ`, `t = σ * 3 / 2` of a strip it sees the corner `(σ, σ)` of the band.

## Main results

* `SkeinStructure.Guts.BoxLeaf.eventually_sideCorner_levelPoint`
-/

open Real Set Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

variable {h : ℝ → ℝ} {r c s p t l : ℝ}

/-- The radius and the angle of a point given by them. -/
theorem sectionCoord_sectionPoint (hh : IsHeight h c) (p : ℝ) {ρ α : ℝ} (hρ : 0 < ρ)
    (hα : α ∈ Ioo 0 (2 * π)) :
    ‖sectionCoord h (sectionPoint (h p) p ρ α)‖ = ρ ∧
      sectionAngle h (sectionPoint (h p) p ρ α) = α ∧
      (sectionCoord h (sectionPoint (h p) p ρ α)).im = ρ * sin α := by
  have e : sectionCoord h (sectionPoint (h p) p ρ α) =
      (ρ : ℂ) * (Complex.cos α + Complex.sin α * Complex.I) := by
    rw [sectionCoord, show (sectionPoint (h p) p ρ α).1 = p from rfl,
      div_eq_iff (hh.mk_ne_zero p)]
    refine Complex.ext ?_ ?_ <;>
      simp [sectionPoint, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  · have en : -sectionCoord h (sectionPoint (h p) p ρ α) =
        (ρ : ℂ) * (Complex.cos ((α - π : ℝ) : ℂ) + Complex.sin ((α - π : ℝ) : ℂ) * Complex.I) := by
      rw [e, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, cos_sub_pi, sin_sub_pi]
      push_cast
      ring
    rw [sectionAngle, en, Complex.arg_mul_cos_add_sin_mul_I hρ
      ⟨by linarith [hα.1], by linarith [hα.2]⟩]
    ring
  · rw [e, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Complex.mul_im, Complex.sin_ofReal_re]

/-- Beside the tube, the straight part of a leaf on the outer side of the middle one is on that
side. -/
theorem sideGap_point (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-width) width) (hl : l ∈ Ioc (0 : ℝ) 1) :
    (c ≤ p → 0 < t → 0 < sideGap h r c (point h r c p t l)) ∧
      (p ≤ -c → t < 0 → sideGap h r c (point h r c p t l) < 0) := by
  have hw0 : (0 : ℝ) ∈ Icc (-width) width := by norm_num [width]
  obtain ⟨⟨hρ, hρ'⟩, hα⟩ := bend_mem (h p) hr.2 hp ht hl c
  rw [point_of_le_one hl.2, bend]
  set ρ := (1 - l) * innerRadius r (innerParam c p t) + l * outer with hρdef
  set α := (1 - l) * innerAngle (innerParam c p t) + l * outerAngle (h p) p t with hαdef
  obtain ⟨en, ea, -⟩ := sectionCoord_sectionPoint hh p (hr.1.trans hρ) hα
  obtain ⟨ht1, ht2⟩ := tilt_mem hp hw0
  rw [sideGap, show (sectionPoint (h p) p ρ α).1 = p from rfl, en, ea, midAngle,
    max_eq_right hρ', mul_div_cancel_left₀ _ (by norm_num [outer]), arcsin_sin ht1.le ht2.le,
    ← outerAngle]
  set R₀ := innerRadius r (innerParam c p 0) with hR₀
  obtain ⟨hR1, hR2⟩ := innerRadius_mem hr.2 (innerParam c p t)
  have hR₀2 := (innerRadius_mem hr.2 (innerParam c p 0)).2
  rw [← hR₀] at hR₀2
  have key : R₀ < innerRadius r (innerParam c p t) → l ≤ midWeight r c p ρ := fun hlt => by
    refine le_max_of_le_right (le_min hl.2 ?_)
    rw [← hR₀, le_div_iff₀ (by linarith), hρdef]
    nlinarith [mul_nonneg (sub_nonneg.2 hl.2) (sub_nonneg.2 hlt.le)]
  obtain ⟨w0, w1⟩ := midWeight_mem (r := r) (c := c) (p := p) ρ
  obtain ⟨o1, o2⟩ := outerAngle_mem (h p) hp hw0
  constructor
  · intro hp0 ht0
    have e0 : 2 * π ≤ innerParam c p 0 := le_innerParam hh.pos hp0 hw0
    have et : 2 * π ≤ innerParam c p t := le_innerParam hh.pos hp0 ht
    have hk := key (innerRadius_lt hr.2 (by
      rw [excess_of_ge e0, excess_of_ge et]
      linarith [innerParam_lt c p ht0]))
    rw [innerAngle_of_ge e0, hαdef, innerAngle_of_ge et]
    nlinarith [mul_pos hl.1 (sub_pos.2 (outerAngle_lt (h p) p ht0)),
      mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 o2.le)]
  · intro hp0 ht0
    have e0 : innerParam c p 0 ≤ 0 := innerParam_nonpos hh.pos hp0 hw0
    have et : innerParam c p t ≤ 0 := innerParam_nonpos hh.pos hp0 ht
    have hk := key (innerRadius_lt hr.2 (by
      rw [excess_of_nonpos e0, excess_of_nonpos et]
      linarith [innerParam_lt c p ht0]))
    rw [innerAngle_of_nonpos e0, hαdef, innerAngle_of_nonpos et]
    nlinarith [mul_pos hl.1 (sub_pos.2 (outerAngle_lt (h p) p ht0)),
      mul_nonneg (sub_nonneg.2 hk) o1.le]

/-- The way into a strip at its near corner on the side `σ`. -/
def nearPath (σ e : ℝ) : ℝ × ℝ :=
  (σ * (1 - e), σ * (3 / 2 + e))

/-- Just inside the near corner a level sees the corner `(σ, σ)`. -/
theorem eventually_sideCorner_levelPoint (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer)
    (hc : c ≤ 1 / 4) (hs : s ∈ Ioo (-1 : ℝ) 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      sideCorner h r c (levelPoint h r c s (nearPath σ e).1 (nearPath σ e).2) =
        (decide (0 < σ), decide (0 < σ)) := by
  classical
  have hlim : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 / 8 ∧ 0 < e :=
    ((eventually_lt_nhds (show (0 : ℝ) < 1 / 8 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨hsw1, hsw2⟩ : 0 < 2 + s ∧ 2 + s ≤ width := by
    simp only [width]
    constructor <;> linarith [hs.1, hs.2]
  filter_upwards [hlim] with e ⟨he1, he0⟩
  have habs : |σ * (3 / 2 + e)| = 3 / 2 + e := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 / 2 + e by linarith)]
    rcases hσ with rfl | rfl <;> simp
  rw [nearPath, levelPoint_of_le (by rw [habs]; linarith),
    leafParam_of_le (by rw [habs]; linarith), habs,
    show 4 * (3 / 2 + e - 3 / 2) = 4 * e by ring]
  have hl : 4 * e ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hout : ∀ {p t : ℝ}, p ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-width) width →
      sideCorner h r c (point h r c p t (4 * e)) =
        (decide (0 < sideGap h r c (point h r c p t (4 * e))),
          decide (if p * ((bend h r c p t (4 * e)).2.1 + p) < 0 ∧ 1 / 2 < |p| then 0 < p
            else sin ((1 - 4 * e) * innerAngle (innerParam c p t) +
              4 * e * outerAngle (h p) p t) < 0)) := fun {p t} hp ht => by
    obtain ⟨⟨hρ, -⟩, hα⟩ := bend_mem (h p) hr.2 hp ht hl c
    simp only [sideCorner, point_of_le_one hl.2, Prod.mk.injEq, true_and]
    simp only [bend, show ∀ ρ α, (sectionPoint (h p) p ρ α).1 = p from fun _ _ => rfl,
      (sectionCoord_sectionPoint hh p (hr.1.trans hρ) hα).2.2,
      mul_neg_iff, hr.1.trans hρ, (hr.1.trans hρ).not_gt, false_and, or_false, true_and]
  rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, leafOf]
  · rw [if_pos (by linarith)]
    have hp : (1 - e) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ht : (2 + s) ∈ Icc (-width) width := ⟨by linarith, hsw2⟩
    rw [hout hp ht]
    have hg := (sideGap_point hh hr hp ht hl).1 (by linarith) hsw1
    have hτ := le_innerParam hh.pos (show c ≤ 1 - e by linarith) ht
    obtain ⟨o1, o2⟩ := outerAngle_mem (h (1 - e)) hp ht
    obtain ⟨htl, -⟩ := tilt_mem hp ht
    rw [innerAngle_of_ge hτ]
    simp only [hg, decide_true, zero_lt_one, Prod.mk.injEq, true_and, decide_eq_true_iff]
    split_ifs with hcond
    · linarith
    · have hd : π ≤ downAngle (h (1 - e)) (1 - e) :=
        le_add_of_nonneg_right (arcsin_nonneg.2 (div_nonneg (by linarith) (sqrt_nonneg _)))
      have htp : 0 ≤ tilt (1 - e) (2 + s) := by
        simp only [tilt, speed]
        nlinarith [pi_pos]
      have ho : π ≤ outerAngle (h (1 - e)) (1 - e) (2 + s) := by
        rw [outerAngle]
        linarith
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt
        (by nlinarith [mul_pos hl.1 (sub_pos.2 o2)])
        (by nlinarith [mul_pos hl.1 (sub_pos.2 o2), mul_le_mul_of_nonneg_left hl.2 pi_pos.le])
  · rw [if_neg (by linarith)]
    have hp : -(1 - e) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ht : -(2 + s) ∈ Icc (-width) width := ⟨by linarith, by linarith⟩
    rw [hout hp ht]
    have hg := (sideGap_point hh hr hp ht hl).2 (by linarith) (by linarith)
    have hτ := innerParam_nonpos hh.pos (show -(1 - e) ≤ -c by linarith) ht
    obtain ⟨o1, -⟩ := outerAngle_mem (h (-(1 - e))) hp ht
    rw [innerAngle_of_nonpos hτ]
    simp only [hg.not_gt, decide_false, show ¬(0 : ℝ) < -1 by norm_num, Prod.mk.injEq, true_and,
      decide_eq_false_iff_not]
    split_ifs with hcond
    · linarith
    · refine not_lt.2 ?_
      have hd : downAngle (h (-(1 - e))) (-(1 - e)) ≤ π :=
        add_le_of_nonpos_right (arcsin_nonpos.2
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)))
      have htp : tilt (-(1 - e)) (-(2 + s)) ≤ 0 := by
        simp only [tilt, speed]
        nlinarith [pi_pos]
      have ho : outerAngle (h (-(1 - e))) (-(1 - e)) (-(2 + s)) ≤ π := by
        rw [outerAngle]
        linarith
      rw [mul_zero, zero_add]
      exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hl.1.le o1.le)
        ((mul_le_of_le_one_left o1.le hl.2).trans ho)

end SkeinStructure.Guts.BoxLeaf

end
