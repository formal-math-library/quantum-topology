/-
Maps of the punctured plane which collapse a square or bend two rays.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar
import Mathlib.Analysis.Real.Sqrt

/-!
# Collapsing a square and bending two rays

The complement of a square in a round disc around its centre goes onto the punctured disc along
the radii, and two rays with a varying angle go to two others by a map of the punctured disc; both
fix the circle where nothing is to change.

## Main definitions

* `DefectTQFT.Net.collapse a R`, `DefectTQFT.Net.expand a R`: the radial maps.
* `DefectTQFT.Net.bendTwist d a b`: the map of the two rays with cosines `a` to those with cosines `b`.
-/

open Set Real
open scoped RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

/-- The larger of the absolute values of the coordinates. -/
def maxAbs (w : Plane) : ℝ := max |w 0| |w 1|

theorem continuous_maxAbs : Continuous maxAbs := by unfold maxAbs; fun_prop

theorem norm_le_two_mul_maxAbs (w : Plane) : ‖w‖ ≤ 2 * maxAbs w := by
  have h : ‖w‖ ≤ |w 0| + |w 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
  unfold maxAbs
  linarith [le_max_left |w 0| |w 1|, le_max_right |w 0| |w 1|]

theorem maxAbs_pos {w : Plane} (hw : w ≠ 0) : 0 < maxAbs w := by
  have := norm_pos_iff.2 hw
  linarith [norm_le_two_mul_maxAbs w]

theorem maxAbs_smul {s : ℝ} (hs : 0 ≤ s) (w : Plane) : maxAbs (s • w) = s * maxAbs w := by
  simp [maxAbs, abs_mul, abs_of_nonneg hs, mul_max_of_nonneg _ _ hs]

variable {a R : ℝ}

/-- The radius of the square of half side `a` in the direction of `w`. -/
def squareRadius (a : ℝ) (w : Plane) : ℝ := a * ‖w‖ / maxAbs w

theorem squareRadius_smul {s : ℝ} (hs : 0 < s) (w : Plane) :
    squareRadius a (s • w) = squareRadius a w := by
  rw [squareRadius, squareRadius, maxAbs_smul hs.le, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    show a * (s * ‖w‖) = s * (a * ‖w‖) by ring, mul_div_mul_left _ _ hs.ne']

theorem squareRadius_le (ha : 0 ≤ a) {w : Plane} (hw : w ≠ 0) : squareRadius a w ≤ 2 * a := by
  rw [squareRadius, div_le_iff₀ (maxAbs_pos hw)]
  nlinarith [norm_le_two_mul_maxAbs w]

/-- The complement of the square onto the complement of the centre, along the radii. -/
def collapse (a R : ℝ) (w : Plane) : Plane :=
  (R * (1 - a / maxAbs w) / (R - squareRadius a w)) • w

/-- The complement of the centre onto the complement of the square, along the radii. -/
def expand (a R : ℝ) (w : Plane) : Plane :=
  (a / maxAbs w + (R - squareRadius a w) / R) • w

section

variable (ha : 0 < a) (hR : 2 * a < R)
include ha hR

theorem sub_squareRadius_pos {w : Plane} (hw : w ≠ 0) : 0 < R - squareRadius a w := by
  linarith [squareRadius_le ha.le hw]

theorem continuousOn_collapse : ContinuousOn (collapse a R) {0}ᶜ := by
  have h1 : ∀ w ∈ ({0}ᶜ : Set Plane), maxAbs w ≠ 0 := fun w hw => (maxAbs_pos hw).ne'
  refine ((continuousOn_const.mul (continuousOn_const.sub
    (continuousOn_const.div continuous_maxAbs.continuousOn h1))).div
    (continuousOn_const.sub ((continuousOn_const.mul continuous_norm.continuousOn).div
      continuous_maxAbs.continuousOn h1)) fun w hw => ?_).smul continuousOn_id
  exact (sub_squareRadius_pos ha hR hw).ne'

omit ha hR in
theorem continuousOn_expand : ContinuousOn (expand a R) {0}ᶜ := by
  have h1 : ∀ w ∈ ({0}ᶜ : Set Plane), maxAbs w ≠ 0 := fun w hw => (maxAbs_pos hw).ne'
  exact ((continuousOn_const.div continuous_maxAbs.continuousOn h1).add
    ((continuousOn_const.sub ((continuousOn_const.mul continuous_norm.continuousOn).div
      continuous_maxAbs.continuousOn h1)).div_const R)).smul continuousOn_id

theorem collapse_factor_pos {w : Plane} (hw : a < maxAbs w) :
    0 < R * (1 - a / maxAbs w) / (R - squareRadius a w) := by
  have hw0 : w ≠ 0 := fun h => by simp [h, maxAbs] at hw; linarith
  refine div_pos (mul_pos (by linarith) ?_) (sub_squareRadius_pos ha hR hw0)
  rw [sub_pos, div_lt_one (ha.trans hw)]
  exact hw

theorem expand_factor_pos {w : Plane} (hw : w ≠ 0) :
    0 < a / maxAbs w + (R - squareRadius a w) / R :=
  add_pos (div_pos ha (maxAbs_pos hw)) (div_pos (sub_squareRadius_pos ha hR hw) (by linarith))

/-- Outside the square the collapse lands off the centre, inside the disc, and is undone by the
expansion. -/
theorem collapse_mem {w : Plane} (hw : a < maxAbs w) (hR' : ‖w‖ ≤ R) :
    collapse a R w ≠ 0 ∧ ‖collapse a R w‖ ≤ R ∧ expand a R (collapse a R w) = w := by
  have hm := ha.trans hw
  have hw0 : w ≠ 0 := fun h => by simp [h, maxAbs] at hm
  have hg := sub_squareRadius_pos ha hR hw0
  set c := R * (1 - a / maxAbs w) / (R - squareRadius a w) with hc
  have hcp : 0 < c := collapse_factor_pos ha hR hw
  refine ⟨smul_ne_zero hcp.ne' hw0, ?_, ?_⟩
  · show ‖c • w‖ ≤ R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcp, hc, div_mul_eq_mul_div, div_le_iff₀ hg,
      squareRadius]
    have h : a / maxAbs w * ‖w‖ = a * ‖w‖ / maxAbs w := by ring
    nlinarith
  · show (a / maxAbs (c • w) + (R - squareRadius a (c • w)) / R) • c • w = w
    rw [squareRadius_smul hcp, maxAbs_smul hcp.le, smul_smul]
    have h1 : (a / (c * maxAbs w) + (R - squareRadius a w) / R) * c = 1 := by
      have h2 : (R - squareRadius a w) / R * c = 1 - a / maxAbs w := by
        rw [hc]
        field_simp [(by linarith : R ≠ 0), hg.ne']
      rw [add_mul, h2]
      field_simp [hcp.ne', hm.ne']
      ring
    rw [h1, one_smul]

/-- Off the centre the expansion lands outside the square, inside the disc, and is undone by the
collapse. -/
theorem expand_mem {w : Plane} (hw : w ≠ 0) (hR' : ‖w‖ ≤ R) :
    a < maxAbs (expand a R w) ∧ ‖expand a R w‖ ≤ R ∧ collapse a R (expand a R w) = w := by
  have hm := maxAbs_pos hw
  have hg := sub_squareRadius_pos ha hR hw
  have hR0 : 0 < R := by linarith
  set s := a / maxAbs w + (R - squareRadius a w) / R with hs
  have hsp : 0 < s := expand_factor_pos ha hR hw
  have hsm : s * maxAbs w = a + (R - squareRadius a w) / R * maxAbs w := by
    rw [hs, add_mul, div_mul_cancel₀ _ hm.ne']
  refine ⟨?_, ?_, ?_⟩
  · show a < maxAbs (s • w)
    rw [maxAbs_smul hsp.le, hsm]
    linarith [mul_pos (div_pos hg hR0) hm]
  · show ‖s • w‖ ≤ R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsp, hs, add_mul,
      show a / maxAbs w * ‖w‖ = squareRadius a w by rw [squareRadius]; ring]
    have h : (R - squareRadius a w) / R * ‖w‖ ≤ (R - squareRadius a w) / R * R :=
      mul_le_mul_of_nonneg_left hR' (div_pos hg hR0).le
    rw [div_mul_cancel₀ _ hR0.ne'] at h
    linarith
  · show (R * (1 - a / maxAbs (s • w)) / (R - squareRadius a (s • w))) • s • w = w
    rw [squareRadius_smul hsp, maxAbs_smul hsp.le, smul_smul]
    have h1 : R * (1 - a / (s * maxAbs w)) / (R - squareRadius a w) * s = 1 := by
      field_simp [hm.ne', hsp.ne', hg.ne']
      have h2 : R * (s * maxAbs w) = R * a + (R - squareRadius a w) * maxAbs w := by
        rw [hsm]
        field_simp
      linarith
    rw [h1, one_smul]

/-- On the circle of radius `R` the collapse is the identity. -/
theorem collapse_eq_self {w : Plane} (hw : ‖w‖ = R) : collapse a R w = w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
  have hg := sub_squareRadius_pos ha hR hw0
  have h : R * (1 - a / maxAbs w) = R - squareRadius a w := by rw [squareRadius, hw]; ring
  rw [collapse, h, div_self hg.ne', one_smul]

end

/-- The increasing map of `[-1, 1]` onto itself, straight on both sides of `a`, which takes `a`
to `b`. -/
def bendInterval (a b u : ℝ) : ℝ :=
  if u ≤ a then (u + 1) * ((b + 1) / (a + 1)) - 1 else 1 - (1 - u) * ((1 - b) / (1 - a))

variable {a b u : ℝ}

theorem bendInterval_self (ha : a ∈ Ioo (-1 : ℝ) 1) : bendInterval a b a = b := by
  rw [bendInterval, if_pos le_rfl, mul_div_cancel₀ _ (by linarith [ha.1] : a + 1 ≠ 0)]
  ring

theorem bendInterval_mem (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    bendInterval a b u ∈ Icc (-1 : ℝ) 1 ∧ (bendInterval a b u ≤ b ↔ u ≤ a) := by
  have h1 : 0 < a + 1 := by linarith [ha.1]
  have h2 : 0 < 1 - a := by linarith [ha.2]
  have hp : 0 < (b + 1) / (a + 1) := div_pos (by linarith [hb.1]) h1
  have hq : 0 < (1 - b) / (1 - a) := div_pos (by linarith [hb.2]) h2
  by_cases h : u ≤ a
  · have e : (a + 1) * ((b + 1) / (a + 1)) = b + 1 := mul_div_cancel₀ _ h1.ne'
    have h3 : (u + 1) * ((b + 1) / (a + 1)) ≤ b + 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) hp.le).trans e.le
    rw [bendInterval, if_pos h]
    have h4 : 0 ≤ (u + 1) * ((b + 1) / (a + 1)) := mul_nonneg (by linarith [hu.1]) hp.le
    exact ⟨⟨by linarith, by linarith [hb.2]⟩, iff_of_true (by linarith) h⟩
  · have e : (1 - a) * ((1 - b) / (1 - a)) = 1 - b := mul_div_cancel₀ _ h2.ne'
    have h3 : (1 - u) * ((1 - b) / (1 - a)) < 1 - b :=
      (mul_lt_mul_of_pos_right (by linarith [not_le.1 h]) hq).trans_le e.le
    rw [bendInterval, if_neg h]
    have h4 : 0 ≤ (1 - u) * ((1 - b) / (1 - a)) := mul_nonneg (by linarith [hu.2]) hq.le
    exact ⟨⟨by linarith [hb.1], by linarith⟩, iff_of_false (not_le.2 (by linarith)) h⟩

theorem bendInterval_mem_Ioo (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1)
    (hu : u ∈ Ioo (-1 : ℝ) 1) : bendInterval a b u ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := bendInterval_mem ha hb (Ioo_subset_Icc_self hu)
  by_cases h : u ≤ a
  · refine ⟨?_, (h3.2 h).trans_lt hb.2⟩
    rw [bendInterval, if_pos h]
    linarith [mul_pos (by linarith [hu.1] : (0 : ℝ) < u + 1)
      (div_pos (by linarith [hb.1] : (0 : ℝ) < b + 1) (by linarith [ha.1] : (0 : ℝ) < a + 1))]
  · refine ⟨hb.1.trans (not_le.1 (mt h3.1 h)), ?_⟩
    rw [bendInterval, if_neg h]
    linarith [mul_pos (by linarith [hu.2] : (0 : ℝ) < 1 - u)
      (div_pos (by linarith [hb.2] : (0 : ℝ) < 1 - b) (by linarith [ha.2] : (0 : ℝ) < 1 - a))]

theorem bendInterval_bendInterval (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) : bendInterval b a (bendInterval a b u) = u := by
  have h1 : a + 1 ≠ 0 := by linarith [ha.1]
  have h2 : 1 - a ≠ 0 := by linarith [ha.2]
  have h3 : b + 1 ≠ 0 := by linarith [hb.1]
  have h4 : 1 - b ≠ 0 := by linarith [hb.2]
  have hiff := (bendInterval_mem ha hb hu).2
  by_cases h : u ≤ a
  · rw [bendInterval, if_pos (hiff.2 h), bendInterval, if_pos h]
    field_simp
    ring
  · rw [bendInterval, if_neg (mt hiff.1 h), bendInterval, if_neg h]
    field_simp
    ring

/-- The two rays with cosines `a ρ` against the direction `d`, at each radius `ρ`, moved to those
with cosines `b ρ`, circle by circle. -/
def bendTwist (d : ℝ) (a b : ℝ → ℝ) (w : Plane) : Plane :=
  let v := ‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) (⟪w, dir d⟫ / ‖w‖)
  v • dir d + ((if 0 ≤ ⟪w, dir (d + π / 2)⟫ then 1 else -1) * √(‖w‖ ^ 2 - v ^ 2)) •
    dir (d + π / 2)

theorem inner_dir_self (d : ℝ) : ⟪dir d, dir d⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]

theorem inner_dir_perp (d : ℝ) : ⟪dir d, dir (d + π / 2)⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, cos_add_pi_div_two, sin_add_pi_div_two]
  ring

theorem eq_frame (d : ℝ) (w : Plane) :
    w = ⟪w, dir d⟫ • dir d + ⟪w, dir (d + π / 2)⟫ • dir (d + π / 2) := by
  have h := sin_sq_add_cos_sq d
  ext i
  fin_cases i <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two, cos_add_pi_div_two, sin_add_pi_div_two]
  · linear_combination -(w 0) * h
  · linear_combination -(w 1) * h

theorem inner_sq_add (d : ℝ) (w : Plane) :
    ⟪w, dir d⟫ ^ 2 + ⟪w, dir (d + π / 2)⟫ ^ 2 = ‖w‖ ^ 2 := by
  have h := sin_sq_add_cos_sq d
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two, cos_add_pi_div_two, sin_add_pi_div_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * h

theorem div_norm_mem {d : ℝ} (w : Plane) : ⟪w, dir d⟫ / ‖w‖ ∈ Icc (-1 : ℝ) 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hn := norm_pos_iff.2 hw
    have h := abs_real_inner_le_norm w (dir d)
    rw [norm_dir, mul_one, abs_le] at h
    exact ⟨by rw [le_div_iff₀ hn]; linarith, by rw [div_le_one hn]; exact h.2⟩

variable {d : ℝ} {a b : ℝ → ℝ} (ha : ∀ ρ, a ρ ∈ Ioo (-1 : ℝ) 1) (hb : ∀ ρ, b ρ ∈ Ioo (-1 : ℝ) 1)
include ha hb

/-- The coordinates of the moved point in the frame, and its norm. -/
theorem bendTwist_frame (w : Plane) :
    ⟪bendTwist d a b w, dir d⟫ = ‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) (⟪w, dir d⟫ / ‖w‖) ∧
      ⟪bendTwist d a b w, dir (d + π / 2)⟫ = (if 0 ≤ ⟪w, dir (d + π / 2)⟫ then 1 else -1) *
        √(‖w‖ ^ 2 - (‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) (⟪w, dir d⟫ / ‖w‖)) ^ 2) ∧
      ‖bendTwist d a b w‖ = ‖w‖ := by
  set v := ‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) (⟪w, dir d⟫ / ‖w‖) with hv
  set ε : ℝ := if 0 ≤ ⟪w, dir (d + π / 2)⟫ then 1 else -1 with hε
  have hform : bendTwist d a b w = v • dir d + (ε * √(‖w‖ ^ 2 - v ^ 2)) • dir (d + π / 2) := rfl
  have hp : ⟪dir (d + π / 2), dir d⟫ = 0 := by rw [real_inner_comm]; exact inner_dir_perp d
  have e1 : ⟪bendTwist d a b w, dir d⟫ = v := by
    rw [hform, inner_add_left, real_inner_smul_left, real_inner_smul_left, hp, inner_dir_self]
    ring
  have e2 : ⟪bendTwist d a b w, dir (d + π / 2)⟫ = ε * √(‖w‖ ^ 2 - v ^ 2) := by
    rw [hform, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_dir_perp,
      inner_dir_self]
    ring
  refine ⟨e1, e2, ?_⟩
  have hm := (bendInterval_mem (ha ‖w‖) (hb ‖w‖) (div_norm_mem (d := d) w)).1
  have hle : v ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hv, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hm.1, hm.2])
  have hsq := inner_sq_add d (bendTwist d a b w)
  have h5 : (ε * √(‖w‖ ^ 2 - v ^ 2)) ^ 2 = ‖w‖ ^ 2 - v ^ 2 := by
    rw [mul_pow _ (√_), Real.sq_sqrt (by linarith),
      show ε ^ 2 = 1 by rw [hε]; split_ifs <;> norm_num, one_mul]
  rw [e1, e2, h5] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- The bendTwist is undone by the opposite one. -/
theorem bendTwist_bendTwist {w : Plane} (hw : w ≠ 0) : bendTwist d b a (bendTwist d a b w) = w := by
  obtain ⟨e1, e2, e3⟩ := bendTwist_frame (d := d) ha hb w
  set u := ⟪w, dir d⟫ / ‖w‖ with hu
  set v := ‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) u
  have hn := norm_pos_iff.2 hw
  have hu' : ‖w‖ * bendInterval (b ‖w‖) (a ‖w‖) (v / ‖w‖) = ⟪w, dir d⟫ := by
    rw [mul_div_cancel_left₀ _ hn.ne', bendInterval_bendInterval (ha _) (hb _) (div_norm_mem w),
      mul_div_cancel₀ _ hn.ne']
  conv_rhs => rw [eq_frame d w]
  show _ • dir d + _ • dir (d + π / 2) = _
  rw [e1, e3, hu']
  congr 2
  have hy := inner_sq_add d w
  rw [e2, show ‖w‖ ^ 2 - ⟪w, dir d⟫ ^ 2 = ⟪w, dir (d + π / 2)⟫ ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  set y := ⟪w, dir (d + π / 2)⟫
  by_cases h : 0 ≤ y
  · rw [if_pos h, one_mul, if_pos (Real.sqrt_nonneg _), one_mul, abs_of_nonneg h]
  · rw [if_neg h, if_neg (c := 0 ≤ -1 * √(‖w‖ ^ 2 - v ^ 2)) ?_, abs_of_neg (not_le.1 h)]
    · ring
    · have hu1 : u ^ 2 < 1 := by
        rw [hu, div_pow, div_lt_one (pow_pos hn 2)]
        linarith [pow_pos (neg_pos.2 (not_le.1 h)) 2, neg_sq y]
      have hlt := bendInterval_mem_Ioo (ha ‖w‖) (hb ‖w‖)
        (show u ∈ Ioo (-1 : ℝ) 1 from ⟨by nlinarith, by nlinarith⟩)
      have hpos : 0 < ‖w‖ ^ 2 - v ^ 2 := by
        have h3 : v ^ 2 < ‖w‖ ^ 2 := by
          show (‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) u) ^ 2 < _
          rw [mul_pow]
          exact mul_lt_of_lt_one_right (pow_pos hn 2) (by nlinarith [hlt.1, hlt.2])
        linarith
      linarith [Real.sqrt_pos.2 hpos]

/-- The bendTwist takes the two first rays onto the two second ones. -/
theorem bendTwist_mem_rays_iff {w : Plane} (hw : w ≠ 0) :
    ⟪bendTwist d a b w, dir d⟫ = ‖bendTwist d a b w‖ * b ‖bendTwist d a b w‖ ↔
      ⟪w, dir d⟫ = ‖w‖ * a ‖w‖ := by
  obtain ⟨e1, -, e3⟩ := bendTwist_frame (d := d) ha hb w
  have hn := norm_pos_iff.2 hw
  rw [e1, e3, mul_right_inj' hn.ne']
  constructor
  · intro h
    have h2 := bendInterval_bendInterval (ha ‖w‖) (hb ‖w‖) (div_norm_mem (d := d) w)
    rw [h, bendInterval_self (hb _)] at h2
    rw [h2, mul_div_cancel₀ _ hn.ne']
  · intro h
    rw [show ⟪w, dir d⟫ / ‖w‖ = a ‖w‖ by rw [h, mul_div_cancel_left₀ _ hn.ne'],
      bendInterval_self (ha _)]

omit hb in
/-- Where the angles agree nothing moves. -/
theorem bendTwist_eq_self {w : Plane} (hw : w ≠ 0) (h : a ‖w‖ = b ‖w‖) : bendTwist d a b w = w := by
  have hn := norm_pos_iff.2 hw
  have hid : bendInterval (a ‖w‖) (b ‖w‖) (⟪w, dir d⟫ / ‖w‖) = ⟪w, dir d⟫ / ‖w‖ := by
    rw [← h, bendInterval]
    have := (ha ‖w‖).1
    have := (ha ‖w‖).2
    rw [div_self (by linarith : a ‖w‖ + 1 ≠ 0), div_self (by linarith : 1 - a ‖w‖ ≠ 0)]
    split_ifs <;> ring
  conv_rhs => rw [eq_frame d w]
  show _ • dir d + _ • dir (d + π / 2) = _
  rw [hid, mul_div_cancel₀ _ hn.ne']
  congr 2
  rw [show ‖w‖ ^ 2 - ⟪w, dir d⟫ ^ 2 = ⟪w, dir (d + π / 2)⟫ ^ 2 by linarith [inner_sq_add d w],
    Real.sqrt_sq_eq_abs]
  by_cases h0 : 0 ≤ ⟪w, dir (d + π / 2)⟫
  · rw [if_pos h0, one_mul, abs_of_nonneg h0]
  · rw [if_neg h0, abs_of_neg (not_le.1 h0)]
    ring

omit hb in
/-- The bendTwist is continuous off the centre. -/
theorem continuousOn_bendTwist (hac : Continuous a) (hbc : Continuous b) :
    ContinuousOn (bendTwist d a b) {0}ᶜ := by
  have hu : ContinuousOn (fun w : Plane => ⟪w, dir d⟫ / ‖w‖) {0}ᶜ :=
    ((continuous_id.inner continuous_const).continuousOn).div continuous_norm.continuousOn
      fun w hw => norm_ne_zero_iff.2 hw
  have hA : ContinuousOn (fun w : Plane => a ‖w‖) {0}ᶜ := (hac.comp continuous_norm).continuousOn
  have hB : ContinuousOn (fun w : Plane => b ‖w‖) {0}ᶜ := (hbc.comp continuous_norm).continuousOn
  have hsub : ∀ w : Plane, a ‖w‖ + 1 ≠ 0 ∧ 1 - a ‖w‖ ≠ 0 := fun w =>
    ⟨by linarith [(ha ‖w‖).1], by linarith [(ha ‖w‖).2]⟩
  have hV : ContinuousOn
      (fun w : Plane => ‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) (⟪w, dir d⟫ / ‖w‖)) {0}ᶜ := by
    refine continuous_norm.continuousOn.mul ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have r1 := hu.domRestrict
    have r2 := hA.domRestrict
    have r3 := hB.domRestrict
    exact Continuous.if_le
      (((r1.add continuous_const).mul ((r3.add continuous_const).div₀
        (r2.add continuous_const) fun w => (hsub w.1).1)).sub continuous_const)
      (continuous_const.sub ((continuous_const.sub r1).mul ((continuous_const.sub r3).div₀
        (continuous_const.sub r2) fun w => (hsub w.1).2)))
      r1 r2 fun w he => by
        rw [he,
          mul_div_cancel₀ _ (hsub w.1).1, mul_div_cancel₀ _ (hsub w.1).2]
        ring
  set g : Plane → ℝ := fun w =>
    √(‖w‖ ^ 2 - (‖w‖ * bendInterval (a ‖w‖) (b ‖w‖) (⟪w, dir d⟫ / ‖w‖)) ^ 2) with hg
  have hgc : ContinuousOn g {0}ᶜ :=
    ((continuous_norm.continuousOn.pow 2).sub (hV.pow 2)).sqrt
  suffices h : ContinuousOn (fun w : Plane =>
      (if 0 ≤ ⟪w, dir (d + π / 2)⟫ then 1 else -1) * g w) {0}ᶜ from
    (hV.smul continuousOn_const).add (h.smul continuousOn_const)
  rw [continuousOn_iff_continuous_domRestrict]
  have hy : Continuous fun w : Plane => ⟪w, dir (d + π / 2)⟫ :=
    continuous_id.inner continuous_const
  refine Continuous.congr (Continuous.if_le hgc.domRestrict hgc.domRestrict.neg
    (continuous_const (y := (0 : ℝ)))
    (hy.comp continuous_subtype_val) fun w he => ?_) fun w => ?_
  · -- on the axis the moved point is on it
    show g w.1 = -g w.1
    have hw : w.1 ≠ 0 := w.2
    have hn := norm_pos_iff.2 hw
    have hy0 : ⟪w.1, dir (d + π / 2)⟫ = 0 := he.symm
    have hu1 : (⟪w.1, dir d⟫ / ‖w.1‖) ^ 2 = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hn.ne')]
      linarith [inner_sq_add d w.1, show ⟪w.1, dir (d + π / 2)⟫ ^ 2 = 0 by rw [hy0]; ring]
    have hb1 : bendInterval (a ‖w.1‖) (b ‖w.1‖) (⟪w.1, dir d⟫ / ‖w.1‖) ^ 2 = 1 := by
      rcases sq_eq_one_iff.1 hu1 with e | e <;> rw [e, bendInterval]
      · rw [if_neg (not_le.2 (ha _).2)]; ring
      · rw [if_pos (ha _).1.le]; ring
    have : g w.1 = 0 := by
      rw [hg]
      simp only [mul_pow, hb1, mul_one, sub_self, Real.sqrt_zero]
    rw [this, neg_zero]
  · simp only [domRestrict_apply, Pi.neg_apply, Function.comp_apply]
    split_ifs <;> simp [hg]

end

end DefectTQFT.Net
