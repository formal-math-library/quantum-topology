/-
Closed regions of the model space that carry the surgery map of one edge of a tree clasper.
-/
import Canon.Lemmas.Clasper.HopfClasp
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Clasper.TurnOver

/-!
# Regions of the standard model

An end of an edge is seen in the model space `ℝ × ℂ` as a flat solid cylinder about the vertical
axis through `1`, of radius a little more than `2`, and the standard tube runs inside it.  This
file fixes these regions and records where they meet.

## Main definitions and results

* `Clasper.TreeSurgery.cylinder h r`, `tubeRegion`, `lens`: the regions.
* `Clasper.TreeSurgery.claspSurgery_eq_self`: the clasp surgery map moves only points of the
  standard tube and of the flipped cylinder of height `9/10` and radius `103/50`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Clasper.TreeSurgery

/-- The closed cylinder of half height `h` and radius `r` about the vertical axis through `1`. -/
def cylinder (h r : ℝ) : Set (ℝ × ℂ) := {q | |q.1| ≤ h ∧ ‖q.2 - 1‖ ≤ r}

/-- The closed cylinder which stands for an end of an edge. -/
def endCylinder : Set (ℝ × ℂ) := cylinder (95 / 100) (21 / 10)

/-- The slightly smaller closed cylinder which carries the finger isotopies. -/
def innerCylinder : Set (ℝ × ℂ) := cylinder (92 / 100) (208 / 100)

/-- The closed standard tube of radius `21/20` around the core of an end. -/
def tubeRegion : Set (ℝ × ℂ) := stdTube '' (univ ×ˢ Metric.closedBall (0 : ℂ) (21 / 20))

/-- The part of the band seen in both cylinders of an edge. -/
def lens : Set (ℝ × ℂ) := endCylinder ∩ stdFlip false '' endCylinder

/-- The real part of a flipped point. -/
theorem stdFlip_false_re (p : ℝ × ℂ) : (stdFlip false p).2.re = 26 / 5 - p.2.re := by
  simp [stdFlip_false_apply]

/-- The imaginary part of a flipped point. -/
theorem stdFlip_false_im (p : ℝ × ℂ) : (stdFlip false p).2.im = -p.2.im := by
  simp [stdFlip_false_apply]

/-- A point lies in a flipped set exactly when its flip lies in the set. -/
theorem mem_flip_image {S : Set (ℝ × ℂ)} {p : ℝ × ℂ} :
    p ∈ stdFlip false '' S ↔ stdFlip false p ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [stdFlip_false_involutive]
  · exact fun h => ⟨_, h, stdFlip_false_involutive p⟩

/-- The untwisted flip is continuous. -/
theorem continuous_stdFlip_false : Continuous (stdFlip false) := by
  simp only [funext stdFlip_false_apply]
  fun_prop

/-- A cylinder is compact. -/
theorem isCompact_cylinder (h r : ℝ) : IsCompact (cylinder h r) := by
  have : cylinder h r = Icc (-h) h ×ˢ Metric.closedBall (1 : ℂ) r := by
    ext q
    simp [cylinder, abs_le, dist_eq_norm]
  rw [this]
  exact isCompact_Icc.prod (isCompact_closedBall _ _)

/-- Cylinders grow with their height and radius. -/
theorem cylinder_mono {h h' r r' : ℝ} (hh : h ≤ h') (hr : r ≤ r') :
    cylinder h r ⊆ cylinder h' r' :=
  fun _ hq => ⟨hq.1.trans hh, hq.2.trans hr⟩

/-- The inner cylinder lies in the cylinder of an end. -/
theorem innerCylinder_subset : innerCylinder ⊆ endCylinder :=
  cylinder_mono (by norm_num) (by norm_num)

/-- The tube is the image of a compact set. -/
theorem tubeRegion_eq :
    tubeRegion = stdTube '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) (21 / 20)) := by
  refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
  rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨(t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi), w), ⟨⟨?_, ?_⟩, hw⟩, ?_⟩
  · have := Int.floor_le (t / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at this
    show 0 ≤ t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi)
    linarith
  · have := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at this
    show t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) ≤ 2 * Real.pi
    linarith
  · exact stdTube_congr (Real.cos_sub_int_mul_two_pi t _) (Real.sin_sub_int_mul_two_pi t _) w

/-- The tube is compact. -/
theorem isCompact_tubeRegion : IsCompact tubeRegion := by
  rw [tubeRegion_eq]
  exact (isCompact_Icc.prod (isCompact_closedBall 0 _)).image contDiff_stdTube.continuous

/-- The core of an end lies in its tube. -/
theorem stdTube_mem_tubeRegion (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 21 / 20) :
    stdTube (t, w) ∈ tubeRegion :=
  mem_image_of_mem _ ⟨mem_univ _, by simpa using hw⟩

/-- A point of the tube is within `31/100` of height zero and at a distance between `1947/1000`
and `2053/1000` from the axis through `1`. -/
theorem tubeRegion_bounds {q : ℝ × ℂ} (hq : q ∈ tubeRegion) :
    |q.1| ≤ 31 / 100 ∧ 1947 / 1000 ≤ ‖q.2 - 1‖ ∧ ‖q.2 - 1‖ ≤ 2053 / 1000 := by
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hq
  rw [mem_closedBall_zero_iff] at hw
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hs := abs_le.1 (Real.abs_sin_le_one (3 * t))
  have hnorm : ‖(stdTube (t, w)).2 - 1‖ = 2 + w.re / 20 := by
    simp only [stdTube, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith)
  rw [hnorm, (stdTube_coords t w).1, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The tube lies in the inner cylinder. -/
theorem tubeRegion_subset_innerCylinder : tubeRegion ⊆ innerCylinder := fun _ hq =>
  ⟨(tubeRegion_bounds hq).1.trans (by norm_num), (tubeRegion_bounds hq).2.2.trans (by norm_num)⟩

/-- Bounds on the coordinates of a point of the cylinder of an end. -/
theorem endCylinder_bounds {q : ℝ × ℂ} (hq : q ∈ endCylinder) :
    |q.1| ≤ 95 / 100 ∧ -(11 / 10) ≤ q.2.re ∧ q.2.re ≤ 31 / 10 ∧ |q.2.im| ≤ 21 / 10 ∧
      (q.2.re - 1) ^ 2 + q.2.im ^ 2 ≤ (21 / 10) ^ 2 := by
  obtain ⟨h1, h2⟩ := hq
  have hre := abs_le.1 ((Complex.abs_re_le_norm (q.2 - 1)).trans h2)
  have him := (Complex.abs_im_le_norm (q.2 - 1)).trans h2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hsq
  exact ⟨h1, by linarith [hre.1], by linarith [hre.2], him, by nlinarith⟩

/-- The cylinder of an end lies in the domain of a disk-leaf chart. -/
theorem endCylinder_subset_diskLeafDomain : endCylinder ⊆ diskLeafDomain := by
  intro q hq
  obtain ⟨h1, -, h3, h4, h5⟩ := endCylinder_bounds hq
  have hh : |q.1| < 1 := by linarith
  by_cases hn : ‖q.2‖ < 3
  · exact Or.inl ⟨hh, hn⟩
  · refine Or.inr ⟨hh, ?_, by linarith, by linarith⟩
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hn) 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith

/-- The cylinder of an end, seen from the other end, has real part at least `21/10`. -/
theorem re_of_mem_flip_endCylinder {q : ℝ × ℂ} (hq : q ∈ stdFlip false '' endCylinder) :
    21 / 10 ≤ q.2.re := by
  have h := (endCylinder_bounds (mem_flip_image.1 hq)).2.2.1
  rw [stdFlip_false_re] at h
  linarith

/-- The cylinder of another slot has real part at most `8/5`. -/
theorem re_of_mem_slotRot_endCylinder {σ : Fin 3} (hσ : σ ≠ 0) {q : ℝ × ℂ}
    (hq : q ∈ endCylinder) : (slotRot σ q).2.re ≤ 8 / 5 := by
  obtain ⟨-, -, -, -, h5⟩ := endCylinder_bounds hq
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  show (slotDir σ * q.2).re ≤ 8 / 5
  rw [slotDir_eq_cases]
  fin_cases σ
  · exact absurd rfl hσ
  · simp only [Complex.mul_re, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (Real.sqrt 3 / 2 * (q.2.re - 1) - q.2.im / 2),
      sq_nonneg ((q.2.re - 1) / 2 + Real.sqrt 3 / 2 * q.2.im + 21 / 10)]
  · simp only [Complex.mul_re, Fin.reduceFinMk, Matrix.cons_val]
    nlinarith [sq_nonneg (Real.sqrt 3 / 2 * (q.2.re - 1) + q.2.im / 2),
      sq_nonneg ((q.2.re - 1) / 2 - Real.sqrt 3 / 2 * q.2.im + 21 / 10)]

/-- A point seen in both disk-leaf domains of an edge lies in the box where the two charts
overlap, and conversely. -/
theorem diskLeafDomain_inter_flip :
    diskLeafDomain ∩ stdFlip false '' diskLeafDomain = stdOverlap := by
  ext q
  rw [mem_inter_iff, mem_flip_image]
  have key : ∀ p ∈ diskLeafDomain, |p.1| < 1 ∧ p.2.re < 7 / 2 ∧
      (|p.2.im| < 11 / 5 ∨ p.2.re ^ 2 + p.2.im ^ 2 < 9) := by
    rintro p (⟨h1, h2⟩ | ⟨h1, -, h3, h4⟩)
    · have hsq := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      exact ⟨h1, by linarith [(Complex.re_le_norm p.2).trans_lt h2], Or.inr (by nlinarith)⟩
    · exact ⟨h1, h3, Or.inl h4⟩
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨a1, a2, a3⟩ := key q ha
    obtain ⟨-, b2, b3⟩ := key _ hb
    rw [stdFlip_false_re] at b2
    rw [stdFlip_false_im, stdFlip_false_re, abs_neg, neg_sq] at b3
    refine ⟨a1, by linarith, a2, ?_⟩
    rcases a3 with a3 | a3
    · exact a3
    · rcases b3 with b3 | b3
      · exact b3
      · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.2.re - 13 / 5)]) (by norm_num)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Or.inr ⟨h1, by linarith, h3, h4⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
    · simpa [stdFlip_false_apply] using h1
    · rw [stdFlip_false_re]; linarith
    · rw [stdFlip_false_re]; linarith
    · rwa [stdFlip_false_im, abs_neg]

/-- The half turn maps every cylinder into itself. -/
theorem turn_mem_cylinder (b : Bool) {h r : ℝ} {q : ℝ × ℂ} (hq : q ∈ cylinder h r) :
    turn b q ∈ cylinder h r := by
  cases b
  · exact hq
  · refine ⟨by simpa [turn, turnOver] using hq.1, ?_⟩
    have : (turn true q).2 - 1 = (starRingEnd ℂ) (q.2 - 1) := by simp [turn, turnOver]
    rw [this, Complex.norm_conj]
    exact hq.2

/-- The half turn maps the tube into itself. -/
theorem turn_mem_tubeRegion (b : Bool) {q : ℝ × ℂ} (hq : q ∈ tubeRegion) :
    turn b q ∈ tubeRegion := by
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hq
  rw [turn_stdTube]
  refine ⟨turn b (t, w), ⟨mem_univ _, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_turn_snd]
  simpa using hw

/-- The clasp surgery map moves only points of the standard tube of radius `21/20` and of the
flipped cylinder of half height `9/10` and radius `103/50`. -/
theorem claspSurgery_eq_self {q : ℝ × ℂ} (h₁ : q ∉ tubeRegion)
    (h₂ : stdFlip false q ∉ cylinder (9 / 10) (206 / 100)) : claspSurgery q = q := by
  refine claspSurgery_of_not_mem ?_
  rintro ⟨p, hp, rfl⟩
  by_cases hn : ‖p.2‖ < 21 / 20
  · rw [claspXi_eq_polar hn] at h₁
    exact h₁ (stdTube_mem_tubeRegion _ (by rw [norm_claspPolar_arg]; exact hn.le))
  · have hs := mem_claspSector_of_le_norm hp.2 (not_lt.1 hn)
    rw [claspXi_eq_bridge hs] at h₂
    apply h₂
    have d1 := claspEarly_mem_disc hs
    have d2 := claspLen_le hs.2.1.le
    have d3 := (claspLen_bounds hs.1.le hs.2.1.le).1
    have hdisc : ((claspEarly p).2.im - 21 / 5) ^ 2 +
        ((claspEarly p).2.re + (claspEarly p).1 / 40) ^ 2 ≤ (403 / 200) ^ 2 := by
      rw [claspEarly_fst]
      nlinarith only [d1, d2, d3]
    have hτ : |(claspEarly p).1| < 1 / 10 := by
      rw [claspEarly_fst]; exact abs_claspIndex_lt hs
    show stdFlip false (claspLate (claspEarly p)) ∈ cylinder (9 / 10) (206 / 100)
    generalize claspEarly p = e at hdisc hτ
    have hcdef : claspGamFun e = (2 * (1 - claspCut e.2.im e.2.re) * (e.2.im - 1) +
        claspCut e.2.im e.2.re / 20) * e.1 + (2 * claspCut e.2.im e.2.re - 1) * e.2.re := rfl
    have hχ0 := claspCut_nonneg e.2.im e.2.re
    have hχ1 := claspCut_le_one e.2.im e.2.re
    have hϖ := abs_le.1 (abs_claspWave_le (claspLate e).2)
    have hτ' := abs_lt.1 hτ
    set χ := claspCut e.2.im e.2.re with hχ
    have hy : (claspLate e).2.im =
        χ * (e.2.re + e.1 / 40) + (1 - χ) * ((e.2.im - 1) * e.1) := by
      rw [claspLate_snd_im, hcdef]; ring
    have hh : (claspLate e).1 = χ * (-e.1 / 40) + (1 - χ) * (e.2.re - (e.2.im - 1) * e.1) -
        claspWave (claspLate e).2 := by
      rw [claspLate_fst, hcdef]; ring
    have hnorm : ‖(stdFlip false (claspLate e)).2 - 1‖ ^ 2 =
        (e.2.im - 21 / 5) ^ 2 + (claspLate e).2.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
        stdFlip_false_re, stdFlip_false_im, claspLate_snd_re]
      ring
    refine ⟨?_, le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (hnorm.trans_le ?_)⟩
    · show |(stdFlip false (claspLate e)).1| ≤ 9 / 10
      rw [stdFlip_false_apply]
      rcases le_or_gt (9 / 25) ((e.2.im - 3) ^ 2 + e.2.re ^ 2) with hcase | hcase
      · have hχone : χ = 1 := SmoothReparam.step_of_ge (by norm_num) hcase
        show |(claspLate e).1| ≤ 9 / 10
        rw [hh, hχone, abs_le]
        constructor <;> linarith
      · have hx3 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := e.2.im - 3) (b := 3 / 5)
          (by nlinarith only [hcase, sq_nonneg e.2.re]) (by norm_num))
        have hu3 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := e.2.re) (b := 3 / 5)
          (by nlinarith only [hcase, sq_nonneg (e.2.im - 3)]) (by norm_num))
        have hxτ : |(e.2.im - 1) * e.1| ≤ 13 / 5 * (1 / 10) :=
          abs_mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hτ.le
        have hxτ' := abs_le.1 hxτ
        show |(claspLate e).1| ≤ 9 / 10
        rcases le_or_gt (63 / 25) e.2.im with hxc | hxc
        · have hyb : |(claspLate e).2.im| ≤ 241 / 400 := by
            rw [hy]
            exact abs_convex_le hχ0 hχ1 (abs_le.2 ⟨by linarith, by linarith⟩)
              (abs_le.2 ⟨by linarith, by linarith⟩)
          have hw0 : claspWave (claspLate e).2 = 0 := by
            refine claspWave_of_le ?_
            rw [claspLate_snd_re]
            have e1 : (21 / 5 - e.2.im) ^ 2 ≤ (42 / 25) ^ 2 :=
              sq_le_sq_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
            have e2 := sq_le_sq_of_abs_le hyb
            linarith
          have hb : |χ * (-e.1 / 40) + (1 - χ) * (e.2.re - (e.2.im - 1) * e.1)| ≤ 43 / 50 :=
            abs_convex_le hχ0 hχ1 (abs_le.2 ⟨by linarith, by linarith⟩)
              (abs_le.2 ⟨by linarith, by linarith⟩)
          have hb' := abs_le.1 hb
          rw [hh, hw0, abs_le]
          constructor <;> linarith
        · have hu4 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := e.2.re) (b := 9 / 25)
            (by nlinarith only [hcase, hxc, hx3.1]) (by norm_num))
          have hb : |χ * (-e.1 / 40) + (1 - χ) * (e.2.re - (e.2.im - 1) * e.1)| ≤ 31 / 50 :=
            abs_convex_le hχ0 hχ1 (abs_le.2 ⟨by linarith, by linarith⟩)
              (abs_le.2 ⟨by linarith, by linarith⟩)
          have hb' := abs_le.1 hb
          rw [hh, abs_le]
          constructor <;> linarith
    · rcases le_or_gt (9 / 25) ((e.2.im - 3) ^ 2 + e.2.re ^ 2) with hcase | hcase
      · have hχone : χ = 1 := SmoothReparam.step_of_ge (by norm_num) hcase
        rw [hy, hχone]
        nlinarith only [hdisc]
      · have hx3 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := e.2.im - 3) (b := 3 / 5)
          (by nlinarith only [hcase, sq_nonneg e.2.re]) (by norm_num))
        have hu3 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := e.2.re) (b := 3 / 5)
          (by nlinarith only [hcase, sq_nonneg (e.2.im - 3)]) (by norm_num))
        have hxτ : |(e.2.im - 1) * e.1| ≤ 13 / 5 * (1 / 10) :=
          abs_mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hτ.le
        have hxτ' := abs_le.1 hxτ
        have hyb : |(claspLate e).2.im| ≤ 241 / 400 := by
          rw [hy]
          exact abs_convex_le hχ0 hχ1 (abs_le.2 ⟨by linarith, by linarith⟩)
            (abs_le.2 ⟨by linarith, by linarith⟩)
        have e2 := sq_le_sq_of_abs_le hyb
        nlinarith only [e2, hx3.1, hx3.2]

end Clasper.TreeSurgery
