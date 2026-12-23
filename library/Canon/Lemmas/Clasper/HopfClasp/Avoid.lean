/-
The position of the bridge of the clasp: it avoids the rest of the thin tube around the first
core, and it lies in the neighbourhood of the clasper.
-/
import Canon.Lemmas.Clasper.HopfClasp.Bridge

/-!
# The position of the bridge of the clasp

* `Clasper.claspBridge_ne_stdTube`: the part `1 ≤ ‖v‖` of the bridge `Clasper.claspBridge` does
  not meet the thin tube around the first core;
* `Clasper.claspBridge_ne_core`: the bridge does not meet the first core;
* `Clasper.claspBridge_mem`: the bridge lies in the union of the two chart domains of the
  clasper, `diskLeafDomain ∪ stdFlip false '' diskLeafDomain`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one
  monotone_step)

noncomputable section

namespace Clasper

/-! ### The bridge avoids the rest of the thin tube around the first core -/

/-- The sine of the triple angle is at least `29/100` on the part of the arc `cos ≥ 62/100`
above the sector `|tan| < 1/10`. -/
theorem sinThree_ge_of_sector {C S : ℝ} (e : S ^ 2 + C ^ 2 = 1) (hC : 62 / 100 ≤ C)
    (hS : C / 10 ≤ S) : 29 / 100 ≤ 3 * S - 4 * S ^ 3 := by
  have hS0 : 0 ≤ S := by linarith
  have h1 : 99 / 1000 ≤ S := by
    by_contra h
    have h := not_le.1 h
    nlinarith
  have h2 : S ≤ 785 / 1000 := by
    by_contra h
    have h := not_le.1 h
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
    (by linarith : (0 : ℝ) ≤ S + 99 / 1000 + 785 / 1000)]

/-- A point of the spatial part of the bridge over the disc bounded by the parallels of the
second core is not a point of the thin tube around the first core outside the sector
`|tan t| < 1/10` of its angle `t`. -/
theorem claspLate_ne_stdTube {q : ℝ × ℂ} {t : ℝ} {w : ℂ} (hτ : |q.1| < 1 / 10)
    (hdisc : (q.2.im - 21 / 5) ^ 2 + (q.2.re + q.1 / 40) ^ 2 ≤ (403 / 200) ^ 2)
    (hwre : |w.re| ≤ 21 / 20) (hwim : |w.im| ≤ 21 / 20)
    (ht : ¬(0 < Real.cos t ∧ |Real.sin t| < Real.cos t / 10)) :
    claspLate q ≠ stdTube (t, w) := by
  intro heq
  obtain ⟨t1, t2, t3⟩ := stdTube_coords t w
  rw [← heq] at t1 t2 t3
  have hζre := t2
  have hζim := t3
  rw [claspLate_snd_re] at t2
  rw [claspLate_snd_im] at t3
  rw [claspLate_fst, Real.sin_three_mul] at t1
  have hϖ := abs_le.1 (abs_claspWave_le (claspLate q).2)
  have hcdef : claspGamFun q = (2 * (1 - claspCut q.2.im q.2.re) * (q.2.im - 1) +
      claspCut q.2.im q.2.re / 20) * q.1 + (2 * claspCut q.2.im q.2.re - 1) * q.2.re := rfl
  have hχ0 := claspCut_nonneg q.2.im q.2.re
  have hχ1 := claspCut_le_one q.2.im q.2.re
  have hcs := Real.sin_sq_add_cos_sq t
  have hC1 := (abs_le.1 (Real.abs_cos_le_one t)).2
  have hwre' := abs_le.1 hwre
  have hwim' := abs_le.1 hwim
  have hτ' := abs_lt.1 hτ
  set C := Real.cos t with hCdef
  set S := Real.sin t with hSdef
  set R := 2 + w.re / 20 with hRdef
  set x := q.2.im with hx
  set u := q.2.re with hu
  set τ := q.1 with hτdef
  set c := claspGamFun q with hc
  set ϖ := claspWave (claspLate q).2 with hϖdef
  set χ := claspCut x u with hχ
  have hR1 : 779 / 400 ≤ R := by rw [hRdef]; linarith
  have hR2 : R ≤ 821 / 400 := by rw [hRdef]; linarith
  have hR0 : 0 < R := by linarith
  set g := -((3 * S - 4 * S ^ 3) / 4) - w.im / 20 + ϖ with hg
  have hu' : u = R * S + g := by rw [hg]; linarith
  have hc' : c = R * S - g := by rw [hg]; linarith
  have hx' : x - 1 = R * C := by linarith
  by_cases hC : C ≤ 62 / 100
  · -- the point is outside the disc
    have hS3 : |3 * S - 4 * S ^ 3| ≤ 1 := by
      rw [← Real.sin_three_mul]
      exact Real.abs_sin_le_one _
    have hS3' := abs_le.1 hS3
    have hg1 : |g + τ / 40| ≤ 111 / 200 := by
      rw [hg, abs_le]
      constructor <;> linarith
    have hg1' := abs_le.1 hg1
    have hv : u + τ / 40 = R * S + (g + τ / 40) := by rw [hu']; ring
    rw [hv] at hdisc
    have hx4 : x - 21 / 5 = R * C - 16 / 5 := by linarith
    rw [hx4] at hdisc
    rcases le_or_gt C 0 with hC0 | hC0
    · have h1 : R * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR0.le hC0
      nlinarith only [h1, hdisc, sq_nonneg (R * S + (g + τ / 40))]
    · have h1 : R * C ≤ 821 / 400 * (62 / 100) := mul_le_mul hR2 hC hC0.le (by norm_num)
      have h2 : (1927 / 1000) ^ 2 ≤ (R * C - 16 / 5) ^ 2 := by nlinarith only [h1]
      have hS2 : (78 / 100) ^ 2 ≤ S ^ 2 := by nlinarith only [hcs, hC, hC0]
      have h3 : (964 / 1000) ^ 2 ≤ (R * S + (g + τ / 40)) ^ 2 := by
        rcases le_or_gt 0 S with hS0 | hS0
        · have hS1 : 78 / 100 ≤ S := by
            by_contra h
            have h := not_le.1 h
            nlinarith only [h, hS0, hS2]
          have h4 : 779 / 400 * (78 / 100) ≤ R * S := mul_le_mul hR1 hS1 (by norm_num) hR0.le
          nlinarith only [h4, hg1'.1]
        · have hS1 : S ≤ -(78 / 100) := by
            by_contra h
            have h := not_le.1 h
            nlinarith only [h, hS0, hS2]
          have h4 : 779 / 400 * (78 / 100) ≤ R * -S :=
            mul_le_mul hR1 (by linarith) (by norm_num) hR0.le
          nlinarith only [h4, hg1'.2]
      linarith only [h2, h3, hdisc]
  · -- the index of the point is outside the sector
    have hC := not_le.1 hC
    have hC0 : 0 < C := by linarith
    have hSC : C / 10 ≤ |S| := by
      by_contra h
      exact ht ⟨hC0, not_le.1 h⟩
    have rel : (1 - χ) * (R * S - τ * (R * C)) = χ * (g + τ / 40) := by
      have h := hcdef
      rw [hc', hu', hx'] at h
      linear_combination (1 / 2 : ℝ) * h
    have hRC : R * C ≤ 821 / 400 := by nlinarith only [hR2, hC1, hC0, hR0]
    have hS2 : S ^ 2 ≤ 1 - (62 / 100) ^ 2 := by nlinarith only [hcs, hC]
    have hζ : (claspLate q).2.im ^ 2 ≤ 3 * (21 / 5 - (claspLate q).2.re) ^ 2 := by
      rw [hζre, hζim]
      have h1 : (R * S) ^ 2 ≤ (821 / 400) ^ 2 * (1 - (62 / 100) ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ hR0.le hR2 2) hS2 (sq_nonneg S) (by norm_num)
      have h2 : (459 / 400) ^ 2 ≤ (21 / 5 - (1 + R * C)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    rcases le_or_gt 0 S with hS0 | hS0
    · rw [abs_of_nonneg hS0] at hSC
      have h3 := sinThree_ge_of_sector hcs (le_of_lt hC) hSC
      have hw0 : ϖ ≤ 0 := claspWave_nonpos (by rw [hζim]; positivity) hζ
      have hN : g + τ / 40 < 0 := by rw [hg]; linarith
      have hP : 0 < R * S - τ * (R * C) := by
        have : 0 < (1 / 10 - τ) * C := mul_pos (by linarith) hC0
        have : 0 < R * (S - τ * C) := mul_pos hR0 (by linarith)
        linarith
      rcases eq_or_lt_of_le hχ0 with h0 | h0
      · rw [← h0] at rel
        linarith
      · have := mul_neg_of_pos_of_neg h0 hN
        have := mul_nonneg (sub_nonneg.2 hχ1) hP.le
        linarith
    · rw [abs_of_neg hS0] at hSC
      have h3 := sinThree_ge_of_sector (C := C) (S := -S) (by rw [neg_sq]; exact hcs)
        (le_of_lt hC) hSC
      have hw0 : 0 ≤ ϖ :=
        claspWave_nonneg (by rw [hζim]; exact mul_nonpos_of_nonneg_of_nonpos hR0.le hS0.le) hζ
      have hN : 0 < g + τ / 40 := by rw [hg]; linarith
      have hP : R * S - τ * (R * C) < 0 := by
        have : 0 < (1 / 10 + τ) * C := mul_pos (by linarith) hC0
        have : R * (S - τ * C) < 0 := mul_neg_of_pos_of_neg hR0 (by linarith)
        linarith
      rcases eq_or_lt_of_le hχ0 with h0 | h0
      · rw [← h0] at rel
        linarith
      · have := mul_pos h0 hN
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hχ1) hP.le
        linarith

/-! ### The bridge lies in the neighbourhood of the clasper -/

theorem abs_convex_le {χ a b M : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |χ * a + (1 - χ) * b| ≤ M := by
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  rw [abs_le]
  constructor <;> nlinarith

/-- The spatial part of the bridge over the disc bounded by the parallels of the second core
lies in the image of the domain of a disk-leaf under the symmetry that exchanges the two ends
of the band. -/
theorem stdFlip_claspLate_mem_diskLeafDomain {q : ℝ × ℂ} (hτ : |q.1| < 1 / 10)
    (hdisc : (q.2.im - 21 / 5) ^ 2 + (q.2.re + q.1 / 40) ^ 2 ≤ (403 / 200) ^ 2) :
    stdFlip false (claspLate q) ∈ diskLeafDomain := by
  have hcdef : claspGamFun q = (2 * (1 - claspCut q.2.im q.2.re) * (q.2.im - 1) +
      claspCut q.2.im q.2.re / 20) * q.1 + (2 * claspCut q.2.im q.2.re - 1) * q.2.re := rfl
  have hχ0 := claspCut_nonneg q.2.im q.2.re
  have hχ1 := claspCut_le_one q.2.im q.2.re
  have hϖ := abs_le.1 (abs_claspWave_le (claspLate q).2)
  have h1 := claspLate_fst q
  have h2 := claspLate_snd_re q
  have h3 := claspLate_snd_im q
  have hτ' := abs_lt.1 hτ
  set x := q.2.im with hx
  set u := q.2.re with hu
  set τ := q.1 with hτdef
  set χ := claspCut x u with hχ
  set ϖ := claspWave (claspLate q).2 with hϖdef
  have hy : (claspLate q).2.im = χ * (u + τ / 40) + (1 - χ) * ((x - 1) * τ) := by
    rw [h3, hcdef]
    ring
  have hh : (claspLate q).1 = χ * (-τ / 40) + (1 - χ) * (u - (x - 1) * τ) - ϖ := by
    rw [h1, hcdef]
    ring
  have hflip : stdFlip false (claspLate q) = ((claspLate q).1, 26 / 5 - (claspLate q).2) := by
    simp [stdFlip]
  have hre : (26 / 5 - (claspLate q).2).re = 26 / 5 - x := by
    rw [Complex.sub_re, h2]
    norm_num
  have him : (26 / 5 - (claspLate q).2).im = -(claspLate q).2.im := by
    rw [Complex.sub_im]
    norm_num
  have hx1 : 437 / 200 ≤ x := by
    nlinarith only [hdisc, sq_nonneg (u + τ / 40)]
  rw [hflip]
  rcases le_or_gt (9 / 25) ((x - 3) ^ 2 + u ^ 2) with hcase | hcase
  · -- away from the first core
    have hχone : χ = 1 := step_of_ge (by norm_num) hcase
    rw [hχone] at hy hh
    have hy' : (claspLate q).2.im = u + τ / 40 := by rw [hy]; ring
    have hh' : |(claspLate q).1| < 1 := by
      rw [hh, abs_lt]
      constructor <;> linarith
    rcases lt_or_ge x (26 / 5) with hxc | hxc
    · right
      refine ⟨hh', by rw [hre]; linarith, by rw [hre]; linarith, ?_⟩
      rw [him, abs_neg, hy']
      have : |u + τ / 40| ≤ 403 / 200 := by
        apply abs_le_of_sq_le_sq _ (by norm_num)
        nlinarith only [hdisc, sq_nonneg (x - 21 / 5)]
      linarith
    · left
      refine ⟨hh', ?_⟩
      have hn : ‖26 / 5 - (claspLate q).2‖ ^ 2 < 3 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him, hy']
        nlinarith only [hdisc, hxc]
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hn
  · -- near the first core
    have hx3 : |x - 3| < 3 / 5 := by
      apply abs_lt_of_sq_lt_sq _ (by norm_num)
      nlinarith only [hcase, sq_nonneg u]
    have hu3 : |u| < 3 / 5 := by
      apply abs_lt_of_sq_lt_sq _ (by norm_num)
      nlinarith only [hcase, sq_nonneg (x - 3)]
    have hx3' := abs_lt.1 hx3
    have hu3' := abs_lt.1 hu3
    have hxτ : |(x - 1) * τ| ≤ 13 / 5 * (1 / 10) :=
      abs_mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hτ.le
    have hxτ' := abs_le.1 hxτ
    have hyb : |(claspLate q).2.im| ≤ 241 / 400 := by
      rw [hy]
      exact abs_convex_le hχ0 hχ1 (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
    have hyb' := abs_le.1 hyb
    right
    refine ⟨?_, by rw [hre]; linarith, by rw [hre]; linarith, ?_⟩
    · rcases le_or_gt (63 / 25) x with hxc | hxc
      · have hw0 : ϖ = 0 := by
          refine claspWave_of_le ?_
          rw [h2]
          have e1 : (21 / 5 - x) ^ 2 ≤ (42 / 25) ^ 2 :=
            sq_le_sq_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
          have e2 := sq_le_sq_of_abs_le hyb
          linarith
        have hb : |χ * (-τ / 40) + (1 - χ) * (u - (x - 1) * τ)| ≤ 43 / 50 :=
          abs_convex_le hχ0 hχ1 (abs_le.2 ⟨by linarith, by linarith⟩)
            (abs_le.2 ⟨by linarith, by linarith⟩)
        have hb' := abs_le.1 hb
        rw [hh, hw0, abs_lt]
        constructor <;> linarith
      · have hu4 : |u| < 9 / 25 := by
          apply abs_lt_of_sq_lt_sq _ (by norm_num)
          nlinarith only [hcase, hxc, hx3'.1]
        have hu4' := abs_lt.1 hu4
        have hb : |χ * (-τ / 40) + (1 - χ) * (u - (x - 1) * τ)| ≤ 31 / 50 :=
          abs_convex_le hχ0 hχ1 (abs_le.2 ⟨by linarith, by linarith⟩)
            (abs_le.2 ⟨by linarith, by linarith⟩)
        have hb' := abs_le.1 hb
        rw [hh, abs_lt]
        constructor <;> linarith
    · rw [him, abs_neg]
      linarith

/-- The bridge is disjoint from the thin tube around the first core outside the sector. -/
theorem claspBridge_ne_stdTube {p : ℝ × ℂ} (hp : p ∈ claspSector) {t : ℝ} {w : ℂ}
    (hwre : |w.re| ≤ 21 / 20) (hwim : |w.im| ≤ 21 / 20)
    (ht : ¬(0 < Real.cos t ∧ |Real.sin t| < Real.cos t / 10)) :
    claspBridge p ≠ stdTube (t, w) := by
  have h1 := claspEarly_mem_disc hp
  have h2 := claspLen_le hp.2.1.le
  have h3 := (claspLen_bounds hp.1.le hp.2.1.le).1
  refine claspLate_ne_stdTube (by rw [claspEarly_fst]; exact abs_claspIndex_lt hp) ?_ hwre hwim
    ht
  rw [claspEarly_fst]
  nlinarith only [h1, h2, h3]

/-- The bridge lies in the neighbourhood of the clasper. -/
theorem claspBridge_mem {p : ℝ × ℂ} (hp : p ∈ claspSector) :
    claspBridge p ∈ stdFlip false '' diskLeafDomain := by
  have h1 := claspEarly_mem_disc hp
  have h2 := claspLen_le hp.2.1.le
  have h3 := (claspLen_bounds hp.1.le hp.2.1.le).1
  refine ⟨stdFlip false (claspBridge p), stdFlip_claspLate_mem_diskLeafDomain
    (by rw [claspEarly_fst]; exact abs_claspIndex_lt hp) ?_, ?_⟩
  · rw [claspEarly_fst]
    nlinarith only [h1, h2, h3]
  · simp [stdFlip]

/-- The bridge is disjoint from the first core. -/
theorem claspBridge_ne_core {p : ℝ × ℂ} (hp : p ∈ claspSector) (t : ℝ) :
    claspBridge p ≠ stdTube (t, 0) := by
  by_cases ht : 0 < Real.cos t ∧ |Real.sin t| < Real.cos t / 10
  · obtain ⟨hC, hS⟩ := ht
    intro heq
    set τ := Real.sin t / Real.cos t with hτdef
    have hτ : |τ| < 1 / 10 := by
      rw [hτdef, abs_div, abs_of_pos hC, div_lt_iff₀ hC]
      linarith
    have hcs := Real.sin_sq_add_cos_sq t
    have hrt0 := claspRt_pos τ
    have hrt : claspRt τ * Real.cos t = 1 := by
      have h1 : (claspRt τ * Real.cos t) ^ 2 = 1 ^ 2 := by
        rw [mul_pow, claspRt_sq, hτdef]
        field_simp
        linarith
      exact (sq_eq_sq₀ (by positivity) (by norm_num)).1 h1
    have hcos : Real.cos t = 1 / claspRt τ := by
      field_simp
      linarith
    have hsin : Real.sin t = τ / claspRt τ := by
      rw [div_eq_mul_one_div τ, ← hcos, hτdef, div_mul_cancel₀ _ hC.ne']
    have key := claspLate_near_centre hτ.le le_rfl (by norm_num) 0
    simp only [zero_mul, add_zero] at key
    have hcore : stdTube (t, 0) = claspLate (τ, (((claspPole τ).im : ℝ) : ℂ) +
        (((claspPole τ).re : ℝ) : ℂ) * Complex.I) := by
      rw [key]
      obtain ⟨t1, t2, t3⟩ := stdTube_coords t 0
      rw [Real.sin_three_mul, hsin] at t1
      rw [hcos] at t2
      rw [hsin] at t3
      have hrtsq := claspRt_sq τ
      refine prod_complex_ext ?_ ?_ ?_
      · rw [t1]
        simp only [Complex.zero_im, zero_div, sub_zero]
        field_simp
        linear_combination (-3 * τ) * hrtsq
      · rw [t2, re_ofReal_add_ofReal_mul_I]
        simp only [Complex.zero_re, zero_div, add_zero]
        field_simp
      · rw [t3, im_ofReal_add_ofReal_mul_I]
        simp only [Complex.zero_re, zero_div, add_zero]
        field_simp
    have hbr : claspBridge p = claspLate (claspEarly p) := rfl
    rw [hbr, hcore] at heq
    have hcb := claspPole_bounds hτ.le
    have hinj := claspLate_injOn
      (show (1 : ℝ) < (claspEarly p).2.im by linarith [two_lt_claspEarly_im hp])
      (show (1 : ℝ) < ((τ, (((claspPole τ).im : ℝ) : ℂ) +
        (((claspPole τ).re : ℝ) : ℂ) * Complex.I) : ℝ × ℂ).2.im by
          rw [im_ofReal_add_ofReal_mul_I]; linarith [hcb.1]) heq
    have e1 : claspIndex p = τ := by
      have := congrArg Prod.fst hinj
      simpa using this
    have e2 := congrArg (fun q : ℝ × ℂ => q.2.re) hinj
    have e3 := congrArg (fun q : ℝ × ℂ => q.2.im) hinj
    simp only [claspEarly_snd_re, claspEarly_snd_im, re_ofReal_add_ofReal_mul_I,
      im_ofReal_add_ofReal_mul_I, e1] at e2 e3
    have hϱ := claspRadius_pos hp
    have h1 := Real.sin_sq_add_cos_sq (claspAngle p)
    have e2' : claspRadius p * Real.sin (claspAngle p) = 0 := by linarith
    have e3' : claspRadius p * Real.cos (claspAngle p) = 0 := by linarith
    have : claspRadius p ^ 2 = 0 := by
      have : claspRadius p ^ 2 = (claspRadius p * Real.sin (claspAngle p)) ^ 2 +
          (claspRadius p * Real.cos (claspAngle p)) ^ 2 := by
        linear_combination -(claspRadius p ^ 2) * h1
      rw [this, e2', e3']
      norm_num
    exact hϱ.ne' (pow_eq_zero_iff (by norm_num) |>.1 this)
  · exact claspBridge_ne_stdTube hp (by norm_num) (by norm_num) ht

end Clasper
