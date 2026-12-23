/-
The pushed kinky handle in the quadrant chart.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Back
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.FaceChart
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Linearise

/-!
# The pushed kinky handle in the chart

In the disc about a row the real coordinates of the pushed kinky handle are below the front of the
fully pushed face over the same imaginary ones: in a box the two radii are bounded by a pair of
radii of the box, on the band the place along the row is that of the front, and the fibre is no
longer than that of the face.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.rowChart_bounds`: the disc about the row near the axes.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_rowChart_le_loopFront`: below the front.
-/

open Set Metric Complex
open scoped Manifold

noncomputable section

namespace DiscEmbedding

open StageHandle

namespace CapModel

/-- A coordinate is below the root left by the other one. -/
theorem le_mul_sqrt_sub {e x B R : ℝ} (he : 0 < e) (h : x ^ 2 + (e * B) ^ 2 ≤ (e * R) ^ 2) :
    x ≤ e * Real.sqrt (R ^ 2 - B ^ 2) := by
  rw [← Real.sqrt_sq he.le, ← Real.sqrt_mul (sq_nonneg e)]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- A coordinate of a complex number is below the root left by the other one. -/
theorem neg_re_le_mul_sqrt {e B R : ℝ} {f : ℂ} (he : 0 < e) (h : ‖f‖ ≤ e * R)
    (hB : (e * B) ^ 2 = f.im ^ 2) : -f.re ≤ e * Real.sqrt (R ^ 2 - B ^ 2) := by
  refine le_mul_sqrt_sub he ?_
  have h2 := pow_le_pow_left₀ (norm_nonneg f) h 2
  rw [Complex.sq_norm, normSq_apply] at h2
  rw [hB]
  linarith

theorem norm_pushBall_le_pushRadius {s R : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) {z : ℂ}
    (hz : ‖z‖ ≤ R) : ‖pushBall s z‖ ≤ pushRadius (1 / 4) R := by
  rw [norm_pushBall hs.1]
  refine le_trans ?_ ((strictMono_pushRadius (s := 1 / 4) ⟨by norm_num, by norm_num⟩).monotoneOn
    (norm_nonneg z) (mem_Ici.2 ((norm_nonneg z).trans hz)) hz)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
  linarith [mul_le_mul_of_nonneg_right hs.2 (le_max_left (0 : ℝ) (1 - ‖z‖))]

end CapModel

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {n : ℤ} {e s : ℝ}

/-- **The disc about the row is near the two axes of the chart.** -/
theorem rowChart_bounds (he : 0 < e) (h6 : 6 * e ≤ P.scale) (r : Bool) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1) :
    (|(P.rowChart pq e r z).2.re| ≤ 6 * e ∧ |(P.rowChart pq e r z).2.im| ≤ 6 * e) ∧
      (-(6 * e) ≤ (P.rowChart pq e r z).1.1 ∧ -(6 * e) ≤ (P.rowChart pq e r z).1.2) ∧
      ((P.rowChart pq e r z).1.1 ≤ P.middle ∧ (P.rowChart pq e r z).1.2 ≤ 6 * e ∨
        (P.rowChart pq e r z).1.1 ≤ 6 * e ∧ (P.rowChart pq e r z).1.2 ≤ P.len - P.middle) := by
  obtain ⟨hx, hv⟩ := hz
  rw [mem_closedBall_zero_iff] at hx hv
  obtain ⟨⟨c1, c2⟩, cl, cr⟩ := P.rowCoord_mem he h6 hx
  obtain ⟨f1, f2⟩ := P.norm_rowFibre he r hv
  obtain ⟨g1, g2⟩ := abs_le.1 f1
  have hy : |e * z.1.im| ≤ 6 * e := by
    rw [abs_mul, abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hx) he.le]
  rw [rowChart]
  split_ifs with h <;> simp only [abs_neg, abs_mul, abs_signValue, one_mul] <;>
    simp only [abs_mul] at hy
  · exact ⟨⟨hy, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl ⟨cl h, by linarith⟩⟩
  · exact ⟨⟨by linarith, hy⟩, ⟨by linarith, by linarith⟩,
      Or.inr ⟨by linarith, by linarith [cr (not_le.1 h)]⟩⟩

theorem norm_rowFibre_eq (he : 0 < e) (r : Bool) (z : ℂ × ℂ) :
    ‖P.rowFibre e r z‖ = e * ‖z.2‖ := by
  rw [rowFibre, norm_mul, norm_inv, norm_turnPhase, inv_one, one_mul, norm_smul,
    Real.norm_of_nonneg he.le, norm_mul, norm_rowTwist, one_mul, norm_sheetFlip]

/-- **The pushed kinky handle is below the front of the pushed face.** -/
theorem exists_rowChart_le_loopFront (he : 0 < e) (h6 : 6 * e ≤ P.scale) (r : Bool)
    (hn : n = 1 ∨ n = -1) (hs : s ∈ Icc (0 : ℝ) (1 / 4)) {w : ℂ × ℂ} (hw : w ∈ kinkBody n)
    {B : ℝ × ℝ}
    (hB : chartFibre r (e • B) = (P.rowChart pq e r (thicken s (kinkPlace n w))).2) :
    ∃ a ∈ Icc (-Real.pi) Real.pi,
      (P.rowChart pq e r (thicken s (kinkPlace n w))).1.1 ≤
          (loopFront P.scale P.len e (1 / 4) a B).1 ∧
        (P.rowChart pq e r (thicken s (kinkPlace n w))).1.2 ≤
          (loopFront P.scale P.len e (1 / 4) a B).2 := by
  have h4 := arctan_four_pos
  have h4π : Real.arctan 4 < Real.pi := by linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  rcases mem_kinkBody_box_or_band hn hw with ⟨p, p1, p2, hp, hpl, -⟩ |
      ⟨l, φ, v, hl, hφ, hv, -, hp, g1, g2⟩
  · -- in the box
    rw [hp, thicken_boxPlace s p1] at hB ⊢
    have q1 := norm_pushBall_le_one hs' p1
    set u := pushBall s p.1 with hu
    set u' := pushBall s p.2 with hu'
    have hre : (boxPlace (u, u')).1.re ≤ -3 := by
      simp only [boxPlace, add_re, neg_re, re_ofNat]
      linarith [(re_le_norm u).trans q1]
    rw [rowChart, if_pos (by linarith), P.rowFibre_left he r h6 hre, rowCoord_of_le (by linarith)]
      at hB ⊢
    obtain ⟨Y, hY, hYr⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      continuous_boxRadius.continuousOn
      (show max boxWidth ‖p.1‖ ∈ Icc (boxRadius (-1)) (boxRadius 1) by
        rw [boxRadius_neg_one, boxRadius_one]
        exact ⟨le_max_left _ _, max_le (by norm_num [boxWidth]) p1⟩)
    have hp2 : ‖p.2‖ ≤ boxRadius (-Y) := by
      refine le_of_mul_le_mul_left ?_ (boxRadius_pos Y)
      rw [boxRadius_mul_neg, hYr, max_mul_of_nonneg _ _ (norm_nonneg _)]
      exact max_le (mul_le_of_le_one_right boxWidth_pos.le p2) hpl
    obtain ⟨y1, y2⟩ := hY
    have ha : |Y * Real.arctan 4| ≤ Real.arctan 4 := by
      rw [abs_mul, abs_of_pos h4]
      exact mul_le_of_le_one_left h4.le (abs_le.2 ⟨y1, y2⟩)
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    refine ⟨Y * Real.arctan 4, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [loopFront, if_neg (not_lt.2 a1), if_neg (not_lt.2 a2), loopRadii, if_pos ha,
      mul_div_assoc, div_self h4.ne', mul_one]
    simp only [boxPlace, chartFibre, Complex.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_re, add_im, neg_re, neg_im, re_ofNat, im_ofNat, smul_re, smul_im] at hB ⊢
    obtain ⟨b1, b2⟩ := hB
    constructor
    · have := neg_re_le_mul_sqrt (f := -(e • u)) (B := B.1) he
        (R := pushRadius (1 / 4) (boxRadius Y))
        (by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg he.le]
          exact mul_le_mul_of_nonneg_left
            (norm_pushBall_le_pushRadius hs (hYr ▸ le_max_right _ _)) he.le)
        (by simp [b1])
      simpa using this
    · have := neg_re_le_mul_sqrt (f := e • sheetFlip r u') (B := B.2) he
        (R := pushRadius (1 / 4) (boxRadius (-Y)))
        (by
          rw [norm_smul, norm_sheetFlip, Real.norm_of_nonneg he.le]
          exact mul_le_mul_of_nonneg_left (norm_pushBall_le_pushRadius hs hp2) he.le)
        (by cases r <;> simp [sheetFlip, he.ne'] at b2 <;> simp [sheetFlip, b2])
      simpa using this
  -- on the band
  rw [hp, thicken_bandMap s g1 g2] at hB ⊢
  have hcφ : 0 ≤ Real.cos φ := (Real.cos_pos_of_mem_Ioo hφ).le
  have hne : l ≠ -3 ∧ l ≠ 3 := by
    constructor <;> rintro rfl
    · have := congrArg Prod.fst (bandMap_neg_three 1 φ 0)
      simp only [bandMap] at this
      rw [this, add_comm, add_neg_cancel_left, norm_exp_ofReal_mul_I] at g1
      exact lt_irrefl _ g1
    · have := congrArg Prod.fst (bandMap_three 1 φ 0)
      simp only [bandMap] at this
      rw [this, sub_sub_cancel, norm_exp_ofReal_mul_I] at g2
      exact lt_irrefl _ g2
  have hl3 : -3 ≤ -|l| := by linarith [abs_le.2 ⟨hl.1, hl.2⟩]
  set g := bandGrowth (-|l|) with hg
  have hg0 : 0 ≤ g := by
    linarith [one_le_bandRadius hl3, (bandGrowth_mem hl3 (neg_nonpos.2 (abs_nonneg l))).1]
  have him : (bandPoint l φ).im = -(g * Real.sin φ) := rfl
  set z : ℂ × ℂ := (bandPoint l φ, pushBall s (bandMap n ((l, φ), v)).2) with hz
  have hf : ‖P.rowFibre e r z‖ ≤ e * pushRadius (1 / 4) (bandScale l) := by
    rw [P.norm_rowFibre_eq he]
    refine mul_le_mul_of_nonneg_left (norm_pushBall_le_pushRadius hs ?_) he.le
    simp only [bandMap, bandTurn, norm_smul, norm_mul, norm_exp_ofReal_mul_I, one_mul,
      Real.norm_of_nonneg (bandScale_pos hl).le]
    exact mul_le_of_le_one_right (bandScale_pos hl).le hv
  have hd : 0 < Real.pi - Real.arctan 4 := by linarith
  have hsqrt : Real.sqrt (g ^ 2 - (g * Real.sin φ) ^ 2) = g * Real.cos φ :=
    sqrt_sq_sub_sin hg0 hcφ
  rcases le_or_gt l 0 with h0 | h0
  · -- the left half
    have hre : z.1.re = bandPlace l φ := by simp [hz, bandPoint, h0]
    have hre0 : z.1.re ≤ 0 := by
      rw [hre]; linarith [bandPlace_le (φ := φ) hl.1 h0]
    rw [rowChart, if_pos hre0] at hB ⊢
    set a := Real.pi + l * (Real.pi - Real.arctan 4) / 3 with ha
    have hlt : Real.arctan 4 < a := by
      nlinarith [mul_pos hd (show 0 < l + 3 by
        linarith [lt_of_le_of_ne hl.1 (Ne.symm hne.1)])]
    have haπ : a ≤ Real.pi := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hd.le]
    have hlev : bandLevel a = l := by
      rw [bandLevel, if_pos (h4.trans hlt), ha]
      field_simp
      ring
    refine ⟨a, ⟨by linarith, haπ⟩, ?_⟩
    simp only [loopFront, if_pos hlt, if_neg (show ¬a < -Real.arctan 4 by linarith), loopRadii,
      if_neg (show ¬|a| ≤ Real.arctan 4 by rw [abs_of_pos (h4.trans hlt)]; linarith),
      if_pos (h4.trans hlt), hlev, ← hg]
    simp only [chartFibre, Complex.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hB ⊢
    obtain ⟨b1, b2⟩ := hB
    refine ⟨le_of_eq ?_, neg_re_le_mul_sqrt he hf ?_⟩
    · have hb : B.1 = -(g * Real.sin φ) := mul_left_cancel₀ he.ne' (b1.trans (by rw [hz, him]))
      rw [hb, neg_sq, hsqrt, hre, hg, abs_of_nonpos h0, neg_neg]
      rfl
    · cases r <;> simp at b2 ⊢ <;> simp [← b2]
  -- the right half
  have hre : z.1.re = -bandPlace (-l) φ := by simp [hz, bandPoint, not_le.2 h0]
  have hre0 : ¬z.1.re ≤ 0 := by
    rw [hre]; linarith [bandPlace_le (φ := φ) (show -3 ≤ -l by linarith [hl.2]) (by linarith)]
  rw [rowChart, if_neg hre0] at hB ⊢
  set a := -Real.pi + l * (Real.pi - Real.arctan 4) / 3 with ha
  have hlt : a < -Real.arctan 4 := by
    nlinarith [mul_pos hd (show 0 < 3 - l by linarith [lt_of_le_of_ne hl.2 hne.2])]
  have haπ : -Real.pi ≤ a := by
    nlinarith [mul_pos hd h0]
  have hlev : bandLevel a = l := by
    rw [bandLevel, if_neg (by linarith), ha]
    field_simp
    ring
  refine ⟨a, ⟨haπ, by linarith⟩, ?_⟩
  simp only [loopFront, if_neg (show ¬Real.arctan 4 < a by linarith), if_pos hlt, loopRadii,
    if_neg (show ¬|a| ≤ Real.arctan 4 by rw [abs_of_neg (by linarith : a < 0)]; linarith),
    if_neg (show ¬0 < a by linarith), hlev, ← hg]
  simp only [chartFibre, Complex.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hB ⊢
  obtain ⟨b1, b2⟩ := hB
  have hσ := signValue_mul_self (C.sign pq)
  refine ⟨neg_re_le_mul_sqrt he hf ?_, le_of_eq ?_⟩
  · rw [b1, neg_sq, mul_pow, sq (signValue _), hσ, one_mul]
  · have hb : B.2 ^ 2 = (g * Real.sin φ) ^ 2 := by
      refine mul_left_cancel₀ (pow_ne_zero 2 he.ne') ?_
      have : (e * B.2) ^ 2 = (e * z.1.im) ^ 2 := by
        cases r <;> simp only [Bool.false_eq_true, if_false, if_true] at b2
        · rw [← neg_sq, b2, mul_pow, sq (signValue _), hσ, one_mul]
        · rw [b2, mul_pow, sq (signValue _), hσ, one_mul]
      rw [← mul_pow, this, show z.1.im = -(g * Real.sin φ) from him, mul_neg, neg_sq, mul_pow]
    rw [hb, hsqrt, hre, hg, abs_of_pos h0]
    rfl

end PlumbedDiscs.CornerPlan

end DiscEmbedding
