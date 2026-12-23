/-
The band of a cap between its two preimages of a double point.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkBox
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The band between the two boxes

The band joins the two attaching regions of the box by a straight strip between the unit discs
about `-4` and `4`.  It leaves each disc radially, with the fibres of the box, so that along the
top of its fibres it continues the side of the box smoothly, and in the middle it is horizontal.

## Main definitions

* `DiscEmbedding.StageHandle.bandPoint`: the strip.
* `DiscEmbedding.StageHandle.bandMap`: its thickening.

## Main results

* `DiscEmbedding.StageHandle.bandPoint_injective`, `DiscEmbedding.StageHandle.bandMap_injective`.
* `DiscEmbedding.StageHandle.one_le_norm_bandPoint`: it stays outside the two discs.
-/

open Set Real

namespace DiscEmbedding

namespace StageHandle

noncomputable section

/-- The height in the box which continues the band. -/
def bandHeight (l : ℝ) : ℝ := 1 + (π - arctan 4) / (3 * arctan 4) * (l + 3)

/-- The radius on the side of the box at the height of the band. -/
def bandRadius (l : ℝ) : ℝ :=
  Real.sqrt (orbitSq (bandHeight l * (1 - boxWidth ^ 2), (boxWidth : ℂ)))

/-- The change from radial to straight. -/
def bandShift (l : ℝ) : ℝ := smoothTransition (2 * (l + 3) - 1 / 2)

/-- The half width of the band. -/
def bandGrowth (l : ℝ) : ℝ := 2 - (1 - bandShift l) * (2 - bandRadius l)

/-- The position along the left half of the band. -/
def bandPlace (l φ : ℝ) : ℝ :=
  (1 - bandShift l) * (-4 + bandGrowth l * Real.cos φ) + bandShift l * (2 * l / 3)

/-- The strip. -/
def bandPoint (l φ : ℝ) : ℂ :=
  ⟨if l ≤ 0 then bandPlace l φ else -bandPlace (-l) φ, -(bandGrowth (-|l|) * Real.sin φ)⟩

/-- The radius of the fibres along the band. -/
def bandScale (l : ℝ) : ℝ :=
  (1 - bandShift (-|l|)) * (boxWidth / bandRadius (-|l|)) + bandShift (-|l|) * (boxWidth / 2)

/-- The turn of the fibres along the band. -/
def bandTurn (n : ℤ) (l φ : ℝ) : ℂ :=
  Complex.exp (((1 - 2 * smoothTransition (l + 1 / 2)) * (π / 2 - n * φ) : ℝ) * Complex.I)

/-- The thickened band. -/
def bandMap (n : ℤ) (z : (ℝ × ℝ) × ℂ) : ℂ × ℂ :=
  (bandPoint z.1.1 z.1.2, bandScale z.1.1 • (bandTurn n z.1.1 z.1.2 * z.2))

theorem pi_div_three_le_arctan_four : π / 3 ≤ arctan 4 := by
  have h0 := pi_pos
  conv_lhs => rw [← arctan_tan (show -(π / 2) < π / 3 by linarith) (by linarith)]
  rw [tan_pi_div_three]
  exact arctan_mono (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])

theorem bandHeight_strictMono : StrictMono bandHeight := fun a b h => by
  have h1 := arctan_four_pos
  have h2 := arctan_lt_pi_div_two 4
  have : 0 < (π - arctan 4) / (3 * arctan 4) := div_pos (by linarith [pi_pos]) (by linarith)
  simp only [bandHeight]
  nlinarith

theorem bandHeight_neg_three : bandHeight (-3) = 1 := by simp [bandHeight]

theorem bandHeight_le {l : ℝ} (h : l ≤ 0) : bandHeight l ≤ 3 := by
  refine (bandHeight_strictMono.monotone h).trans ?_
  have h1 := arctan_four_pos
  have h2 := pi_div_three_le_arctan_four
  simp only [bandHeight, zero_add]
  rw [div_mul_eq_mul_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
  linarith

theorem orbitSq_strictMono {w : ℂ} (hw : w ≠ 0) : StrictMono fun h : ℝ => orbitSq (h, w) := by
  intro a b hab
  simp only [orbitSq]
  have hw2 : 0 < 4 * ‖w‖ ^ 2 := by positivity
  set r := Real.sqrt (a ^ 2 + 4 * ‖w‖ ^ 2)
  set r' := Real.sqrt (b ^ 2 + 4 * ‖w‖ ^ 2)
  have e1 : r ^ 2 = a ^ 2 + 4 * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have e2 : r' ^ 2 = b ^ 2 + 4 * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have g1 : |a| < r := abs_lt_of_sq_lt_sq (by linarith) (Real.sqrt_nonneg _)
  have g2 : |b| < r' := abs_lt_of_sq_lt_sq (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨a1, a2⟩ := abs_lt.1 g1
  obtain ⟨b1, b2⟩ := abs_lt.1 g2
  by_contra hle
  rw [not_lt] at hle
  have : (b - a) * (r + r') ≤ (r - r') * (r + r') :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [abs_nonneg a, abs_nonneg b])
  nlinarith

theorem bandRadius_neg_three : bandRadius (-3) = 1 := by
  have h : orbitSq (1 - boxWidth ^ 2, (boxWidth : ℂ)) = 1 := by
    rw [orbitSq, Complex.norm_real, Real.norm_of_nonneg boxWidth_pos.le,
      show (1 - boxWidth ^ 2) ^ 2 + 4 * boxWidth ^ 2 = (1 + boxWidth ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    ring
  rw [bandRadius, bandHeight_neg_three, one_mul, h, Real.sqrt_one]

theorem boxWidth_ne_zero : (boxWidth : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 boxWidth_pos.ne'

theorem bandRadius_strictMonoOn : StrictMonoOn bandRadius (Ici (-3)) := by
  intro a ha b _ hab
  refine Real.sqrt_lt_sqrt (orbitSq_bounds _).1 (orbitSq_strictMono boxWidth_ne_zero ?_)
  exact mul_lt_mul_of_pos_right (bandHeight_strictMono hab) (by norm_num [boxWidth])

theorem one_le_bandRadius {l : ℝ} (h : -3 ≤ l) : 1 ≤ bandRadius l :=
  bandRadius_neg_three ▸ bandRadius_strictMonoOn.monotoneOn self_mem_Ici h h

theorem bandRadius_lt_two {l : ℝ} (h : -3 ≤ l) (h' : l ≤ 0) : bandRadius l < 2 := by
  rw [bandRadius, Real.sqrt_lt' two_pos]
  have hY := bandHeight_le h'
  have hY0 : 1 ≤ bandHeight l := bandHeight_neg_three ▸ bandHeight_strictMono.monotone h
  simp only [orbitSq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos boxWidth_pos]
  simp only [boxWidth]
  set H := bandHeight l * (1 - (1 / 8 : ℝ) ^ 2)
  have hr : Real.sqrt (H ^ 2 + 4 * (1 / 8 : ℝ) ^ 2) ≤ H + 1 / 4 := by
    rw [Real.sqrt_le_left (by simp only [H]; nlinarith)]
    simp only [H]
    nlinarith
  simp only [H] at hr ⊢
  nlinarith

theorem bandShift_mem (l : ℝ) : bandShift l ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem bandShift_mono : Monotone bandShift := fun a b h =>
  smoothTransition.monotone (by linarith)

theorem bandShift_neg_three : bandShift (-3) = 0 :=
  smoothTransition.zero_of_nonpos (by norm_num)

theorem bandGrowth_mem {l : ℝ} (h : -3 ≤ l) (h' : l ≤ 0) :
    bandRadius l ≤ bandGrowth l ∧ bandGrowth l ≤ 2 := by
  obtain ⟨h0, h1⟩ := bandShift_mem l
  have := bandRadius_lt_two h h'
  simp only [bandGrowth]
  constructor <;> nlinarith

theorem bandGrowth_le {a b : ℝ} (ha : -3 ≤ a) (hab : a ≤ b) (hb : b ≤ 0) :
    bandGrowth a ≤ bandGrowth b := by
  simp only [bandGrowth]
  have h1 := bandShift_mono hab
  have h2 := bandRadius_strictMonoOn.monotoneOn ha (ha.trans hab) hab
  have h3 := bandRadius_lt_two (ha.trans hab) hb
  nlinarith [(bandShift_mem b).2]

theorem one_lt_bandGrowth {l : ℝ} (h : -3 < l) (h' : l ≤ 0) : 1 < bandGrowth l :=
  lt_of_lt_of_le (bandRadius_neg_three ▸ bandRadius_strictMonoOn self_mem_Ici h.le h)
    (bandGrowth_mem h.le h').1

theorem bandGrowth_neg_three : bandGrowth (-3) = 1 := by
  rw [bandGrowth, bandShift_neg_three, bandRadius_neg_three]
  norm_num

/-- The straight position dominates the radial one. -/
theorem radial_le_straight {l φ : ℝ} (h : -3 ≤ l) (h' : l ≤ 0) :
    -4 + bandGrowth l * Real.cos φ ≤ 2 * l / 3 := by
  obtain ⟨h1, h2⟩ := bandGrowth_mem h h'
  nlinarith [one_le_bandRadius h, Real.cos_le_one φ]

theorem bandPlace_zero (φ : ℝ) : bandPlace 0 φ = 0 := by
  rw [bandPlace, show bandShift 0 = 1 from smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- Along a horizontal line the left half advances. -/
theorem bandPlace_lt {a b φ ψ : ℝ} (ha : -3 ≤ a) (hab : a < b) (hb : b ≤ 0)
    (hφ : 0 ≤ Real.cos φ) (hψ : 0 ≤ Real.cos ψ)
    (hs : bandGrowth a * Real.sin φ = bandGrowth b * Real.sin ψ) :
    bandPlace a φ < bandPlace b ψ := by
  obtain ⟨hga, -⟩ := bandGrowth_mem ha (hab.le.trans hb)
  have hga0 : 0 ≤ bandGrowth a := by linarith [one_le_bandRadius ha]
  have hg : bandGrowth a ≤ bandGrowth b := bandGrowth_le ha hab.le hb
  have hsq : ∀ g θ : ℝ, (g * Real.cos θ) ^ 2 = g ^ 2 - (g * Real.sin θ) ^ 2 := fun g θ => by
    linear_combination g ^ 2 * Real.sin_sq_add_cos_sq θ
  have hcos : bandGrowth a * Real.cos φ ≤ bandGrowth b * Real.cos ψ := by
    refine (sq_le_sq₀ (mul_nonneg hga0 hφ) (mul_nonneg (hga0.trans hg) hψ)).1 ?_
    rw [hsq, hsq, hs]
    nlinarith
  have hM := radial_le_straight (φ := φ) ha (hab.le.trans hb)
  simp only [bandPlace]
  have h1 := bandShift_mono hab.le
  obtain ⟨hb0, hb1⟩ := bandShift_mem b
  rcases hb0.eq_or_lt with e | e
  · have e' : bandShift a = 0 := le_antisymm (h1.trans e.symm.le) (bandShift_mem a).1
    have hlt : bandGrowth a < bandGrowth b := by
      simp only [bandGrowth, e', ← e]
      linarith [bandRadius_strictMonoOn ha (ha.trans hab.le) hab]
    have : bandGrowth a * Real.cos φ < bandGrowth b * Real.cos ψ := by
      refine (sq_lt_sq₀ (mul_nonneg hga0 hφ) (mul_nonneg (hga0.trans hg) hψ)).1 ?_
      rw [hsq, hsq, hs]
      nlinarith
    rw [e', ← e]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hM),
      mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hcos), mul_pos e (sub_pos.2 hab)]

theorem bandPlace_neg {l φ : ℝ} (h : -3 ≤ l) (h' : l < 0) (hφ : 0 ≤ Real.cos φ) :
    bandPlace l φ < 0 := by
  obtain ⟨hg, hg2⟩ := bandGrowth_mem h h'.le
  have := mul_le_mul hg2 (Real.cos_le_one φ) hφ (by norm_num)
  obtain ⟨h0, h1⟩ := bandShift_mem l
  simp only [bandPlace]
  nlinarith

theorem bandPoint_re_of_pos {l φ : ℝ} (h : 0 < l) :
    (bandPoint l φ).re = -bandPlace (-l) φ :=
  if_neg (not_le.2 h)

/-- **The strip is embedded.** -/
theorem bandPoint_injective {a b φ ψ : ℝ} (ha : a ∈ Icc (-3 : ℝ) 3) (hb : b ∈ Icc (-3 : ℝ) 3)
    (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) (hψ : ψ ∈ Ioo (-(π / 2)) (π / 2))
    (h : bandPoint a φ = bandPoint b ψ) : a = b ∧ φ = ψ := by
  have hcφ := (Real.cos_pos_of_mem_Ioo hφ).le
  have hcψ := (Real.cos_pos_of_mem_Ioo hψ).le
  have hre : (bandPoint a φ).re = (bandPoint b ψ).re := by rw [h]
  have him : bandGrowth (-|a|) * Real.sin φ = bandGrowth (-|b|) * Real.sin ψ := by
    have := congrArg Complex.im h
    simp only [bandPoint] at this
    linarith
  have hab : a = b := by
    rcases le_or_gt a 0 with h1 | h1 <;> rcases le_or_gt b 0 with h2 | h2
    · simp only [bandPoint, if_pos h1, if_pos h2] at hre
      rw [abs_of_nonpos h1, abs_of_nonpos h2, neg_neg, neg_neg] at him
      rcases lt_trichotomy a b with hlt | e | hlt
      · exact absurd hre (bandPlace_lt ha.1 hlt h2 hcφ hcψ him).ne
      · exact e
      · exact absurd hre.symm (bandPlace_lt hb.1 hlt h1 hcψ hcφ him.symm).ne
    · simp only [bandPoint, if_pos h1, if_neg (not_le.2 h2)] at hre
      have hneg := bandPlace_neg (l := -b) (by linarith [hb.2]) (by linarith) hcψ
      rcases h1.eq_or_lt with rfl | h1
      · rw [bandPlace_zero] at hre; linarith
      · linarith [bandPlace_neg ha.1 h1 hcφ]
    · simp only [bandPoint, if_neg (not_le.2 h1), if_pos h2] at hre
      have hneg := bandPlace_neg (l := -a) (by linarith [ha.2]) (by linarith) hcφ
      rcases h2.eq_or_lt with rfl | h2
      · rw [bandPlace_zero] at hre; linarith
      · linarith [bandPlace_neg hb.1 h2 hcψ]
    · simp only [bandPoint, if_neg (not_le.2 h1), if_neg (not_le.2 h2), neg_inj] at hre
      rw [abs_of_pos h1, abs_of_pos h2] at him
      rcases lt_trichotomy (-a) (-b) with hlt | e | hlt
      · exact absurd hre (bandPlace_lt (by linarith [ha.2]) hlt (by linarith) hcφ hcψ him).ne
      · linarith
      · exact absurd hre.symm
          (bandPlace_lt (by linarith [hb.2]) hlt (by linarith) hcψ hcφ him.symm).ne
  subst hab
  have hg : 0 < bandGrowth (-|a|) := by
    have hl : -3 ≤ -|a| := by linarith [abs_le.2 ⟨ha.1, ha.2⟩]
    linarith [one_le_bandRadius hl, (bandGrowth_mem hl (by simp)).1]
  exact ⟨rfl, Real.injOn_sin (Ioo_subset_Icc_self hφ) (Ioo_subset_Icc_self hψ)
    (mul_left_cancel₀ hg.ne' him)⟩

/-- The strip stays outside the unit disc about `-4`, reaching it only at its end. -/
theorem one_le_norm_bandPoint {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) (hφ : 0 ≤ Real.cos φ) :
    1 ≤ ‖bandPoint l φ + 4‖ ∧ (‖bandPoint l φ + 4‖ = 1 → l = -3) := by
  have him : (bandPoint l φ + 4).im = -(bandGrowth (-|l|) * Real.sin φ) := by simp [bandPoint]
  rcases le_or_gt l 0 with h | h
  · have hre : (bandPoint l φ + 4).re = bandPlace l φ + 4 := by simp [bandPoint, h]
    rw [abs_of_nonpos h, neg_neg] at him
    have hg : 1 ≤ bandGrowth l := (one_le_bandRadius hl.1).trans (bandGrowth_mem hl.1 h).1
    have hge : bandGrowth l * Real.cos φ ≤ bandPlace l φ + 4 := by
      simp only [bandPlace]
      nlinarith [mul_nonneg (bandShift_mem l).1
        (sub_nonneg.2 (radial_le_straight (φ := φ) hl.1 h))]
    have hsq : bandGrowth l ^ 2 ≤ ‖bandPoint l φ + 4‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have h0 : 0 ≤ bandGrowth l * Real.cos φ := mul_nonneg (by linarith) hφ
      nlinarith [Real.sin_sq_add_cos_sq φ, mul_le_mul hge hge h0 (h0.trans hge)]
    have hle := (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 hsq
    refine ⟨hg.trans hle, fun e => ?_⟩
    by_contra hne
    linarith [one_lt_bandGrowth (lt_of_le_of_ne hl.1 (Ne.symm hne)) h]
  · have hre : (bandPoint l φ + 4).re = -bandPlace (-l) φ + 4 := by
      simp [bandPoint, not_le.2 h]
    have := bandPlace_neg (l := -l) (by linarith [hl.2]) (by linarith) hφ
    have h4 : 4 < ‖bandPoint l φ + 4‖ :=
      lt_of_lt_of_le (by rw [hre]; linarith) (Complex.re_le_norm _)
    exact ⟨by linarith, fun e => by linarith⟩

theorem bandPoint_neg (l φ : ℝ) (h : l ≠ 0) :
    bandPoint (-l) φ = -(starRingEnd ℂ) (bandPoint l φ) := by
  refine Complex.ext ?_ ?_ <;> simp only [bandPoint, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, abs_neg, neg_neg]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_neg (by linarith), if_pos h'.le]
  · rw [if_pos (by linarith), if_neg (not_le.2 h'), neg_neg]

theorem norm_four_sub_bandPoint {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) (hφ : 0 ≤ Real.cos φ) :
    1 ≤ ‖4 - bandPoint l φ‖ ∧ (‖4 - bandPoint l φ‖ = 1 → l = 3) := by
  rcases eq_or_ne l 0 with rfl | h
  · have : (4 - bandPoint 0 φ).re = 4 := by simp [bandPoint, bandPlace_zero]
    have h4 : 4 ≤ ‖4 - bandPoint 0 φ‖ := this.symm.le.trans (Complex.re_le_norm _)
    exact ⟨by linarith, fun e => by linarith⟩
  have e : ‖4 - bandPoint l φ‖ = ‖bandPoint (-l) φ + 4‖ := by
    rw [bandPoint_neg l φ h, ← Complex.norm_conj]
    simp [sub_eq_neg_add, Complex.conj_ofNat]
  obtain ⟨h1, h2⟩ := one_le_norm_bandPoint (l := -l)
    (φ := φ) ⟨by linarith [hl.2], by linarith [hl.1]⟩ hφ
  exact ⟨e ▸ h1, fun e' => by linarith [h2 (e ▸ e')]⟩

theorem bandScale_pos {l : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) : 0 < bandScale l := by
  have hl' : -3 ≤ -|l| := by linarith [abs_le.2 ⟨hl.1, hl.2⟩]
  obtain ⟨h0, h1⟩ := bandShift_mem (-|l|)
  have hA : 0 < boxWidth / bandRadius (-|l|) :=
    div_pos boxWidth_pos (by linarith [one_le_bandRadius hl'])
  have := boxWidth_pos
  simp only [bandScale]
  rcases h0.eq_or_lt with e | e
  · rw [← e]; linarith
  · nlinarith [mul_pos e boxWidth_pos]

theorem norm_bandMap_snd_le {n : ℤ} {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) {e : ℂ} (he : ‖e‖ ≤ 1) :
    ‖(bandMap n ((l, φ), e)).2‖ ≤ boxWidth := by
  have hl' : -3 ≤ -|l| := by linarith [abs_le.2 ⟨hl.1, hl.2⟩]
  obtain ⟨h0, h1⟩ := bandShift_mem (-|l|)
  have hA : boxWidth / bandRadius (-|l|) ≤ boxWidth :=
    div_le_self boxWidth_pos.le (one_le_bandRadius hl')
  simp only [bandMap, bandTurn, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Real.norm_of_nonneg (bandScale_pos hl).le]
  refine le_trans (mul_le_of_le_one_right (bandScale_pos hl).le he) ?_
  simp only [bandScale]
  nlinarith [boxWidth_pos]

/-- **The thickened band is embedded.** -/
theorem bandMap_injective {n : ℤ} {z z' : (ℝ × ℝ) × ℂ}
    (hz : z.1 ∈ Icc (-3 : ℝ) 3 ×ˢ Ioo (-(π / 2)) (π / 2))
    (hz' : z'.1 ∈ Icc (-3 : ℝ) 3 ×ˢ Ioo (-(π / 2)) (π / 2))
    (h : bandMap n z = bandMap n z') : z = z' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨e1, e2⟩ := bandPoint_injective hz.1 hz'.1 hz.2 hz'.2 h1
  obtain ⟨⟨l, φ⟩, e⟩ := z
  obtain ⟨⟨l', φ'⟩, e'⟩ := z'
  obtain rfl : l = l' := e1
  obtain rfl : φ = φ' := e2
  simp only [bandMap] at h2
  exact Prod.ext rfl (mul_left_cancel₀ (Complex.exp_ne_zero _)
    (smul_right_injective ℂ (bandScale_pos hz.1).ne' h2))

theorem bandMap_neg_three (n : ℤ) (φ : ℝ) (e : ℂ) : bandMap n ((-3, φ), e) =
    (-4 + Complex.exp ((-φ : ℝ) * Complex.I),
      boxWidth • (Complex.I * Complex.exp ((-(n * φ) : ℝ) * Complex.I) * e)) := by
  have hσ : smoothTransition ((-3 : ℝ) + 1 / 2) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have h3 : -|(-3 : ℝ)| = -3 := by norm_num
  refine Prod.ext ?_ ?_
  · refine Complex.ext ?_ ?_
    · simp [bandMap, bandPoint, bandPlace, bandShift_neg_three, bandGrowth_neg_three,
        Complex.exp_re]
    · simp [bandMap, bandPoint, bandGrowth_neg_three, Complex.exp_im]
  · simp only [bandMap, bandTurn, bandScale, h3, bandShift_neg_three, bandRadius_neg_three, hσ,
      mul_zero, sub_zero, one_mul, div_one, zero_mul, add_zero]
    congr 2
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, neg_mul, Complex.exp_neg]
    rfl

theorem bandMap_three (n : ℤ) (φ : ℝ) (e : ℂ) : bandMap n ((3, φ), e) =
    (4 - Complex.exp ((φ : ℝ) * Complex.I),
      boxWidth • (-Complex.I * Complex.exp ((n * φ : ℝ) * Complex.I) * e)) := by
  have hσ : smoothTransition ((3 : ℝ) + 1 / 2) = 1 := smoothTransition.one_of_one_le (by norm_num)
  have h3 : -|(3 : ℝ)| = -3 := by norm_num
  refine Prod.ext ?_ ?_
  · refine Complex.ext ?_ ?_
    · simp [bandMap, bandPoint, bandPlace, bandShift_neg_three, bandGrowth_neg_three,
        Complex.exp_ofReal_mul_I_re, show ¬ (3 : ℝ) ≤ 0 by norm_num]
      ring
    · simp [bandMap, bandPoint, bandGrowth_neg_three, Complex.exp_ofReal_mul_I_im]
  · simp only [bandMap, bandTurn, bandScale, h3, bandShift_neg_three, bandRadius_neg_three, hσ,
      mul_one, sub_zero, one_mul, div_one, zero_mul, add_zero]
    congr 2
    rw [show ((1 - 2 : ℝ) * (π / 2 - n * φ)) = n * φ - π / 2 by ring]
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
    ring

theorem continuousOn_bandMap (n : ℤ) :
    ContinuousOn (bandMap n) ((Icc (-3 : ℝ) 3 ×ˢ univ) ×ˢ univ) := by
  have h1 : Continuous bandShift := smoothTransition.continuous.comp (by fun_prop)
  have h2 : Continuous bandRadius := by
    unfold bandRadius bandHeight
    have := continuous_orbitSq
    fun_prop
  have h3 : Continuous bandGrowth := by unfold bandGrowth; fun_prop
  have hp : Continuous fun z : ℝ × ℝ => bandPlace z.1 z.2 := by unfold bandPlace; fun_prop
  have hre : Continuous fun z : ℝ × ℝ =>
      if z.1 ≤ 0 then bandPlace z.1 z.2 else -bandPlace (-z.1) z.2 :=
    Continuous.if_le hp (hp.comp (continuous_fst.neg.prodMk continuous_snd)).neg continuous_fst
      continuous_const fun z hz => by simp [hz, bandPlace_zero]
  have hpt : Continuous fun z : ℝ × ℝ => bandPoint z.1 z.2 := by
    have : (fun z : ℝ × ℝ => bandPoint z.1 z.2) = fun z =>
        ((if z.1 ≤ 0 then bandPlace z.1 z.2 else -bandPlace (-z.1) z.2 : ℝ) : ℂ) +
          ((-(bandGrowth (-|z.1|) * Real.sin z.2) : ℝ) : ℂ) * Complex.I := by
      funext z
      apply Complex.ext <;> simp [bandPoint, Complex.sin_ofReal_re]
    rw [this]
    fun_prop
  have hs : ContinuousOn bandScale (Icc (-3 : ℝ) 3) := by
    have ha : Continuous fun l : ℝ => -|l| := by fun_prop
    refine (((continuous_const.sub (h1.comp ha)).continuousOn.mul (continuousOn_const.div
      (h2.comp ha).continuousOn fun l hl => ?_)).add
        ((h1.comp ha).mul continuous_const).continuousOn)
    have := one_le_bandRadius (l := -|l|) (by linarith [abs_le.2 ⟨hl.1, hl.2⟩])
    exact ne_of_gt (show (0 : ℝ) < bandRadius (-|l|) by linarith)
  have ht : Continuous fun z : ℝ × ℝ => bandTurn n z.1 z.2 := by unfold bandTurn; fun_prop
  exact (hpt.comp continuous_fst).continuousOn.prodMk ((hs.comp continuous_fst.fst.continuousOn
    fun z hz => hz.1.1).smul ((ht.comp continuous_fst).mul continuous_snd).continuousOn)

end

end StageHandle

end DiscEmbedding
