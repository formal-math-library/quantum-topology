/-
The rim of the kinky handle in the plane of the cap.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkEmbedding

/-!
# The rim of a kinky handle in a self-plumbed disc

On the attaching edge of the twisted child the handle less the child runs round the two unit discs
about `-4` and `4` and along the sides of the band, with fibres turning twice.  The outline is
met once by every ray from `0`; the discs and the band lie inside it.

## Main definitions

* `DiscEmbedding.StageHandle.kinkRimPoint`, `DiscEmbedding.StageHandle.kinkRimFrame`: the places and
  fibre frames along the edge.

## Main results

* `DiscEmbedding.StageHandle.comp_stagePlace_edge`: the reading of the edge.
* `DiscEmbedding.StageHandle.eq_of_kinkRimPoint_eq_smul`: rays meet the outline once.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

open Classical in
/-- The place of a point of the edge in the plane of the cap. -/
def kinkRimPoint (p : ℝ × ℝ × ℝ) : ℂ :=
  if SaddleBlock.swap p ∈ outerA then bandPoint (bandCoord p).1 (bandCoord p).2
  else if 0 < p.2.1 then -4 + conj (stripPhase p) else 4 - stripPhase p

open Classical in
/-- The frame of the fibre at a point of the edge. -/
def kinkRimFrame (n : ℤ) (p : ℝ × ℝ × ℝ) : ℂ :=
  if SaddleBlock.swap p ∈ outerA then
    bandScale (bandCoord p).1 • bandTurn n (bandCoord p).1 (bandCoord p).2
  else if 0 < p.2.1 then boxWidth • (Complex.I * conj (stripPhase p) ^ n)
  else boxWidth • (Complex.I * (-stripPhase p) ^ n)

/-- The cosine of the angle of the band at the unit discs. -/
def endCos : ℝ := Real.cos (Real.arctan 4)

theorem endCos_spec : 4 / 17 < endCos ∧ endCos < 1 / 4 ∧ 17 * endCos ^ 2 = 1 ∧
    Real.sin (Real.arctan 4) = 4 * endCos := by
  have h0 : 0 < endCos := Real.cos_arctan_pos 4
  have h1 : endCos ^ 2 = 1 / 17 := by
    rw [endCos, Real.cos_sq_arctan]
    norm_num
  refine ⟨by nlinarith, by nlinarith, by linarith, ?_⟩
  have := Real.tan_arctan 4
  rw [Real.tan_eq_sin_div_cos] at this
  exact (div_eq_iff h0.ne').1 this

/-- The band or an end of the lower strip. -/
theorem edge_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    (SaddleBlock.swap p ∈ outerA ∧ |p.1| = 1) ∨
      (SaddleBlock.swap p ∉ outerA ∧ p ∈ edgeA) := by
  by_cases h : SaddleBlock.swap p ∈ outerA
  · refine Or.inl ⟨h, ?_⟩
    rcases hp with hp | hp
    · obtain ⟨he, hx, -⟩ := square_ends hp.1.1 h
      have hz : p.2.2 = 0 := congrArg (fun q => q.2.2) he
      exact le_antisymm hx (by linarith [hp.1.2])
    · exact hp.2
  · exact Or.inr ⟨h, hp.resolve_right fun hp => h hp.1⟩

theorem stripPhase_re_le {p : ℝ × ℝ × ℝ} (hp : p ∈ outerA) : (stripPhase p).re ≤ endCos := by
  have h := (bandCoord_mem (p := SaddleBlock.swap p) (by rwa [SaddleBlock.swap_swap])).1
  simp only [bandCoord, SaddleBlock.swap_swap] at h
  have hd : 0 < Real.pi - Real.arctan 4 := by
    linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos hd, div_le_iff₀ hd] at h
  set z := -stripPhase p with hz
  have hn : ‖z‖ = 1 := by rw [hz, norm_neg, norm_stripPhase hp.1]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hc : Real.cos (Real.pi - Real.arctan 4) ≤ Real.cos |z.arg| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [arctan_four_pos]) (by linarith)
  rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hz0, hn, div_one, hz, Complex.neg_re] at hc
  exact neg_le_neg_iff.1 hc

theorem kinkRimPoint_band {p : ℝ × ℝ × ℝ} (h : SaddleBlock.swap p ∈ outerA) :
    kinkRimPoint p = bandPoint (bandCoord p).1 (bandCoord p).2 := if_pos h

theorem kinkRimFrame_band (n : ℤ) {p : ℝ × ℝ × ℝ} (h : SaddleBlock.swap p ∈ outerA) :
    kinkRimFrame n p = bandScale (bandCoord p).1 • bandTurn n (bandCoord p).1 (bandCoord p).2 :=
  if_pos h

theorem neg_zpow_sense {n : ℤ} (hn : n = 1 ∨ n = -1) (z : ℂ) : (-z) ^ n = -z ^ n :=
  Odd.neg_zpow (by rcases hn with rfl | rfl <;> decide) z

theorem conj_zpow_sense {n : ℤ} (hn : n = 1 ∨ n = -1) {z : ℂ} (hz : ‖z‖ = 1) :
    conj z ^ n = if n = 1 then conj z else z := by
  rcases hn with rfl | rfl
  · simp
  · rw [zpow_neg_one, ← Complex.inv_eq_conj hz, inv_inv, if_neg (by norm_num)]

/-- **The reading of the edge.** -/
theorem comp_stagePlace_edge {X : Type*} [TopologicalSpace X] {n : ℤ} (hn : n = 1 ∨ n = -1)
    {K : ℂ × ℂ → X} (hK : IsPlumbed n K) {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) {e : ℂ} (he : ‖e‖ ≤ 1) :
    K (stagePlace n (p, e)) = K (kinkRimPoint p, kinkRimFrame n p * e) := by
  rcases edge_cases hp with ⟨hb, -⟩ | ⟨hb, hA⟩
  · have hband : bandMap n (bandCoord p, e) = (kinkRimPoint p, kinkRimFrame n p * e) := by
      rw [kinkRimPoint_band hb, kinkRimFrame_band n hb, smul_mul_assoc]
      rfl
    rw [← hband, stagePlace]
    split_ifs with hA
    · obtain ⟨g1, g2⟩ := norm_boxStage_le hn hA he
      rcases bandMap_end hn hA hb e with h | h <;> rw [h]
      exact hK.plumbed _ g1 g2
    · rfl
  · have hs : p ∈ stripA := hA.1.1
    have hα := norm_stripPhase hs
    obtain ⟨g1, g2⟩ := norm_boxStage_le hn hs he
    rw [stagePlace, if_pos (show ((p, e) : (ℝ × ℝ × ℝ) × ℂ).1 ∈ stripA from hs)]
    rcases (abs_eq zero_le_one).1 hA.2 with hy | hy
    · congr 1
      simp only [kinkRimPoint, kinkRimFrame, if_neg hb, hy, zero_lt_one, if_true, boxStage,
        boxHeight_one,
        stageLevel_end abs_one, boxPoint_one, boxFibre_square hn, boxPlace, boxTurn, mul_one,
        conj_zpow_sense hn hα]
      rcases hn with rfl | rfl
      · simp only [fibreSign, if_true, map_mul, Complex.conj_conj, Complex.real_smul]
        exact Prod.ext rfl (by ring)
      · simp only [fibreSign, show ((-1 : ℤ) = 1) = False by norm_num, if_false, map_mul, map_neg,
          Complex.conj_conj, Complex.real_smul, Complex.conj_ofReal, Complex.conj_I]
        exact Prod.ext rfl (by ring)
    · refine (hK.plumbed _ g1 g2).trans (congrArg K ?_)
      simp only [kinkRimPoint, kinkRimFrame, if_neg hb, hy, show ¬(0 : ℝ) < -1 by norm_num,
        if_false,
        boxStage, boxHeight_neg, boxHeight_one, stageLevel_end (show |(-1 : ℝ)| = 1 by norm_num),
        boxPoint_neg_one, boxFibre_square hn, plumbMate, boxTurn, mul_one, neg_zpow_sense hn]
      rcases hn with rfl | rfl
      · simp only [fibreSign, if_true, sheetFlip, show decide ((1 : ℤ) = -1) = false from rfl,
          Bool.false_eq_true, if_false, map_neg, map_mul, Complex.conj_conj, zpow_one,
          Complex.real_smul]
        exact Prod.ext (by ring) (by ring)
      · simp only [fibreSign, show ((-1 : ℤ) = 1) = False by norm_num, if_false, sheetFlip,
          decide_true, if_true, map_mul, map_neg, Complex.conj_conj, Complex.real_smul,
          Complex.conj_ofReal, Complex.conj_I, zpow_neg_one, Complex.inv_eq_conj hα]
        exact Prod.ext (by ring) (by ring)

theorem kinkRimPoint_mem_domain {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) : ‖kinkRimPoint p‖ ≤ 6 := by
  rcases edge_cases hp with ⟨hb, -⟩ | ⟨hb, hA⟩
  · rw [kinkRimPoint_band hb]
    exact norm_bandPoint_le (bandCoord_mem hb).1 (Real.cos_pos_of_mem_Ioo (bandCoord_mem hb).2).le
  · have hα := norm_stripPhase hA.1.1
    simp only [kinkRimPoint, if_neg hb]
    split_ifs
    · refine (norm_add_le _ _).trans ?_
      rw [norm_neg, Complex.norm_conj, hα, Complex.norm_ofNat]
      norm_num
    · refine (norm_sub_le _ _).trans ?_
      rw [hα, Complex.norm_ofNat]
      norm_num

theorem kinkRimFrame_spec (n : ℤ) {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    0 < ‖kinkRimFrame n p‖ ∧ ‖kinkRimFrame n p‖ ≤ boxWidth := by
  rcases edge_cases hp with ⟨hb, -⟩ | ⟨hb, hA⟩
  · have hl := (bandCoord_mem hb).1
    have h : ‖kinkRimFrame n p‖ = bandScale (bandCoord p).1 := by
      rw [kinkRimFrame_band n hb, norm_smul, Real.norm_of_nonneg (bandScale_pos hl).le, bandTurn,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨h ▸ bandScale_pos hl, ?_⟩
    have := norm_bandMap_snd_le (n := n) (φ := (bandCoord p).2) hl norm_one.le
    rwa [bandMap, mul_one, ← kinkRimFrame_band n hb] at this
  · have hα := norm_stripPhase hA.1.1
    have h : ‖kinkRimFrame n p‖ = boxWidth := by
      simp only [kinkRimFrame, if_neg hb]
      split_ifs <;> simp [hα, norm_zpow, abs_of_pos boxWidth_pos]
    exact ⟨h ▸ boxWidth_pos, h.le⟩

theorem continuousOn_rim (n : ℤ) (hn : n = 1 ∨ n = -1) :
    ContinuousOn kinkRimPoint edge ∧ ContinuousOn (kinkRimFrame n) edge := by
  set A := edge ∩ SaddleBlock.swap ⁻¹' outerA
  have hou : IsClosed outerA :=
    isClosed_stripA.inter (isClosed_le (continuous_snd.snd.add continuous_const) continuous_fst.abs)
  have heA : IsClosed edgeA := hou.inter (isClosed_eq continuous_snd.fst.abs continuous_const)
  have hA : IsClosed A := isCompact_edge.isClosed.inter (hou.preimage SaddleBlock.continuous_swap)
  have hB : ∀ y : ℝ, IsClosed (edgeA ∩ {p | p.2.1 = y}) := fun y =>
    heA.inter (isClosed_eq continuous_snd.fst continuous_const)
  have hcov : edge ⊆ A ∪ (edgeA ∩ {p | p.2.1 = 1}) ∪ (edgeA ∩ {p | p.2.1 = -1}) := fun p hp => by
    rcases edge_cases hp with ⟨hb, -⟩ | ⟨-, hA⟩
    · exact Or.inl (Or.inl ⟨hp, hb⟩)
    · exact (abs_eq zero_le_one).1 hA.2 |>.elim (fun h => Or.inl (Or.inr ⟨hA, h⟩))
        fun h => Or.inr ⟨hA, h⟩
  have hpts : ∀ p ∈ edgeA, SaddleBlock.swap p ∈ outerA →
      bandCoord p = (-3 * p.2.1, -Real.arctan (4 * p.1)) ∧
        stripPhase p = Complex.exp ((-Real.arctan (4 * p.1) : ℝ) * Complex.I) := by
    intro p hp hb
    obtain ⟨he, hx, hy⟩ := square_ends hp.1.1 hb
    rw [he]
    exact ⟨bandCoord_end hy, stripPhase_eq_exp hx hy.le⟩
  have hconj : ∀ t : ℝ, conj (Complex.exp (t * Complex.I)) = Complex.exp ((-t : ℝ) * Complex.I) :=
    fun t => by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
  have hz : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) ^ n =
      Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) := fun t => by
    rw [← Complex.exp_int_mul]
    push_cast
    ring_nf
  -- the two ends of the lower strip
  have hend : ∀ p ∈ edgeA,
      (p.2.1 = 1 → kinkRimPoint p = -4 + conj (stripPhase p) ∧
        kinkRimFrame n p = boxWidth • (Complex.I * conj (stripPhase p) ^ n)) ∧
      (p.2.1 = -1 → kinkRimPoint p = 4 - stripPhase p ∧
        kinkRimFrame n p = boxWidth • (Complex.I * (-stripPhase p) ^ n)) := by
    intro p hp
    by_cases hb : SaddleBlock.swap p ∈ outerA
    · obtain ⟨h1, h2⟩ := hpts p hp hb
      set φ := -Real.arctan (4 * p.1)
      constructor <;> intro hy <;> rw [kinkRimPoint_band hb, kinkRimFrame_band n hb, h1, h2, hy]
      · rw [mul_one]
        have he := bandMap_neg_three n φ 1
        rw [bandMap, mul_one, mul_one] at he
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
        simp only at e1 e2
        rw [e1, e2, hconj, hz]
        exact ⟨rfl, by push_cast; ring_nf⟩
      · rw [mul_neg_one, neg_neg]
        have he := bandMap_three n φ 1
        rw [bandMap, mul_one, mul_one] at he
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
        simp only at e1 e2
        rw [e1, e2, neg_zpow_sense hn, hz, mul_neg, neg_mul]
        exact ⟨rfl, by ring_nf⟩
    · constructor <;> intro hy <;>
        simp only [kinkRimPoint, kinkRimFrame, if_neg hb, hy, zero_lt_one, if_true,
          show ¬(0 : ℝ) < -1 by norm_num, if_false, and_self]
  have hph : ContinuousOn stripPhase edgeA := continuousOn_stripPhase.mono fun _ hp => hp.1.1
  have hne : ∀ p ∈ edgeA, stripPhase p ≠ 0 := fun p hp => norm_ne_zero_iff.1 (by
    rw [norm_stripPhase hp.1.1]; exact one_ne_zero)
  have hbc : ContinuousOn bandCoord A := continuousOn_bandCoord.mono inter_subset_right
  have hbm : ContinuousOn (fun p => bandMap n (bandCoord p, 1)) A :=
    (continuousOn_bandMap n).comp (hbc.prodMk continuousOn_const) fun p hp =>
      ⟨⟨(bandCoord_mem hp.2).1, mem_univ _⟩, mem_univ _⟩
  have hc : ∀ p ∈ edgeA, conj (stripPhase p) ≠ 0 := fun p hp => (map_ne_zero _).2 (hne p hp)
  have key : ∀ (f : ℝ × ℝ × ℝ → ℂ), ContinuousOn f A →
      ContinuousOn f (edgeA ∩ {p | p.2.1 = 1}) → ContinuousOn f (edgeA ∩ {p | p.2.1 = -1}) →
      ContinuousOn f edge := fun f h1 h2 h3 =>
    ((h1.union_of_isClosed h2 hA (hB 1)).union_of_isClosed h3 (hA.union (hB 1)) (hB (-1))).mono hcov
  constructor <;> refine key _ ?_ ?_ ?_
  · exact hbm.fst.congr fun p hp => by rw [kinkRimPoint_band hp.2]; rfl
  · exact (continuousOn_const.add (Complex.continuous_conj.comp_continuousOn hph)).mono
      inter_subset_left |>.congr fun p hp => ((hend p hp.1).1 hp.2).1
  · exact (continuousOn_const.sub hph).mono inter_subset_left |>.congr fun p hp =>
      ((hend p hp.1).2 hp.2).1
  · exact hbm.snd.congr fun p hp => by rw [kinkRimFrame_band n hp.2]; simp [bandMap]
  · exact ((continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn hph).zpow₀ n
      fun p hp => Or.inl (hc p hp))).const_smul boxWidth).mono inter_subset_left
      |>.congr fun p hp => ((hend p hp.1).1 hp.2).2
  · exact ((continuousOn_const.mul (hph.neg.zpow₀ n
      fun p hp => Or.inl (neg_ne_zero.2 (hne p hp)))).const_smul boxWidth).mono inter_subset_left
      |>.congr fun p hp => ((hend p hp.1).2 hp.2).2

/-! ### Rays -/

/-- The half of the outline on the side of the first disc. -/
def leftOutline : Set ℂ :=
  {x | (‖x + 4‖ = 1 ∧ (x + 4).re ≤ endCos) ∨
    ∃ l ∈ Icc (-3 : ℝ) 0, ∃ φ, |φ| = Real.arctan 4 ∧ x = bandPoint l φ}

theorem kinkRimPoint_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    kinkRimPoint p ∈ leftOutline ∨ -conj (kinkRimPoint p) ∈ leftOutline := by
  rcases edge_cases hp with ⟨hb, hx⟩ | ⟨hb, hA⟩
  · rw [kinkRimPoint_band hb]
    have hφ : |(bandCoord p).2| = Real.arctan 4 := by
      show |-Real.arctan (4 * p.1)| = _
      rcases (abs_eq zero_le_one).1 hx with h | h <;>
        simp [h, Real.arctan_neg, abs_of_pos arctan_four_pos]
    obtain ⟨hl1, hl2⟩ := (bandCoord_mem hb).1
    rcases le_or_gt (bandCoord p).1 0 with h | h
    · exact Or.inl (Or.inr ⟨_, ⟨hl1, h⟩, _, hφ, rfl⟩)
    · exact Or.inr (Or.inr ⟨-(bandCoord p).1, ⟨by linarith, by linarith⟩, _, hφ,
        (bandPoint_neg _ _ h.ne').symm⟩)
  · have hα := norm_stripPhase hA.1.1
    have hre := stripPhase_re_le hA.1
    simp only [kinkRimPoint, if_neg hb]
    split_ifs with hy
    · refine Or.inl (Or.inl ?_)
      rw [show -4 + conj (stripPhase p) + 4 = conj (stripPhase p) by ring, Complex.norm_conj,
        Complex.conj_re]
      exact ⟨hα, hre⟩
    · refine Or.inr (Or.inl ?_)
      rw [show -conj (4 - stripPhase p) + 4 = conj (stripPhase p) by
        rw [map_sub, Complex.conj_ofNat]; ring, Complex.norm_conj, Complex.conj_re]
      exact ⟨hα, hre⟩

theorem bandPlace_bound {l φ : ℝ} (hl : -3 ≤ l) (hl' : l ≤ 0) :
    -4 + bandGrowth l * Real.cos φ ≤ bandPlace l φ := by
  simp only [bandPlace]
  nlinarith [mul_nonneg (bandShift_mem l).1 (sub_nonneg.2 (radial_le_straight (φ := φ) hl hl'))]

/-- Along a line of the band the left half advances. -/
theorem bandPlace_strictMono {a b φ : ℝ} (ha : -3 ≤ a) (hab : a < b) (hb : b ≤ 0)
    (hφ : 0 < Real.cos φ) : bandPlace a φ < bandPlace b φ := by
  have hM := radial_le_straight (φ := φ) ha (hab.le.trans hb)
  have hg := mul_le_mul_of_nonneg_right (bandGrowth_le ha hab.le hb) hφ.le
  have h1 := bandShift_mono hab.le
  obtain ⟨hb0, hb1⟩ := bandShift_mem b
  simp only [bandPlace]
  rcases hb0.eq_or_lt with e | e
  · have e' : bandShift a = 0 := le_antisymm (h1.trans e.symm.le) (bandShift_mem a).1
    have hlt : bandGrowth a < bandGrowth b := by
      simp only [bandGrowth, e', ← e]
      linarith [bandRadius_strictMonoOn ha (ha.trans hab.le) hab]
    rw [e', ← e]
    nlinarith [mul_lt_mul_of_pos_right hlt hφ]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hM),
      mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hg), mul_pos e (sub_pos.2 hab)]

/-- The coordinates of a side of the band on the left. -/
theorem side_spec {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 0) (hφ : |φ| = Real.arctan 4) :
    1 ≤ bandGrowth l ∧ (bandPoint l φ).re = bandPlace l (Real.arctan 4) ∧
      |(bandPoint l φ).im| = 4 * endCos * bandGrowth l ∧
      -4 + endCos * bandGrowth l ≤ (bandPoint l φ).re ∧ (bandPoint l φ).re ≤ 0 := by
  have hg : 1 ≤ bandGrowth l := (one_le_bandRadius hl.1).trans (bandGrowth_mem hl.1 hl.2).1
  have hre : (bandPoint l φ).re = bandPlace l (Real.arctan 4) := by
    simp only [bandPoint, if_pos hl.2, bandPlace]
    rw [show Real.cos φ = Real.cos (Real.arctan 4) by rw [← Real.cos_abs φ, hφ]]
  refine ⟨hg, hre, ?_, ?_, ?_⟩
  · show |-(bandGrowth (-|l|) * Real.sin φ)| = _
    rw [abs_of_nonpos hl.2, neg_neg, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ bandGrowth l)]
    have : |Real.sin φ| = Real.sin (Real.arctan 4) := by
      rcases abs_choice φ with h | h <;> rw [h] at hφ
      · rw [hφ, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi arctan_four_pos.le
          (by linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]))]
      · rw [← neg_neg φ, hφ, Real.sin_neg, abs_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi arctan_four_pos.le
          (by linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]))]
    rw [this, endCos_spec.2.2.2]
    ring
  · rw [hre, mul_comm]
    exact bandPlace_bound hl.1 hl.2
  · rw [hre]
    rcases hl.2.eq_or_lt with rfl | h
    · rw [bandPlace_zero]
    · exact (bandPlace_neg hl.1 h (Real.cos_arctan_pos 4).le).le

/-- Beyond a side of the band a ray does not meet the first disc. -/
theorem ray_disc {z : ℂ} {g k : ℝ} (hg : 1 ≤ g) (hk : 1 ≤ k) (hre : -4 + endCos * g ≤ z.re)
    (him : |z.im| = 4 * endCos * g) (hu : ‖k • z + 4‖ ≤ 1) : k = 1 ∧ ‖k • z + 4‖ = 1 := by
  obtain ⟨hc, hc', hcsq, -⟩ := endCos_spec
  set u := k • z + 4 with hudef
  have h1 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  have hi : u.im ^ 2 = (4 * endCos * (g * k)) ^ 2 := by
    have e : u.im = k * z.im := by simp [hudef]
    rw [e, mul_pow, ← sq_abs z.im, him]
    ring
  have hur : u.re = k * z.re + 4 := by simp [hudef]
  set G := g * k with hG
  have hG1 : k ≤ G := le_mul_of_one_le_left (by linarith) hg
  have hlow : 4 - 4 * k + endCos * G ≤ u.re := by
    rw [hur, hG]
    nlinarith [mul_le_mul_of_nonneg_left hre (show 0 ≤ k by linarith)]
  have hGsq : 16 * endCos ^ 2 * (G ^ 2 - 1) ≤ endCos ^ 2 - u.re ^ 2 := by nlinarith
  have hsq : u.re ^ 2 ≤ endCos ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg endCos) (show 0 ≤ G ^ 2 - 1 by nlinarith)]
  obtain ⟨hr1, hr2⟩ := abs_le.1 (abs_le_of_sq_le_sq hsq (by linarith))
  have hA : 16 * endCos * (G - 1) ≤ endCos - u.re := by
    have : 2 * endCos * (16 * endCos * (G - 1)) ≤ 2 * endCos * (endCos - u.re) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr2) (show 0 ≤ endCos - u.re by linarith),
        mul_nonneg (sq_nonneg endCos) (mul_nonneg (show 0 ≤ G - 1 by linarith)
          (show 0 ≤ G - 1 by linarith))]
    exact le_of_mul_le_mul_left this (by linarith)
  have hG0 : G = 1 := by
    by_contra hne
    nlinarith [mul_pos (show 0 < 17 * endCos - 4 by linarith)
      (show 0 < G - 1 by exact sub_pos.2 (lt_of_le_of_ne (hk.trans hG1) (Ne.symm hne)))]
  have hk1 : k = 1 := by linarith
  refine ⟨hk1, le_antisymm hu ?_⟩
  have he : u.re = endCos := by rw [hk1, hG0] at hlow; linarith
  have : (1 : ℝ) ≤ ‖u‖ ^ 2 := by rw [← h1, hi, hG0, he]; nlinarith
  nlinarith [norm_nonneg u]

/-- The arc is on the far side of the tangents from `0`. -/
theorem arc_far {x : ℂ} (h : ‖x + 4‖ = 1) (h' : (x + 4).re ≤ endCos) :
    15 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 + 8 * x.re + 15 = 0 := by
  have e := congrArg (· ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.re_ofNat, Complex.im_ofNat, add_zero] at e h'
  rw [Complex.sq_norm, Complex.normSq_apply]
  have := endCos_spec.2.1
  constructor <;> nlinarith

theorem eq_of_leftOutline_smul {x : ℂ} {k : ℝ} (hk : 1 ≤ k) (hx : x ∈ leftOutline)
    (hkx : k • x ∈ leftOutline) : k • x = x := by
  obtain ⟨hc, hc', hcsq, -⟩ := endCos_spec
  suffices k = 1 by rw [this, one_smul]
  rcases hx with ⟨h1, h1'⟩ | ⟨l, hl, φ, hφ, hx⟩ <;>
    rcases hkx with ⟨h2, h2'⟩ | ⟨l', hl', φ', hφ', hkx⟩
  · obtain ⟨f1, f2⟩ := arc_far h1 h1'
    obtain ⟨-, f4⟩ := arc_far h2 h2'
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ k), mul_pow, Complex.smul_re,
      smul_eq_mul] at f4
    have h0 : (k - 1) * (k * ‖x‖ ^ 2 - 15) = 0 := by linear_combination f4 - k * f2
    rcases mul_eq_zero.1 h0 with h | h <;> nlinarith
  · obtain ⟨hg, -, -, hlo, hle⟩ := side_spec hl' hφ'
    rw [← hkx, Complex.smul_re, smul_eq_mul] at hlo hle
    simp only [Complex.add_re, Complex.re_ofNat] at h1'
    by_contra hne
    have hk' : 1 < k := lt_of_le_of_ne hk (Ne.symm hne)
    nlinarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ endCos by linarith)]
  · obtain ⟨hg, -, him, hlo, -⟩ := side_spec hl hφ
    exact (ray_disc hg hk (hx ▸ hlo) (hx ▸ him) h2.le).1
  · obtain ⟨hg, hre, him, -, hle⟩ := side_spec hl hφ
    obtain ⟨hg', hre', him', -, hle'⟩ := side_spec hl' hφ'
    rw [← hx] at hre him hle
    rw [← hkx, Complex.smul_re, smul_eq_mul] at hre' hle'
    rw [← hkx, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ k), him]
      at him'
    rcases lt_trichotomy l l' with h | h | h
    · have := bandPlace_strictMono hl.1 h hl'.2 (Real.cos_arctan_pos 4)
      nlinarith
    · rw [← h] at him'
      have h0 : (k - 1) * (4 * endCos * bandGrowth l) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> nlinarith
    · have hle'' := bandGrowth_le hl'.1 h.le hl.2
      have hp : 0 < 4 * endCos * bandGrowth l := mul_pos (by linarith) (by linarith)
      have hq := mul_le_mul_of_nonneg_left hle'' (show 0 ≤ 4 * endCos by linarith)
      by_contra hne
      nlinarith [mul_pos hp (sub_pos.2 (lt_of_le_of_ne hk (Ne.symm hne)))]

theorem leftOutline_re {x : ℂ} (hx : x ∈ leftOutline) :
    x.re ≤ 0 ∧ (x.re = 0 → -conj x ∈ leftOutline) := by
  rcases hx with ⟨h, h'⟩ | ⟨l, hl, φ, hφ, rfl⟩
  · simp only [Complex.add_re, Complex.re_ofNat] at h'
    exact ⟨by linarith [endCos_spec.2.1], fun e => by linarith [endCos_spec.2.1]⟩
  · obtain ⟨-, -, -, -, hle⟩ := side_spec hl hφ
    refine ⟨hle, fun e => ?_⟩
    rw [show -conj (bandPoint l φ) = bandPoint l φ from Complex.ext (by simp [e]) (by simp)]
    exact Or.inr ⟨l, hl, φ, hφ, rfl⟩

/-- On the side of the first disc the outline is its left half. -/
theorem mem_leftOutline {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) (h : (kinkRimPoint p).re ≤ 0) :
    kinkRimPoint p ∈ leftOutline := by
  rcases kinkRimPoint_cases hp with h' | h'
  · exact h'
  · obtain ⟨h1, h2⟩ := leftOutline_re h'
    simp only [Complex.neg_re, Complex.conj_re] at h1 h2
    simpa using h2 (by linarith)

theorem mem_leftOutline_of_nonneg {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) (h : 0 ≤ (kinkRimPoint p).re) :
    -conj (kinkRimPoint p) ∈ leftOutline := by
  rcases kinkRimPoint_cases hp with h' | h'
  · obtain ⟨h1, h2⟩ := leftOutline_re h'
    exact h2 (le_antisymm h1 h)
  · exact h'

theorem kinkRimPoint_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) : kinkRimPoint p ≠ 0 := fun e => by
  rcases mem_leftOutline hp (by simp [e]) with ⟨h, -⟩ | ⟨l, hl, φ, hφ, h⟩
  · rw [e, zero_add, Complex.norm_ofNat] at h
    norm_num at h
  · obtain ⟨hg, -, him, -, -⟩ := side_spec hl hφ
    rw [← h, e, Complex.zero_im, abs_zero] at him
    nlinarith [endCos_spec.1]

theorem injOn_kinkRimPoint : InjOn kinkRimPoint edge := by
  intro p hp q hq h
  have hclear : ∀ p ∈ edge, ∀ q ∈ edge, SaddleBlock.swap p ∈ outerA →
      SaddleBlock.swap q ∉ outerA → kinkRimPoint p ≠ kinkRimPoint q := by
    intro p hp q hq hb hb' he
    have hqA : q ∈ edgeA := hq.resolve_right fun h => hb' h.1
    have hα := norm_stripPhase hqA.1.1
    by_cases hpA : p ∈ stripA
    · obtain ⟨-, hx, hy⟩ := square_ends hpA hb
      have hpe : p ∈ edgeA := by
        rcases edge_cases hp with ⟨-, h1⟩ | ⟨h, -⟩
        · exact ⟨⟨hpA, by linarith [z_mem_of_stripA hpA |>.2]⟩, hy⟩
        · exact absurd hb h
      have hpp : kinkRimPoint p = -4 + conj (stripPhase p) ∧ p.2.1 = 1 ∨
          kinkRimPoint p = 4 - stripPhase p ∧ p.2.1 = -1 := by
        obtain ⟨he', -, -⟩ := square_ends hpA hb
        rcases (abs_eq zero_le_one).1 hy with h1 | h1
        · refine Or.inl ⟨?_, h1⟩
          rw [kinkRimPoint_band hb, he', h1, bandCoord_end abs_one,
            stripPhase_eq_exp hx (by norm_num), mul_one]
          have := congrArg Prod.fst (bandMap_neg_three 1 (-Real.arctan (4 * p.1)) 1)
          simp only [bandMap] at this
          rw [this, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring_nf
        · refine Or.inr ⟨?_, h1⟩
          rw [kinkRimPoint_band hb, he', h1, bandCoord_end (by norm_num),
            stripPhase_eq_exp hx (by norm_num), mul_neg_one, neg_neg]
          exact congrArg Prod.fst (bandMap_three 1 (-Real.arctan (4 * p.1)) 1)
      have hαp := norm_stripPhase hpA
      have h8 : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → -4 + a ≠ 4 - b := fun a b ha hb' e => by
        have := norm_add_le a b
        rw [show a + b = 8 by linear_combination e, ha, hb', Complex.norm_ofNat] at this
        norm_num at this
      rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at he <;>
        simp only [kinkRimPoint, if_neg hb'] at he <;> split_ifs at he with hy'
      · have hq1 : q.2.1 = 1 := ((abs_eq zero_le_one).1 hqA.2).resolve_right (by linarith)
        exact hb' (eq_of_stripPhase_eq hpA hqA.1.1 (h2.trans hq1.symm)
          ((starRingEnd ℂ).injective (add_left_cancel he)) ▸ hb)
      · exact h8 _ _ (by rw [Complex.norm_conj, hαp]) hα he
      · exact h8 _ _ (by rw [Complex.norm_conj, hα]) hαp he.symm
      · have hq1 : q.2.1 = -1 := ((abs_eq zero_le_one).1 hqA.2).resolve_left (by linarith)
        exact hb' (eq_of_stripPhase_eq hpA hqA.1.1 (h2.trans hq1.symm)
          (sub_right_injective he) ▸ hb)
    · obtain ⟨g1, g2⟩ := one_lt_norm_bandPoint (edge_subset_surface hp) hpA
      rw [← kinkRimPoint_band hb, he] at g1 g2
      simp only [kinkRimPoint, if_neg hb'] at g1 g2
      split_ifs at g1 g2
      · rw [show -4 + conj (stripPhase q) + 4 = conj (stripPhase q) by ring, Complex.norm_conj,
          hα] at g1
        exact lt_irrefl _ g1
      · rw [sub_sub_cancel, hα] at g2
        exact lt_irrefl _ g2
  by_cases hb : SaddleBlock.swap p ∈ outerA <;> by_cases hb' : SaddleBlock.swap q ∈ outerA
  · rw [kinkRimPoint_band hb, kinkRimPoint_band hb'] at h
    obtain ⟨e1, e2⟩ := bandPoint_injective (bandCoord_mem hb).1 (bandCoord_mem hb').1
      (bandCoord_mem hb).2 (bandCoord_mem hb').2 h
    exact injOn_bandCoord hb hb' (Prod.ext e1 e2)
  · exact absurd h (hclear p hp q hq hb hb')
  · exact absurd h.symm (hclear q hq p hp hb' hb)
  · have hpA : p ∈ edgeA := hp.resolve_right fun h => hb h.1
    have hqA : q ∈ edgeA := hq.resolve_right fun h => hb' h.1
    simp only [kinkRimPoint, if_neg hb, if_neg hb'] at h
    have h1 := norm_stripPhase hpA.1.1
    have h2 := norm_stripPhase hqA.1.1
    have h8 : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → -4 + a ≠ 4 - b := fun a b ha hb' e => by
      have := norm_add_le a b
      rw [show a + b = 8 by linear_combination e, ha, hb', Complex.norm_ofNat] at this
      norm_num at this
    split_ifs at h with hy hy' hy'
    · exact eq_of_stripPhase_eq hpA.1.1 hqA.1.1
        (((abs_eq zero_le_one).1 hpA.2).resolve_right (by linarith) |>.trans
          (((abs_eq zero_le_one).1 hqA.2).resolve_right (by linarith)).symm)
        ((starRingEnd ℂ).injective (add_left_cancel h))
    · exact absurd h (h8 _ _ (by rw [Complex.norm_conj, h1]) h2)
    · exact absurd h.symm (h8 _ _ (by rw [Complex.norm_conj, h2]) h1)
    · exact eq_of_stripPhase_eq hpA.1.1 hqA.1.1
        (((abs_eq zero_le_one).1 hpA.2).resolve_left (by linarith) |>.trans
          (((abs_eq zero_le_one).1 hqA.2).resolve_left (by linarith)).symm)
        (sub_right_injective h)

/-- **A ray from `0` meets the outline once.** -/
theorem eq_of_kinkRimPoint_eq_smul {p q : ℝ × ℝ × ℝ} (hp : p ∈ edge) (hq : q ∈ edge) {k : ℝ}
    (hk : 0 < k) (h : kinkRimPoint q = k • kinkRimPoint p) : p = q := by
  wlog h1 : 1 ≤ k generalizing p q k
  · refine (this hq hp (inv_pos.2 hk) ?_ ((one_le_inv₀ hk).2 (le_of_not_ge h1))).symm
    rw [h, inv_smul_smul₀ hk.ne']
  refine injOn_kinkRimPoint hp hq ?_
  have hre : (kinkRimPoint q).re = k * (kinkRimPoint p).re := by
    rw [h, Complex.smul_re, smul_eq_mul]
  rcases le_total (kinkRimPoint p).re 0 with hs | hs
  · have hq' := mem_leftOutline hq (hre ▸ mul_nonpos_of_nonneg_of_nonpos hk.le hs)
    rw [h] at hq' ⊢
    exact (eq_of_leftOutline_smul h1 (mem_leftOutline hp hs) hq').symm
  · have hq' := mem_leftOutline_of_nonneg hq (hre ▸ mul_nonneg hk.le hs)
    have e : -conj (kinkRimPoint q) = k • -conj (kinkRimPoint p) := by
      rw [h, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_neg]
    rw [e] at hq'
    have := eq_of_leftOutline_smul h1 (mem_leftOutline_of_nonneg hp hs) hq'
    rw [← e, neg_inj] at this
    exact ((starRingEnd ℂ).injective this).symm

end

end StageHandle

end DiscEmbedding
