/-
The turns of the outline of a kinky handle and of its fibres.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.KinkRim
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.CircleTwist

/-!
# The turns along the rim of a kinky handle

Read on the circle of the twisted child, the directions of the outline keep the order of three
points, so the outline turns once, and the fibres turn twice in the sense of the twist.

## Main definitions

* `DiscEmbedding.StageHandle.kinkOutline`, `DiscEmbedding.StageHandle.kinkFrame`: the outline and
  the frame over the circle.

## Main results

* `DiscEmbedding.StageHandle.injOn_outlineDir`, `DiscEmbedding.StageHandle.outlineDir_values`:
  the directions.
* `DiscEmbedding.StageHandle.exists_kinkFrame_eq_exp`: the frame turns twice.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The outline over the circle of the twisted child. -/
def kinkOutline (c : ℂ) : ℂ := kinkRimPoint (Function.invFunOn edgeMap edge c)

/-- The frame over the circle of the twisted child. -/
def kinkFrame (n : ℤ) (c : ℂ) : ℂ := kinkRimFrame n (Function.invFunOn edgeMap edge c)

theorem edgeMap_inv_mem {c : ℂ} (hc : ‖c‖ = 1) :
    Function.invFunOn edgeMap edge c ∈ edge ∧
      edgeMap (Function.invFunOn edgeMap edge c) = c := by
  have h : c ∈ edgeMap '' edge := by
    rw [bijOn_edgeMap.image_eq]
    exact mem_sphere_zero_iff_norm.2 hc
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem kinkOutline_edgeMap {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    kinkOutline (edgeMap p) = kinkRimPoint p := by
  rw [kinkOutline, bijOn_edgeMap.injOn.leftInvOn_invFunOn hp]

theorem continuousOn_invFunOn_edgeMap :
    ContinuousOn (Function.invFunOn edgeMap edge) (sphere (0 : ℂ) 1) :=
  bijOn_edgeMap.image_eq ▸
    Port.continuousOn_invFunOn isCompact_edge continuousOn_edgeMap bijOn_edgeMap.injOn

theorem continuousOn_kinkOutline : ContinuousOn kinkOutline (sphere 0 1) :=
  (continuousOn_rim 1 (Or.inl rfl)).1.comp continuousOn_invFunOn_edgeMap fun _ hc =>
    (edgeMap_inv_mem (mem_sphere_zero_iff_norm.1 hc)).1

theorem continuousOn_kinkFrame {n : ℤ} (hn : n = 1 ∨ n = -1) :
    ContinuousOn (kinkFrame n) (sphere 0 1) :=
  (continuousOn_rim n hn).2.comp continuousOn_invFunOn_edgeMap fun _ hc =>
    (edgeMap_inv_mem (mem_sphere_zero_iff_norm.1 hc)).1

theorem kinkOutline_spec {c : ℂ} (hc : ‖c‖ = 1) :
    kinkOutline c ≠ 0 ∧ ‖kinkOutline c‖ ≤ 6 :=
  ⟨kinkRimPoint_ne_zero (edgeMap_inv_mem hc).1, kinkRimPoint_mem_domain (edgeMap_inv_mem hc).1⟩

theorem kinkFrame_spec (n : ℤ) {c : ℂ} (hc : ‖c‖ = 1) :
    0 < ‖kinkFrame n c‖ ∧ ‖kinkFrame n c‖ ≤ boxWidth :=
  kinkRimFrame_spec n (edgeMap_inv_mem hc).1

/-- The directions of the outline. -/
def outlineDir (c : ℂ) : ℂ := ‖kinkOutline c‖⁻¹ • kinkOutline c

theorem mapsTo_outlineDir : MapsTo outlineDir (sphere 0 1) (sphere 0 1) := fun c hc => by
  rw [mem_sphere_zero_iff_norm, outlineDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀
    (norm_ne_zero_iff.2 (kinkOutline_spec (mem_sphere_zero_iff_norm.1 hc)).1)]

theorem continuousOn_outlineDir : ContinuousOn outlineDir (sphere 0 1) :=
  (continuousOn_kinkOutline.norm.inv₀ fun _ hc =>
    norm_ne_zero_iff.2 (kinkOutline_spec (mem_sphere_zero_iff_norm.1 hc)).1).smul
      continuousOn_kinkOutline

/-- **No two points of the outline are on one ray.** -/
theorem injOn_outlineDir : InjOn outlineDir (sphere 0 1) := by
  intro c hc d hd h
  obtain ⟨hp, hpc⟩ := edgeMap_inv_mem (mem_sphere_zero_iff_norm.1 hc)
  obtain ⟨hq, hqd⟩ := edgeMap_inv_mem (mem_sphere_zero_iff_norm.1 hd)
  rw [← hpc, ← hqd]
  refine congrArg edgeMap (eq_of_kinkRimPoint_eq_smul hp hq
    (k := ‖kinkOutline d‖ * ‖kinkOutline c‖⁻¹) (mul_pos
      (norm_pos_iff.2 (kinkRimPoint_ne_zero hq))
      (inv_pos.2 (norm_pos_iff.2 (kinkRimPoint_ne_zero hp)))) ?_)
  show kinkOutline d = _ • kinkOutline c
  have h' : ‖kinkOutline d‖⁻¹ • kinkOutline d = ‖kinkOutline c‖⁻¹ • kinkOutline c := h.symm
  rw [mul_smul, ← h',
    smul_inv_smul₀ (show ‖kinkOutline d‖ ≠ 0 from norm_ne_zero_iff.2 (kinkRimPoint_ne_zero hq))]

/-- The directions at three points. -/
theorem outlineDir_values : outlineDir (circlePoint 0) = circlePoint (1 / 4) ∧
    outlineDir (circlePoint (1 / 4)) = circlePoint (1 / 2) ∧
    outlineDir (circlePoint (3 / 4)) = circlePoint 1 := by
  have hI : circlePoint (1 / 4) = Complex.I := by
    rw [circlePoint, show (2 * Real.pi * (1 / 4) : ℝ) = Real.pi / 2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h1 : circlePoint 1 = 1 := by
    rw [circlePoint, mul_one]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have h2 : circlePoint (1 / 2) = -1 := by
    rw [circlePoint, show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring]
    exact Complex.exp_pi_mul_I
  have h3 : circlePoint (3 / 4) = -Complex.I := by
    rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, circlePoint_add, h2, hI]
    ring
  have h0 : circlePoint 0 = 1 := by simp [circlePoint]
  -- an end of the lower strip
  have hend : ∀ y : ℝ, |y| = 1 → ((0, y, -2) : ℝ × ℝ × ℝ) ∈ edgeA ∧
      SaddleBlock.swap (0, y, -2) ∉ outerA ∧ edgeMap (0, y, -2) = y • Complex.I ∧
      stripPhase (0, y, -2) = -1 := by
    intro y hy
    have hs : ((0, y, -2) : ℝ × ℝ × ℝ) ∈ stripA :=
      ⟨hy.le, by rw [depth, tail_eq_zero (by norm_num)]; norm_num⟩
    refine ⟨⟨⟨hs, by norm_num⟩, hy⟩, fun h => ?_, ?_, ?_⟩
    · have := z_mem_of_stripA h.1
      simp only [SaddleBlock.swap] at this
      linarith [this.2]
    · have hm : move (-1) ((0, y, -2) : ℝ × ℝ × ℝ) = (0, y, -3 / 2) := by
        refine Prod.ext (bend_of_abs_le _ (by norm_num)) (Prod.ext
          (move_snd_fst_of_stripA _ hs) ?_)
        rw [move_z_of_stripA _ hs]
        norm_num [SaddleBlock.slope]
      have hu : unroll ((0, y, -3 / 2) : ℝ × ℝ × ℝ) = 2 * y := by
        rw [unroll_face hy (by norm_num)]
        norm_num
        ring
      have hc : chart ((0, y, -3 / 2) : ℝ × ℝ × ℝ) = (2 * y) • Complex.I := by
        apply Complex.ext <;> simp [chart, hu]
      rw [edgeMap, bottomDisc, hm, hc, cone_of_eq_one _ _ (by
        norm_num [chartGauge, abs_mul, hy]), norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_mul, hy, smul_smul]
      norm_num
      ring
    · have e : stripSection ((0, y, -2) : ℝ × ℝ × ℝ) = ⟨0, -1 / 4⟩ := by
        refine Complex.ext (bend_of_abs_le _ (by norm_num)) ?_
        simp only [stripSection, move_z_of_stripA _ hs]
        norm_num [SaddleBlock.slope]
      have hn : ‖(⟨0, -1 / 4⟩ : ℂ)‖ = 1 / 4 := by
        rw [← Complex.abs_im_eq_norm.2 rfl]
        norm_num
      rw [stripPhase, e, hn]
      apply Complex.ext <;> norm_num
  obtain ⟨ha, hb, hc, hd⟩ := hend 1 abs_one
  obtain ⟨ha', hb', hc', hd'⟩ := hend (-1) (by norm_num)
  rw [one_smul] at hc
  rw [neg_one_smul] at hc'
  -- the middle of a side of the band
  have hp : ((1, 0, 2) : ℝ × ℝ × ℝ) ∈ edge := by
    refine Or.inr ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> norm_num [SaddleBlock.swap, depth, tail]
  have hpo : SaddleBlock.swap (1, 0, 2) ∈ outerA := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num [SaddleBlock.swap, depth, tail]
  have hpe : edgeMap (1, 0, 2) = 1 := by
    have hs : SaddleBlock.swap (1, 0, 2) ∈ stripA := hpo.1
    have hm : move (-1) ((1, 0, 2) : ℝ × ℝ × ℝ) = (1, 0, 5 / 2) := by
      norm_num [move, bend, SaddleBlock.slope]
    have hu : chart ((1, 0, 5 / 2) : ℝ × ℝ × ℝ) = 1 := by
      apply Complex.ext <;> simp [chart, unroll]
    rw [edgeMap, bottomDisc, hm, hu, cone_of_eq_one _ _ (by norm_num [chartGauge]), norm_one,
      inv_one, one_smul]
  have hpb : bandCoord (1, 0, 2) = (0, -Real.arctan 4) := by
    have := (hend 1 abs_one).2.2.2
    refine Prod.ext ?_ (by simp [bandCoord])
    simp only [bandCoord, SaddleBlock.swap]
    rw [this]
    simp
  refine ⟨?_, ?_, ?_⟩
  · have e : kinkRimPoint (1, 0, 2) = ((bandGrowth 0 * (4 * endCos) : ℝ) : ℂ) * Complex.I := by
      rw [kinkRimPoint_band hpo, hpb]
      apply Complex.ext <;>
        simp [bandPoint, bandPlace_zero, Real.sin_neg, endCos_spec.2.2.2]
    have hpos : 0 < bandGrowth 0 * (4 * endCos) :=
      mul_pos (by linarith [one_lt_bandGrowth (show (-3 : ℝ) < 0 by norm_num) le_rfl])
        (by linarith [endCos_spec.1])
    rw [h0, hI, ← hpe, outlineDir, kinkOutline_edgeMap hp, e, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
  · rw [hI, h2, ← hc, outlineDir, kinkOutline_edgeMap (Or.inl ha)]
    simp only [kinkRimPoint, if_neg hb, zero_lt_one, if_true, hd]
    apply Complex.ext <;> norm_num
  · rw [h3, h1, ← hc', outlineDir, kinkOutline_edgeMap (Or.inl ha')]
    simp only [kinkRimPoint, if_neg hb', show ¬(0 : ℝ) < -1 by norm_num, if_false, hd']
    norm_num

/-- The outline turns once. -/
theorem exists_kinkOutline_eq_exp : ∃ L : ℂ → ℂ, ContinuousOn L (sphere 0 1) ∧
    ∀ c, ‖c‖ = 1 → kinkOutline c = c * Complex.exp (L c) := by
  obtain ⟨ℓ, hℓ, hlift⟩ :=
    StageEmbedding.exists_turnLift continuousOn_outlineDir mapsTo_outlineDir
  obtain ⟨v0, v1, v2⟩ := outlineDir_values
  obtain ⟨-, hadd⟩ := StageEmbedding.strictMono_turnLift injOn_outlineDir hℓ hlift
    (t₀ := 0) (t₁ := 1 / 4) (t₂ := 3 / 4) (a₀ := 1 / 4) (a₁ := 1 / 2) (a₂ := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) v0 v1 v2
  set P : ℝ → ℝ := fun t => ℓ t - t with hP
  have hper : Function.Periodic P 1 := fun t => by simp [hP, hadd]
  refine ⟨fun c => (Real.log ‖kinkOutline c‖ : ℂ) +
    ((2 * Real.pi * P (c.arg / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I, ?_, fun c hc => ?_⟩
  · refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_kinkOutline.norm.log
      fun c hc => norm_ne_zero_iff.2 (kinkOutline_spec (mem_sphere_zero_iff_norm.1 hc)).1)).add
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((StageEmbedding.continuousOn_periodic_turns (hℓ.sub continuous_id) hper).mono
          fun c hc => ne_of_mem_sphere hc one_ne_zero))).mul continuousOn_const)
  · have hg := (kinkOutline_spec hc).1
    have harg : circlePoint (c.arg / (2 * Real.pi)) = c := by
      rw [circlePoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
      have := Complex.norm_mul_exp_arg_mul_I c
      rwa [hc, Complex.ofReal_one, one_mul] at this
    have hdir : circlePoint (ℓ (c.arg / (2 * Real.pi))) = outlineDir c := by rw [hlift, harg]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hg)]
    show _ = c * ((‖kinkOutline c‖ : ℂ) * circlePoint (P (c.arg / (2 * Real.pi))))
    rw [mul_left_comm]
    conv_rhs => arg 2; arg 1; rw [← harg]
    rw [← circlePoint_add, show c.arg / (2 * Real.pi) + P (c.arg / (2 * Real.pi)) =
      ℓ (c.arg / (2 * Real.pi)) by simp [hP], hdir, outlineDir, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hg), Complex.ofReal_one, one_mul]

theorem abs_re_kinkRimPoint {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) (h : (kinkRimPoint p).im = 0) :
    4 < |(kinkRimPoint p).re| := by
  have key : ∀ x ∈ leftOutline, x.im = 0 → 4 < |x.re| := by
    rintro x (hx | ⟨l, hl, φ, hφ, rfl⟩) h0
    · obtain ⟨f1, f2⟩ := arc_far hx.1 hx.2
      have h' := hx.2
      simp only [Complex.add_re, Complex.re_ofNat] at h'
      rw [Complex.sq_norm, Complex.normSq_apply, h0, mul_zero, add_zero] at f1 f2
      rw [abs_of_neg (by linarith [endCos_spec.2.1])]
      nlinarith [endCos_spec.2.1]
    · obtain ⟨hg, -, him, -, -⟩ := side_spec hl hφ
      rw [h0, abs_zero] at him
      nlinarith [endCos_spec.1]
  rcases kinkRimPoint_cases hp with h' | h'
  · exact key _ h' h
  · simpa using key _ h' (by simp [h])

/-- The two factors of the turn. -/
theorem div_mem_slitPlane {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) {s : ℝ} (hs : |s| = 4) :
    (kinkRimPoint p + s) / kinkRimPoint p ∈ Complex.slitPlane := by
  have hx := kinkRimPoint_ne_zero hp
  set x := kinkRimPoint p
  rcases eq_or_ne x.im 0 with h | h
  · have h4 := abs_re_kinkRimPoint hp h
    left
    have e : x = (x.re : ℂ) := Complex.ext rfl (by simp [x, h])
    rw [e, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
    rcases lt_or_gt_of_ne (show x.re ≠ 0 from fun h0 => by rw [h0, abs_zero] at h4; linarith)
      with hn | hn
    · rw [abs_of_neg hn] at h4
      exact div_pos_of_neg_of_neg (by linarith [le_abs_self s]) hn
    · rw [abs_of_pos hn] at h4
      exact div_pos (by linarith [neg_abs_le s]) hn
  · right
    simp only [add_div, div_self hx, Complex.add_im, Complex.one_im, zero_add, Complex.div_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub, ne_eq, neg_eq_zero,
      div_eq_zero_iff, mul_eq_zero, Complex.normSq_eq_zero, hx, or_false, h]
    intro h0
    rw [h0, abs_zero] at hs
    norm_num at hs

theorem abs_re_bandPoint_lt {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) (hφ : |φ| = Real.arctan 4) :
    |(bandPoint l φ).re| < 4 := by
  have key : ∀ l ∈ Icc (-3 : ℝ) 0, |(bandPoint l φ).re| < 4 := fun l hl => by
    obtain ⟨hg, -, -, hlo, hle⟩ := side_spec hl hφ
    rw [abs_of_nonpos hle]
    nlinarith [endCos_spec.1]
  rcases le_or_gt l 0 with h | h
  · exact key l ⟨hl.1, h⟩
  · have := key (-l) ⟨by linarith [hl.2], by linarith⟩
    rwa [bandPoint_neg _ _ h.ne', Complex.neg_re, Complex.conj_re, abs_neg] at this

/-- On a side of the band the frame differs from the turn. -/
theorem band_frame_ne {n : ℤ} (hn : n = 1 ∨ n = -1) {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3)
    (hφ : |φ| = Real.arctan 4) {r : ℝ} (hr : 0 < r) :
    bandTurn n l φ ≠ r • ((bandPoint l φ + 4) * (bandPoint l φ - 4)) ^ n := by
  set x := bandPoint l φ
  set κ := 1 - 2 * Real.smoothTransition (l + 1 / 2) with hκ
  set P := (x + 4) * (x - 4) with hPdef
  have hPre : P.re < 0 := by
    have := abs_lt.1 (abs_re_bandPoint_lt hl hφ)
    simp only [hPdef, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, add_zero, sub_zero]
    nlinarith [mul_self_nonneg x.im]
  have hP0 : P ≠ 0 := fun h => by simp [h] at hPre
  have hq : (P ^ n).re < 0 ∧ (0 < (n : ℝ) * P.im → 0 < (P ^ n).im) ∧
      ((n : ℝ) * P.im < 0 → (P ^ n).im < 0) := by
    rcases hn with rfl | rfl
    · simp [hPre]
    · have := Complex.normSq_pos.2 hP0
      simp only [zpow_neg_one, Complex.inv_re, Complex.inv_im, Int.cast_neg, Int.cast_one,
        neg_one_mul]
      exact ⟨div_neg_of_neg_of_pos hPre this, fun h => div_pos h this,
        fun h => div_neg_of_neg_of_pos h this⟩
  intro he
  have hexp : bandTurn n l φ = Complex.exp ((κ * (Real.pi / 2 - n * φ) : ℝ) * Complex.I) := rfl
  have hcos : Real.cos (κ * (Real.pi / 2 - n * φ)) = r * (P ^ n).re := by
    rw [← Complex.exp_ofReal_mul_I_re, ← hexp, he, Complex.smul_re, smul_eq_mul]
  have hsin : Real.sin (κ * (Real.pi / 2 - n * φ)) = r * (P ^ n).im := by
    rw [← Complex.exp_ofReal_mul_I_im, ← hexp, he, Complex.smul_im, smul_eq_mul]
  have hκ1 : |κ| ≤ 1 := by
    rw [abs_le, hκ]
    constructor <;> linarith [Real.smoothTransition.nonneg (l + 1 / 2),
      Real.smoothTransition.le_one (l + 1 / 2)]
  have ha := Real.arctan_lt_pi_div_two 4
  have hneg : Real.cos (κ * (Real.pi / 2 - n * φ)) < 0 := by
    rw [hcos]
    exact mul_neg_of_pos_of_neg hr hq.1
  have hnφ : (n : ℝ) * φ = Real.arctan 4 ∨ (n : ℝ) * φ = -Real.arctan 4 := by
    rcases hn with rfl | rfl <;> rcases abs_choice φ with h | h <;> rw [h] at hφ <;> simp <;>
      [left; right; right; left] <;> linarith
  rcases hnφ with h | h <;> rw [h] at hcos hsin hneg
  · refine absurd hneg (not_lt.2 (Real.cos_nonneg_of_mem_Icc (abs_le.1 ?_)))
    rw [abs_mul, abs_of_pos (show 0 < Real.pi / 2 - Real.arctan 4 by linarith)]
    nlinarith [abs_nonneg κ, arctan_four_pos]
  · rw [sub_neg_eq_add] at hcos hsin hneg
    have hpos : 0 < Real.pi / 2 + Real.arctan 4 := by linarith [arctan_four_pos, Real.pi_pos]
    have him : (n : ℝ) * P.im = 2 * x.re * (bandGrowth (-|l|) * (4 * endCos)) := by
      have hs : (n : ℝ) * Real.sin φ = -(4 * endCos) := by
        rcases hn with rfl | rfl <;> simp only [Int.cast_neg, Int.cast_one, one_mul, neg_mul,
          neg_inj] at h ⊢
        · rw [h, Real.sin_neg, endCos_spec.2.2.2]
        · rw [h, endCos_spec.2.2.2]
      have hxi : x.im = -(bandGrowth (-|l|) * Real.sin φ) := rfl
      simp only [hPdef, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.add_im,
        Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, add_zero, sub_zero, hxi]
      linear_combination (-2) * x.re * bandGrowth (-|l|) * hs
    have hg : 0 < bandGrowth (-|l|) * (4 * endCos) := by
      have hl' : -3 ≤ -|l| := by linarith [abs_le.2 ⟨hl.1, hl.2⟩]
      exact mul_pos (by linarith [one_le_bandRadius hl', (bandGrowth_mem hl' (by simp)).1])
        (by linarith [endCos_spec.1])
    obtain ⟨k1, k2⟩ := abs_le.1 hκ1
    have hhalf : Real.smoothTransition (0 + 1 / 2) = 1 / 2 := boxWeight_zero
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · have hre : x.re < 0 := by
        simp only [x, bandPoint, if_pos hl0.le]
        exact bandPlace_neg hl.1 hl0 (by
          rw [← Real.cos_abs, hφ]; exact (Real.cos_arctan_pos 4).le)
      have hk : 0 ≤ κ := by
        have := Real.smoothTransition.monotone (show l + 1 / 2 ≤ 0 + 1 / 2 by linarith)
        rw [hhalf] at this
        rw [hκ]; linarith
      have h0 : 0 ≤ Real.sin (κ * (Real.pi / 2 + Real.arctan 4)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      rw [hsin] at h0
      have := hq.2.2 (by rw [him]; exact mul_neg_of_neg_of_pos (by linarith) hg)
      nlinarith
    · rw [show κ = 0 by rw [hκ, hhalf]; norm_num, zero_mul, Real.cos_zero] at hneg
      linarith
    · have hre : 0 < x.re := by
        simp only [x, bandPoint, if_neg (not_le.2 hl0), neg_pos]
        exact bandPlace_neg (by linarith [hl.2]) (by linarith) (by
          rw [← Real.cos_abs, hφ]; exact (Real.cos_arctan_pos 4).le)
      have hk : κ ≤ 0 := by
        have := Real.smoothTransition.monotone (show (0 : ℝ) + 1 / 2 ≤ l + 1 / 2 by linarith)
        rw [hhalf] at this
        rw [hκ]; linarith
      have h0 : Real.sin (κ * (Real.pi / 2 + Real.arctan 4)) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonpos_of_nonneg hk hpos.le)
          (by nlinarith)
      rw [hsin] at h0
      have := hq.2.1 (by rw [him]; exact mul_pos (by linarith) hg)
      nlinarith

/-- The frame less the turn of the outline avoids the positive reals. -/
theorem neg_frame_mem_slitPlane {n : ℤ} (hn : n = 1 ∨ n = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    -(kinkRimFrame n p / ((kinkRimPoint p + 4) * (kinkRimPoint p - 4)) ^ n) ∈
      Complex.slitPlane := by
  rcases edge_cases hp with ⟨hb, hx⟩ | ⟨hb, hA⟩
  · have hl := (bandCoord_mem hb).1
    have hφ : |(bandCoord p).2| = Real.arctan 4 := by
      show |-Real.arctan (4 * p.1)| = _
      rcases (abs_eq zero_le_one).1 hx with h | h <;>
        simp [h, Real.arctan_neg, abs_of_pos arctan_four_pos]
    rw [kinkRimFrame_band n hb, kinkRimPoint_band hb]
    set q := ((bandPoint (bandCoord p).1 (bandCoord p).2 + 4) *
      (bandPoint (bandCoord p).1 (bandCoord p).2 - 4)) ^ n
    have hq0 : q ≠ 0 := by
      refine zpow_ne_zero n (mul_ne_zero (fun h => ?_) fun h => ?_) <;>
        [skip; skip] <;>
      · have := abs_lt.1 (abs_re_bandPoint_lt hl hφ)
        have := congrArg Complex.re h
        simp at this
        linarith
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    have hle' : (-(bandScale (bandCoord p).1 • bandTurn n (bandCoord p).1 (bandCoord p).2 / q)).re
        ≤ 0 ∧ (-(bandScale (bandCoord p).1 • bandTurn n (bandCoord p).1 (bandCoord p).2 / q)).im
        = 0 := Complex.le_def.1 hle
    set z := bandScale (bandCoord p).1 • bandTurn n (bandCoord p).1 (bandCoord p).2 / q with hz
    have hs := bandScale_pos hl
    have hz0 : z ≠ 0 := div_ne_zero (smul_ne_zero hs.ne' (Complex.exp_ne_zero _)) hq0
    simp only [Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at hle'
    have hzr : z = (z.re : ℂ) := Complex.ext rfl hle'.2
    have hzpos : 0 < z.re :=
      lt_of_le_of_ne hle'.1 fun h => hz0 (by rw [hzr, ← h, Complex.ofReal_zero])
    refine band_frame_ne hn hl hφ (r := z.re / bandScale (bandCoord p).1) (div_pos hzpos hs) ?_
    have h1 : bandScale (bandCoord p).1 • bandTurn n (bandCoord p).1 (bandCoord p).2 = z * q := by
      rw [hz, div_mul_cancel₀ _ hq0]
    rw [hzr] at h1
    rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hs.ne', h1, Complex.real_smul]
  · have hα := norm_stripPhase hA.1.1
    have hre := stripPhase_re_le hA.1
    have h8 : ∀ u : ℂ, ‖u‖ = 1 → (u - 8).re < 0 ∧ 0 < (u + 8).re := fun u hu => by
      have := abs_le.1 ((Complex.abs_re_le_norm u).trans hu.le)
      constructor <;> simp <;> linarith
    have hw : ∀ (u v : ℂ), u ≠ 0 → v.re ≠ 0 →
        -(boxWidth • (Complex.I * u ^ n) / (u * v) ^ n) ∈ Complex.slitPlane := fun u v hu hv => by
      have hv0 : v ≠ 0 := fun h => by simp [h] at hv
      right
      rw [mul_zpow, Complex.real_smul, show (boxWidth : ℂ) * (Complex.I * u ^ n) / (u ^ n * v ^ n) =
        (boxWidth : ℂ) * (Complex.I / v ^ n) by
          field_simp [zpow_ne_zero n hu, zpow_ne_zero n hv0]]
      rcases hn with rfl | rfl
      · simp [Complex.div_im, boxWidth_pos.ne', hv, hv0]
      · simp [Complex.mul_im, boxWidth_pos.ne', hv]
    simp only [kinkRimPoint, kinkRimFrame, if_neg hb]
    have hne : stripPhase p ≠ 0 := norm_ne_zero_iff.1 (by rw [hα]; exact one_ne_zero)
    split_ifs
    · rw [show -4 + conj (stripPhase p) + 4 = conj (stripPhase p) by ring,
        show -4 + conj (stripPhase p) - 4 = conj (stripPhase p) - 8 by ring]
      exact hw _ _ ((map_ne_zero _).2 hne) (h8 _ (by rw [Complex.norm_conj, hα])).1.ne
    · rw [show 4 - stripPhase p + 4 = -stripPhase p + 8 by ring,
        show 4 - stripPhase p - 4 = -stripPhase p by ring, mul_comm (-stripPhase p + 8)]
      exact hw _ _ (neg_ne_zero.2 hne) (h8 _ (by rw [norm_neg, hα])).2.ne'

/-- **The frame turns twice in the sense of the twist.** -/
theorem exists_kinkFrame_eq_exp {n : ℤ} (hn : n = 1 ∨ n = -1) : ∃ Λ : ℂ → ℂ,
    ContinuousOn Λ (sphere 0 1) ∧
      ∀ c, ‖c‖ = 1 → kinkFrame n c = (c ^ 2) ^ n * Complex.exp (Λ c) := by
  obtain ⟨L, hL, hLx⟩ := exists_kinkOutline_eq_exp
  set x := kinkOutline
  set R : ℂ → ℂ := fun c => -(kinkFrame n c / ((x c + 4) * (x c - 4)) ^ n) with hR
  have hRm : ∀ c, ‖c‖ = 1 → R c ∈ Complex.slitPlane := fun c hc =>
    neg_frame_mem_slitPlane hn (edgeMap_inv_mem hc).1
  have hp : ∀ c, ‖c‖ = 1 → (x c + 4) / x c ∈ Complex.slitPlane ∧
      (x c - 4) / x c ∈ Complex.slitPlane := fun c hc => by
    have h1 := div_mem_slitPlane (edgeMap_inv_mem hc).1 (s := 4) (abs_of_pos (by norm_num))
    have h2 := div_mem_slitPlane (edgeMap_inv_mem hc).1 (s := -4) (by norm_num)
    push_cast at h1 h2
    rw [← sub_eq_add_neg] at h2
    exact ⟨h1, h2⟩
  have hne : ∀ c, ‖c‖ = 1 → x c ≠ 0 ∧ x c + 4 ≠ 0 ∧ x c - 4 ≠ 0 := fun c hc =>
    ⟨(kinkOutline_spec hc).1, fun h => Complex.slitPlane_ne_zero (hp c hc).1 (by rw [h, zero_div]),
      fun h => Complex.slitPlane_ne_zero (hp c hc).2 (by rw [h, zero_div])⟩
  refine ⟨fun c => Complex.log (R c) + Real.pi * Complex.I + n * (2 * L c +
      Complex.log ((x c + 4) / x c) + Complex.log ((x c - 4) / x c)), ?_, fun c hc => ?_⟩
  · have hx : ContinuousOn x (sphere 0 1) := continuousOn_kinkOutline
    have hs : ∀ c ∈ sphere (0 : ℂ) 1, ‖c‖ = 1 := fun c hc => mem_sphere_zero_iff_norm.1 hc
    have hRc : ContinuousOn R (sphere 0 1) := ((continuousOn_kinkFrame hn).div
      (((hx.add continuousOn_const).mul (hx.sub continuousOn_const)).zpow₀ n fun c hc =>
        Or.inl (mul_ne_zero (hne c (hs c hc)).2.1 (hne c (hs c hc)).2.2))
      fun c hc => zpow_ne_zero n (mul_ne_zero (hne c (hs c hc)).2.1 (hne c (hs c hc)).2.2)).neg
    exact ((hRc.clog fun c hc => hRm c (hs c hc)).add continuousOn_const).add
      (continuousOn_const.mul (((continuousOn_const.mul hL).add
        (((hx.add continuousOn_const).div hx fun c hc => (hne c (hs c hc)).1).clog
          fun c hc => (hp c (hs c hc)).1)).add
        (((hx.sub continuousOn_const).div hx fun c hc => (hne c (hs c hc)).1).clog
          fun c hc => (hp c (hs c hc)).2)))
  · obtain ⟨h0, h4, h4'⟩ := hne c hc
    have hR0 := Complex.slitPlane_ne_zero (hRm c hc)
    simp only [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul,
      Complex.exp_log hR0, Complex.exp_log (Complex.slitPlane_ne_zero (hp c hc).1),
      Complex.exp_log (Complex.slitPlane_ne_zero (hp c hc).2), two_mul]
    have hP : c ^ 2 * (Complex.exp (L c) * Complex.exp (L c) * ((x c + 4) / x c) *
        ((x c - 4) / x c)) = (x c + 4) * (x c - 4) := by
      have e := hLx c hc
      have hE : Complex.exp (L c) ≠ 0 := Complex.exp_ne_zero _
      field_simp
      rw [show x c = c * Complex.exp (L c) from e]
      ring
    rw [← mul_assoc ((c ^ 2) ^ n), mul_comm ((c ^ 2) ^ n), mul_assoc (R c * -1), ← mul_zpow, hP]
    simp only [R]
    rw [neg_mul_neg, mul_one, div_mul_cancel₀ _ (zpow_ne_zero n (mul_ne_zero h4 h4'))]

end

end StageHandle

end DiscEmbedding
