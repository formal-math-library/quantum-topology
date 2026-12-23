/-
The kinky handle fills the band and the fill.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.BodyBoxes
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.KinkFill

/-!
# What the kinky handle fills

Every point of the thick band is a place of the kinky handle less its twisted child, and the fill
of the outline consists of the two discs and the band. So the zero section over the fill lies in
the low part of the rest of the levelled handle.

## Main results

* `DiscEmbedding.CapModel.exists_kinkPlace_eq_bandMap`: the band.
* `DiscEmbedding.CapModel.kinkFill_cases`: the fill.
* `DiscEmbedding.CapModel.exists_levelPlace_eq_of_mem_kinkFill`: the zero section over it.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding.CapModel

open StageHandle SaddleBlock

noncomputable section

/-! ### The band -/

/-- Bending outwards does not bring a number nearer to `0`. -/
theorem abs_le_abs_bend {k : ℝ} (hk : 1 ≤ k) (x : ℝ) : |x| ≤ |bend k x| := by
  rcases le_or_gt |x| 1 with h | h
  · rw [bend_of_abs_le k h]
  rcases lt_abs.1 h with h' | h'
  · rw [bend, min_eq_left h'.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_pos (by linarith), abs_of_pos (by nlinarith)]
    nlinarith
  · rw [bend, min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (by linarith),
      abs_of_neg (by nlinarith)]
    nlinarith

/-- **The band.** -/
theorem exists_kinkPlace_eq_bandMap {X : Type*} [TopologicalSpace X] {n : ℤ}
    (hn : n = 1 ∨ n = -1) {K : ℂ × ℂ → X} (hK : IsPlumbed n K) {l φ : ℝ}
    (hl : l ∈ Icc (-3 : ℝ) 3) (hφ : |φ| ≤ Real.arctan 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    ∃ w ∈ kinkBody n, K (kinkPlace n w) = K (bandMap n ((l, φ), e)) := by
  have hat := Real.arctan_lt_pi_div_two 4
  have hat0 := arctan_four_pos
  obtain ⟨p1, p2⟩ := abs_le.1 hφ
  set x := -Real.tan φ / 4
  have harc : Real.arctan (4 * x) = -φ := by
    rw [show 4 * x = -Real.tan φ by simp only [x]; ring, Real.arctan_neg,
      Real.arctan_tan (by linarith) (by linarith)]
  have hx : |x| ≤ 1 := by
    have ha : |4 * x| ≤ 4 := abs_le.2
      ⟨Real.arctan_strictMono.le_iff_le.1 (by rw [Real.arctan_neg, harc]; linarith),
        Real.arctan_strictMono.le_iff_le.1 (by rw [harc]; linarith)⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ha
    linarith
  set θ := -(l * (Real.pi - Real.arctan 4) / 3)
  have hθ : |θ| ≤ Real.pi - Real.arctan 4 := by
    simp only [θ, abs_neg, abs_div, abs_mul, abs_of_pos (by linarith : 0 < Real.pi - Real.arctan 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [abs_le.2 hl]
  set α := -Complex.exp ((θ : ℝ) * Complex.I)
  have hα : ‖α‖ = 1 := by rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨hq, hph⟩ := exists_stripPhase_eq hα hx
  set q := rimPoint (Complex.I * α) x
  have hcre : (Complex.I * α).re = Real.sin θ := by simp [α, Complex.exp_ofReal_mul_I_im]
  have hcim : (Complex.I * α).im = -Real.cos θ := by simp [α, Complex.exp_ofReal_mul_I_re]
  have houter : q ∈ outerA := by
    refine ⟨hq, ?_⟩
    obtain ⟨r, hr, hrc⟩ := sectionPoint_eq_smul (c := Complex.I * α)
      (norm_ne_zero_iff.1 (by rw [norm_mul, Complex.norm_I, one_mul, hα]; exact one_ne_zero))
    show 4 * (sectionPoint (Complex.I * α)).im - 1 + 1 ≤
      |bend 4 (sectionPoint (Complex.I * α)).re|
    refine le_trans ?_ (abs_le_abs_bend (by norm_num) _)
    rw [hrc, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hr,
      hcre, hcim]
    rcases le_total |θ| (Real.pi / 2) with h | h
    · have := Real.cos_nonneg_of_mem_Icc (abs_le.1 h)
      nlinarith [abs_nonneg (Real.sin θ)]
    · set u := Real.pi - |θ|
      obtain ⟨-, -, -, hs4⟩ := endCos_spec
      have hu1 : Real.arctan 4 ≤ u := by simp only [u]; linarith
      have hu2 : u ≤ Real.pi / 2 := by simp only [u]; linarith
      have hcos : -Real.cos θ = Real.cos u := by
        simp only [u, Real.cos_pi_sub, Real.cos_abs]
      have hsin : |Real.sin θ| = Real.sin u := by
        simp only [u, Real.sin_pi_sub]
        rw [Real.abs_sin_eq_sqrt_one_sub_cos_sq, ← Real.cos_abs θ,
          ← Real.abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith))]
      rw [hcos, hsin]
      have h1 : Real.cos u ≤ endCos := Real.cos_le_cos_of_nonneg_of_le_pi hat0.le (by linarith) hu1
      have h2 : Real.sin (Real.arctan 4) ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu2 hu1
      rw [hs4] at h2
      nlinarith
  set p := SaddleBlock.swap q
  have hsp : SaddleBlock.swap p = q := swap_swap q
  have hb : SaddleBlock.swap p ∈ outerA := hsp.symm ▸ houter
  have hp : p ∈ surface := Or.inr (show SaddleBlock.swap p ∈ stripA from hsp.symm ▸ hq)
  have hcoord : bandCoord p = (l, φ) := by
    refine Prod.ext ?_ ?_
    · show -3 * (-stripPhase (SaddleBlock.swap p)).arg / (Real.pi - Real.arctan 4) = l
      rw [hsp, hph, neg_neg, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by
        linarith [(abs_le.1 hθ).1], by linarith [(abs_le.1 hθ).2]⟩]
      simp only [θ]
      have : Real.pi - Real.arctan 4 ≠ 0 := by linarith
      field_simp
    · show -Real.arctan (4 * x) = φ
      rw [harc, neg_neg]
  refine ⟨twistedStage n (p, e), Or.inl ⟨_, ⟨hp, mem_closedBall_zero_iff.2 he⟩, rfl⟩, ?_⟩
  rw [kinkPlace_twistedStage hn hp he, stagePlace, ← hcoord]
  split_ifs with hA
  · obtain ⟨n1, n2⟩ := norm_boxStage_le hn hA he
    rcases bandMap_end hn hA hb e with h | h <;> rw [h]
    exact hK.plumbed _ n1 n2
  · rfl

/-! ### The fill -/

theorem continuous_bandGrowth : Continuous bandGrowth := by
  have h1 : Continuous bandShift := Real.smoothTransition.continuous.comp (by fun_prop)
  have h2 : Continuous bandRadius := by
    unfold bandRadius bandHeight
    have := continuous_orbitSq
    fun_prop
  unfold bandGrowth
  fun_prop

/-- Between a side and the middle the band covers. -/
theorem exists_bandPoint_of_le {x : ℂ} {a : ℝ} (ha : a ∈ Icc (-3 : ℝ) 0)
    (hy : |x.im| ≤ 4 * endCos * bandGrowth a) (hre : x.re ≤ 0)
    (hle : bandPlace a (-Real.arcsin (x.im / bandGrowth a)) ≤ x.re) :
    ∃ l ∈ Icc (-3 : ℝ) 0, ∃ φ, |φ| ≤ Real.arctan 4 ∧ x = bandPoint l φ := by
  obtain ⟨-, -, -, hs4⟩ := endCos_spec
  have hg : ∀ l ∈ Icc a 0, 1 ≤ bandGrowth l ∧ |x.im / bandGrowth l| ≤ 4 * endCos := fun l hl => by
    have h1 : 1 ≤ bandGrowth l := (one_le_bandRadius (ha.1.trans hl.1)).trans
      (bandGrowth_mem (ha.1.trans hl.1) hl.2).1
    refine ⟨h1, ?_⟩
    rw [abs_div, abs_of_pos (by linarith : 0 < bandGrowth l), div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (bandGrowth_le ha.1 hl.1 hl.2)
      (show 0 ≤ 4 * endCos by linarith [endCos_spec.1])
    linarith
  set φ : ℝ → ℝ := fun l => -Real.arcsin (x.im / bandGrowth l)
  have hφc : ContinuousOn φ (Icc a 0) := (Real.continuous_arcsin.comp_continuousOn
    (continuousOn_const.div continuous_bandGrowth.continuousOn
      fun l hl => by linarith [(hg l hl).1])).neg
  have hsh : Continuous bandShift := Real.smoothTransition.continuous.comp (by fun_prop)
  have hpl : ContinuousOn (fun l => bandPlace l (φ l)) (Icc a 0) :=
    ((continuous_const.sub hsh).continuousOn.mul (continuousOn_const.add
      (continuous_bandGrowth.continuousOn.mul (Real.continuous_cos.comp_continuousOn hφc)))).add
      (hsh.continuousOn.mul (Continuous.continuousOn (by fun_prop)))
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc ha.2 hpl
    (show x.re ∈ Icc (bandPlace a (φ a)) (bandPlace 0 (φ 0)) from
      ⟨hle, by rw [bandPlace_zero]; exact hre⟩)
  obtain ⟨h1, h2⟩ := hg l hl
  have hb : -1 ≤ x.im / bandGrowth l ∧ x.im / bandGrowth l ≤ 1 := by
    obtain ⟨u1, u2⟩ := abs_le.1 h2
    constructor <;> nlinarith [endCos_spec.2.1, endCos_spec.1]
  refine ⟨l, ⟨ha.1.trans hl.1, hl.2⟩, φ l, ?_, Complex.ext ?_ ?_⟩
  · rw [abs_neg]
    have hA : Real.arcsin (4 * endCos) = Real.arctan 4 := by
      rw [← hs4, Real.arcsin_sin (by linarith [arctan_four_pos, Real.pi_pos])
        (Real.arctan_lt_pi_div_two 4).le]
    rw [← hA, abs_le, ← Real.arcsin_neg]
    exact ⟨Real.monotone_arcsin (abs_le.1 h2).1, Real.monotone_arcsin (abs_le.1 h2).2⟩
  · simp only [bandPoint, if_pos hl.2]
    exact he.symm
  · simp only [bandPoint, abs_of_nonpos hl.2, neg_neg, φ, Real.sin_neg, mul_neg,
      Real.sin_arcsin hb.1 hb.2]
    field_simp

/-- Near the middle the first disc and the band cover. -/
theorem disc_or_band {x : ℂ} (hy : |x.im| ≤ 4 * endCos) (hre : x.re ≤ 0)
    (h4 : -4 ≤ x.re) :
    ‖x + 4‖ ≤ 1 ∨ ∃ l ∈ Icc (-3 : ℝ) 0, ∃ φ, |φ| ≤ Real.arctan 4 ∧ x = bandPoint l φ := by
  by_cases hd : ‖x + 4‖ ≤ 1
  · exact Or.inl hd
  right
  have hg : bandGrowth (-3) = 1 := bandGrowth_neg_three
  refine exists_bandPoint_of_le ⟨le_rfl, by norm_num⟩ (by rwa [hg, mul_one]) hre ?_
  rw [bandPlace, bandShift_neg_three, hg, div_one, Real.cos_neg, Real.cos_arcsin]
  have h1 : 1 < (x.re + 4) * (x.re + 4) + x.im * x.im := by
    have := (one_lt_sq_iff₀ (norm_nonneg _)).2 (not_le.1 hd)
    simpa [Complex.sq_norm, Complex.normSq_apply] using this
  have : Real.sqrt (1 - x.im ^ 2) ≤ x.re + 4 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

/-- The left half of the fill. -/
theorem smul_leftOutline_cases {g : ℂ} (hg : g ∈ leftOutline) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖s • g + 4‖ ≤ 1 ∨ ∃ l ∈ Icc (-3 : ℝ) 0, ∃ φ, |φ| ≤ Real.arctan 4 ∧
      s • g = bandPoint l φ := by
  obtain ⟨hc, hc', hc2, hs4⟩ := endCos_spec
  obtain ⟨s0, s1⟩ := hs
  rcases hg with ⟨h, h'⟩ | ⟨l₀, hl₀, φ₀, hφ₀, rfl⟩
  · -- over the arc of the first circle
    obtain ⟨f1, f2⟩ := arc_far h h'
    simp only [Complex.add_re, Complex.re_ofNat] at h'
    set N := ‖g‖ ^ 2
    have hN : N = g.re * g.re + g.im * g.im := by rw [← Complex.normSq_apply, ← Complex.sq_norm]
    set k := 15 / N
    have hk : k * N = 15 := div_mul_cancel₀ _ (by linarith : N ≠ 0)
    have hk0 : 0 < k := div_pos (by norm_num) (by linarith)
    have hk1 : k < 1 := (div_lt_one (by linarith)).2 f1
    rcases le_or_gt k s with hks | hks
    · left
      refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.re_ofNat, Complex.im_ofNat, add_zero]
      have h0 : 0 ≤ (1 - s) * (s * N - 15) := mul_nonneg (sub_nonneg.2 s1) (by
        rw [← hk]
        linarith [mul_le_mul_of_nonneg_right hks (show (0 : ℝ) ≤ N by linarith)])
      have e : (s * g.re + 4) * (s * g.re + 4) + s * g.im * (s * g.im) =
          1 - (1 - s) * (s * N - 15) := by linear_combination (-s ^ 2) * hN + s * f2
      linarith
    · have hkre : -4 + endCos ≤ k * g.re := by
        have hu : 15 * -g.re ≤ (4 - endCos) * N := by nlinarith
        have := mul_le_mul_of_nonneg_left hu hk0.le
        rw [show k * ((4 - endCos) * N) = (4 - endCos) * 15 by rw [← hk]; ring] at this
        linarith
      have hcirc : (k * g.re + 4) ^ 2 + (k * g.im) ^ 2 = 1 := by
        linear_combination (-k ^ 2) * hN + k * f2 + (k - 1) * hk
      have him : |k * g.im| ≤ 4 * endCos := by
        refine abs_le_of_sq_le_sq ?_ (by linarith)
        nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ endCos)
          (by linarith : endCos ≤ k * g.re + 4)]
      refine disc_or_band ?_ ?_ ?_
      · rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg s0]
        rw [abs_mul, abs_of_pos hk0] at him
        nlinarith [abs_nonneg g.im]
      · rw [Complex.smul_re, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos s0 (by linarith)
      · rw [Complex.smul_re, smul_eq_mul]
        nlinarith
  · -- over the side of the band
    obtain ⟨hg1, hre, him, hlo, hre0⟩ := side_spec hl₀ hφ₀
    set g := bandPoint l₀ φ₀
    have hx0 : (s • g).re ≤ 0 := by
      rw [Complex.smul_re, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos s0 hre0
    have hxre : g.re ≤ (s • g).re := by
      rw [Complex.smul_re, smul_eq_mul]
      nlinarith
    have hxim : |(s • g).im| ≤ 4 * endCos * bandGrowth l₀ := by
      rw [← him, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg s0]
      exact mul_le_of_le_one_left (abs_nonneg _) s1
    rcases le_or_gt |(s • g).im| (4 * endCos) with hY | hY
    · exact disc_or_band hY hx0 (by nlinarith)
    · right
      set Y := |(s • g).im| / (4 * endCos)
      obtain ⟨a, ha, hay⟩ := intermediate_value_Icc hl₀.1 continuous_bandGrowth.continuousOn
        (show Y ∈ Icc (bandGrowth (-3)) (bandGrowth l₀) from
          ⟨by rw [bandGrowth_neg_three]; exact (one_le_div (by linarith)).2 hY.le,
            (div_le_iff₀ (by linarith)).2 (by linarith)⟩)
      have hya : |(s • g).im| = 4 * endCos * bandGrowth a := by
        rw [hay]
        simp only [Y]
        field_simp
      have hga : 0 < bandGrowth a := hay ▸ div_pos (by linarith) (by linarith)
      refine exists_bandPoint_of_le ⟨ha.1, ha.2.trans hl₀.2⟩ hya.le hx0 ?_
      have hcos : Real.cos (-Real.arcsin ((s • g).im / bandGrowth a)) = endCos := by
        have hsq : ((s • g).im / bandGrowth a) ^ 2 = (4 * endCos) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos hga, hya, mul_div_assoc, div_self hga.ne', mul_one]
        rw [Real.cos_neg, Real.cos_arcsin, hsq, show 1 - (4 * endCos) ^ 2 = endCos ^ 2 by linarith,
          Real.sqrt_sq (by linarith)]
      rw [show bandPlace a (-Real.arcsin ((s • g).im / bandGrowth a)) =
        bandPlace a (Real.arctan 4) by rw [bandPlace, bandPlace, hcos]; rfl]
      refine le_trans ?_ (hre ▸ hxre)
      rcases ha.2.eq_or_lt with e | e
      · rw [e]
      · exact (bandPlace_strictMono ha.1 e hl₀.2 (Real.cos_arctan_pos 4)).le

/-- **The fill consists of the two discs and the band.** -/
theorem kinkFill_cases {x : ℂ} (hx : x ∈ kinkFill) : ‖x + 4‖ ≤ 1 ∨ ‖4 - x‖ ≤ 1 ∨
    ∃ l ∈ Icc (-3 : ℝ) 3, ∃ φ, |φ| ≤ Real.arctan 4 ∧ x = bandPoint l φ := by
  obtain ⟨s, ⟨s0, s1⟩, c, hc, rfl⟩ := hx
  rcases kinkRimPoint_cases (edgeMap_inv_mem hc).1 with h | h <;>
    rcases smul_leftOutline_cases h ⟨s0, s1.le⟩ with h' | ⟨l, hl, φ, hφ, h'⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inr ⟨l, ⟨hl.1, by linarith [hl.2]⟩, φ, hφ, h'⟩)
  · refine Or.inr (Or.inl ?_)
    rw [← Complex.norm_conj, map_sub, Complex.conj_ofNat]
    change ‖s • -conj (kinkOutline c) + 4‖ ≤ 1 at h'
    rwa [smul_neg, neg_add_eq_sub, Complex.real_smul, ← Complex.conj_ofReal s, ← map_mul,
      ← Complex.real_smul] at h'
  · have hx : s • kinkOutline c = -conj (bandPoint l φ) := by
      rw [← h', smul_neg, map_neg, neg_neg]
      show s • kinkOutline c = conj (s • conj (kinkOutline c))
      simp [Complex.real_smul]
    rcases hl.2.eq_or_lt with e | e
    · refine Or.inr (Or.inr ⟨0, by norm_num, φ, hφ, ?_⟩)
      rw [hx, e]
      apply Complex.ext <;> simp [bandPoint, bandPlace_zero]
    · exact Or.inr (Or.inr ⟨-l, ⟨by linarith, by linarith [hl.1]⟩, φ, hφ,
        hx.trans (bandPoint_neg l φ e.ne).symm⟩)

/-- A place of the kinky handle less its twisted child is that of a low level. -/
theorem exists_levelPlace_eq_kinkPlace {n : ℤ} {w : ℂ × ℂ} (hw : w ∈ kinkBody n) :
    ∃ w' ∈ levelBody n, ‖w'.2‖ ≤ 1 / 2 ∧ levelPlace n w' = kinkPlace n w := by
  have hw1 : w ∈ closedBall (0 : ℂ × ℂ) 1 := by
    rcases hw with ⟨⟨p, e⟩, ⟨hp, hpe⟩, rfl⟩ | ⟨z, hz, rfl⟩
    · exact bijOn_toHandle.mapsTo
        (mapsTo_twist n (stagePoint_mem_offHole hp (mem_closedBall_zero_iff.1 hpe))).1
    · exact mapsTo_childCore false hz
  obtain ⟨h1, h2⟩ := handle_bound hw1
  have hr : levelRadius ((1 / 2 : ℝ) • w.2) = 1 / 2 := max_eq_left (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith)
  have hbase : levelBase ((1 / 2 : ℝ) • w.2) = w.2 := by
    rw [levelBase, hr, inv_smul_smul₀ (by norm_num)]
  have hhalf : ‖(1 / 2 : ℝ) • w.2‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  refine ⟨(w.1, (1 / 2 : ℝ) • w.2), ⟨mem_handle h1 (hhalf.trans (by norm_num)), ?_⟩, hhalf, ?_⟩
  · show (w.1, levelBase ((1 / 2 : ℝ) • w.2)) ∈ kinkBody n
    rwa [hbase]
  · show thicken (levelPush ((1 / 2 : ℝ) • w.2))
      (kinkPlace n (w.1, levelBase ((1 / 2 : ℝ) • w.2))) = _
    rw [hbase, levelPush, hr, show (2 * (1 / 2 : ℝ) - 1) / 4 = 0 by norm_num, thicken_zero]

/-- **The zero section over the fill is in the low part of the rest of the handle.** -/
theorem exists_levelPlace_eq_of_mem_kinkFill {X : Type*} [TopologicalSpace X] {n : ℤ}
    (hn : n = 1 ∨ n = -1) {K : ℂ × ℂ → X} (hK : IsPlumbed n K) {x : ℂ} (hx : x ∈ kinkFill) :
    ∃ w ∈ levelBody n, ‖w.2‖ ≤ 1 / 2 ∧ K (levelPlace n w) = K (x, 0) := by
  obtain ⟨w, hw, he⟩ : ∃ w ∈ kinkBody n, K (kinkPlace n w) = K (x, 0) := by
    rcases kinkFill_cases hx with h | h | ⟨l, hl, φ, hφ, rfl⟩
    · obtain ⟨w, hw, e⟩ := exists_kinkPlace_eq_boxPlace hn (a := (x + 4, 0)) h (by simp)
        (by simp [boxWidth_pos.le])
      exact ⟨w, hw, by rw [e, boxPlace]; simp⟩
    · set b := decide (n = -1)
      have hb : ‖sheetFlip b (x - 4)‖ ≤ 1 := by
        rw [PlumbedDiscs.norm_sheetFlip, norm_sub_rev]
        exact h
      obtain ⟨w, hw, e⟩ := exists_kinkPlace_eq_boxPlace hn (a := (0, sheetFlip b (x - 4)))
        (by simp) hb (by simp [boxWidth_pos.le])
      refine ⟨w, hw, e ▸ (hK.plumbed _ (by simp) hb).trans (congrArg K (Prod.ext ?_ ?_))⟩
      · simp [plumbMate, b, sheetFlip_sheetFlip]
      · simp only [plumbMate]
        cases decide (n = -1) <;> simp [sheetFlip]
    · obtain ⟨w, hw, e⟩ := exists_kinkPlace_eq_bandMap hn hK hl hφ (e := 0) (by simp)
      exact ⟨w, hw, by rw [e, bandMap]; simp⟩
  obtain ⟨w', hw', hhalf, e⟩ := exists_levelPlace_eq_kinkPlace hw
  exact ⟨w', hw', hhalf, by rw [e, he]⟩

end

end DiscEmbedding.CapModel
