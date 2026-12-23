/-
The region inside the outline of a kinky handle.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.RimTurns
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.StarMoves

/-!
# The fill of the outline

The cone from `0` on the outline is open and holds the two open unit discs about `-4` and `4` and
the band between its sides.

## Main definitions

* `DiscEmbedding.StageHandle.kinkFill`: the open cone.

## Main results

* `DiscEmbedding.StageHandle.exists_outlineMove`: a move of the unit circle onto the outline.
* `DiscEmbedding.StageHandle.disc_mem_kinkFill`, `DiscEmbedding.StageHandle.band_mem_kinkFill`:
  what it holds.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The open cone from `0` on the outline. -/
def kinkFill : Set ℂ :=
  {x | ∃ s ∈ Ico (0 : ℝ) 1, ∃ c : ℂ, ‖c‖ = 1 ∧ x = s • kinkOutline c}

/-- The circle goes onto the outline by a move, the cone inside. -/
theorem exists_outlineMove : ∃ Q : ℂ ≃ₜ ℂ, (∀ x, 7 ≤ ‖x‖ → Q x = x) ∧
    (∀ c, ‖c‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1, Q (s • c) = s • kinkOutline c) ∧
      Q '' ball 0 1 = kinkFill := by
  obtain ⟨v0, v1, v2⟩ := outlineDir_values
  obtain ⟨Q, hQ, hQc⟩ := CapModel.exists_homeomorph_star (R := 7) continuousOn_kinkOutline
    (fun c hc => (kinkOutline_spec hc).1) (by norm_num)
    (fun c hc => (kinkOutline_spec hc).2.trans_lt (by norm_num)) injOn_outlineDir
    (t₀ := 0) (t₁ := 1 / 4) (t₂ := 3 / 4) (a₀ := 1 / 4) (a₁ := 1 / 2) (a₂ := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) v0 v1 v2
  refine ⟨Q, hQ, hQc, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, ⟨le_rfl, one_pos⟩, 1, norm_one,
        by simpa using hQc 1 norm_one 0 ⟨le_rfl, zero_le_one⟩⟩
    · have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
      refine ⟨‖y‖, ⟨norm_nonneg y, hy⟩, _, hn, ?_⟩
      rw [← hQc _ hn _ ⟨norm_nonneg y, hy.le⟩, smul_inv_smul₀ (norm_ne_zero_iff.2 hy0)]
  · rintro ⟨s, ⟨h0, h1⟩, c, hc, rfl⟩
    refine ⟨s • c, ?_, hQc c hc s ⟨h0, h1.le⟩⟩
    rwa [mem_ball_zero_iff, norm_smul, hc, mul_one, Real.norm_of_nonneg h0]

theorem kinkRimPoint_notMem_kinkFill {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    kinkRimPoint p ∉ kinkFill := by
  rintro ⟨s, ⟨h0, h1⟩, c, hc, he⟩
  obtain ⟨hq, -⟩ := edgeMap_inv_mem hc
  have hs : 0 < s := lt_of_le_of_ne h0 fun h => kinkRimPoint_ne_zero hp (by rw [he, ← h, zero_smul])
  have he' : kinkRimPoint p = s • kinkRimPoint (Function.invFunOn edgeMap edge c) := he
  have hpq := eq_of_kinkRimPoint_eq_smul hq hp hs he'
  rw [hpq] at he'
  have : (1 - s) • kinkRimPoint p = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact he'
  rcases smul_eq_zero.1 this with h | h
  exacts [absurd h (by linarith), kinkRimPoint_ne_zero hp h]

/-- A point before the outline on every ray is in the fill. -/
theorem mem_kinkFill_of {x : ℂ}
    (h : ∀ p ∈ edge, ∀ k : ℝ, 0 < k → k ≤ 1 → kinkRimPoint p = k • x → False) : x ∈ kinkFill := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, ⟨le_rfl, one_pos⟩, 1, norm_one, by simp⟩
  obtain ⟨v0, v1, v2⟩ := outlineDir_values
  obtain ⟨G, hGn, -, hG⟩ := CapModel.exists_turnMove continuousOn_outlineDir injOn_outlineDir
    mapsTo_outlineDir (t₀ := 0) (t₁ := 1 / 4) (t₂ := 3 / 4) (a₀ := 1 / 4) (a₁ := 1 / 2) (a₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) v0 v1 v2
  set c := G.symm (‖x‖⁻¹ • x)
  have hc : ‖c‖ = 1 := by
    rw [← hGn, G.apply_symm_apply, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hdir : outlineDir c = ‖x‖⁻¹ • x := by
    have := hG c hc 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul, one_smul, G.apply_symm_apply] at this
    exact this.symm
  have hγ := (kinkOutline_spec hc).1
  set k := ‖kinkOutline c‖ * ‖x‖⁻¹
  have hk : kinkOutline c = k • x := by
    rw [mul_smul, ← hdir, outlineDir, smul_inv_smul₀ (norm_ne_zero_iff.2 hγ)]
  have hk0 : 0 < k := mul_pos (norm_pos_iff.2 hγ) (inv_pos.2 (norm_pos_iff.2 hx))
  rcases le_or_gt k 1 with hk1 | hk1
  · exact (h _ (edgeMap_inv_mem hc).1 k hk0 hk1 hk).elim
  · exact ⟨k⁻¹, ⟨(inv_pos.2 hk0).le, inv_lt_one_of_one_lt₀ hk1⟩, c, hc,
      by rw [hk, inv_smul_smul₀ hk0.ne']⟩

/-- The two halves are checked on the side of the first disc. -/
theorem mem_kinkFill_left {x : ℂ} (hx : x.re ≤ 0)
    (h : ∀ k : ℝ, 0 < k → k ≤ 1 → k • x ∉ leftOutline) : x ∈ kinkFill :=
  mem_kinkFill_of fun p hp k hk hk1 he => h k hk hk1 (he ▸ mem_leftOutline hp
    (by rw [he, Complex.smul_re, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos hk.le hx))

theorem mem_kinkFill_right {x : ℂ} (hx : 0 ≤ x.re)
    (h : ∀ k : ℝ, 0 < k → k ≤ 1 → k • -conj x ∉ leftOutline) : x ∈ kinkFill :=
  mem_kinkFill_of fun p hp k hk hk1 he => h k hk hk1 (by
    have := mem_leftOutline_of_nonneg hp (by
      rw [he, Complex.smul_re, smul_eq_mul]; exact mul_nonneg hk.le hx)
    rwa [he, Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_neg, ← Complex.real_smul]
      at this)

theorem disc_ray {x : ℂ} (hx : ‖x + 4‖ < 1) (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) :
    k • x ∉ leftOutline := by
  rintro (⟨h, h'⟩ | ⟨l, hl, φ, hφ, he⟩)
  · obtain ⟨f1, f2⟩ := arc_far h h'
    rw [norm_smul, Real.norm_of_nonneg hk.le, mul_pow] at f1 f2
    rw [Complex.smul_re, smul_eq_mul] at f2
    have e := (sq_lt_one_iff₀ (norm_nonneg _)).2 hx
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.re_ofNat, Complex.im_ofNat, add_zero] at e
    rw [Complex.sq_norm, Complex.normSq_apply] at f1 f2
    set N := x.re * x.re + x.im * x.im
    have h15 : 15 < k * N := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hk1) (show 0 ≤ k * N - 15 by linarith)]
  · obtain ⟨hg, -, him, hlo, -⟩ := side_spec hl hφ
    have hk' : 1 ≤ k⁻¹ := (one_le_inv₀ hk).2 hk1
    obtain ⟨-, h1⟩ := ray_disc hg hk' hlo him (by rw [← he, inv_smul_smul₀ hk.ne']; exact hx.le)
    rw [← he, inv_smul_smul₀ hk.ne'] at h1
    exact hx.ne h1

/-- **The fill holds the two open discs.** -/
theorem disc_mem_kinkFill {x : ℂ} (hx : ‖x + 4‖ < 1 ∨ ‖4 - x‖ < 1) : x ∈ kinkFill := by
  rcases hx with hx | hx
  · refine mem_kinkFill_left ?_ (disc_ray hx)
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans hx.le)
    simp only [Complex.add_re, Complex.re_ofNat] at this
    linarith
  · refine mem_kinkFill_right ?_ (disc_ray ?_)
    · have := abs_le.1 ((Complex.abs_re_le_norm _).trans hx.le)
      simp only [Complex.sub_re, Complex.re_ofNat] at this
      linarith
    · rwa [show -conj x + 4 = conj (4 - x) by rw [map_sub, Complex.conj_ofNat]; ring,
        Complex.norm_conj]

theorem band_ray {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 0) (hφ : |φ| < Real.arctan 4) (k : ℝ)
    (hk : 0 < k) (hk1 : k ≤ 1) : k • bandPoint l φ ∉ leftOutline := by
  obtain ⟨hc, hc', -, hs⟩ := endCos_spec
  have ha := Real.arctan_lt_pi_div_two 4
  have hcos : endCos < Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) ha.le hφ
  have hg : 1 ≤ bandGrowth l := (one_le_bandRadius hl.1).trans (bandGrowth_mem hl.1 hl.2).1
  set z := bandPoint l φ with hz
  have hre : z.re = bandPlace l φ := by simp [hz, bandPoint, hl.2]
  have hle : z.re ≤ 0 := by
    rw [hre]
    rcases hl.2.eq_or_lt with rfl | h
    · rw [bandPlace_zero]
    · exact (bandPlace_neg hl.1 h (le_of_lt (lt_trans (by linarith) hcos))).le
  have him : |z.im| < 4 * endCos * bandGrowth l := by
    simp only [hz, bandPoint, abs_of_nonpos hl.2, neg_neg, abs_neg, abs_mul,
      abs_of_nonneg (show 0 ≤ bandGrowth l by linarith)]
    rw [mul_comm (4 * endCos), ← hs]
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    rw [← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi arctan_four_pos.le
      (by linarith [Real.pi_pos])), abs_lt]
    obtain ⟨p1, p2⟩ := abs_lt.1 hφ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi arctan_four_pos.le
      (by linarith [Real.pi_pos])), ← Real.sin_neg]
    exact ⟨Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) p1,
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) ha.le p2⟩
  have hlow : -4 + endCos * bandGrowth l < z.re := by
    rw [hre]
    refine lt_of_lt_of_le ?_ (bandPlace_bound hl.1 hl.2)
    nlinarith
  rintro (⟨h, h'⟩ | ⟨l', hl', ψ, hψ, he⟩)
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.re_ofNat] at h'
    nlinarith
  · obtain ⟨hg', hre', him', -, -⟩ := side_spec hl' hψ
    rw [← he, Complex.smul_re, smul_eq_mul] at hre'
    rw [← he, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hk] at him'
    have hgl : bandGrowth l' < bandGrowth l := by
      have : 4 * endCos * bandGrowth l' < 4 * endCos * bandGrowth l := by
        rw [← him']
        nlinarith [abs_nonneg z.im]
      exact lt_of_mul_lt_mul_left this (by linarith)
    have hll : l' < l := by
      by_contra hge
      exact absurd (bandGrowth_le hl.1 (not_lt.1 hge) hl'.2) (not_le.2 hgl)
    have h1 := bandPlace_strictMono hl'.1 hll hl.2 (Real.cos_arctan_pos 4)
    have h2 : bandPlace l (Real.arctan 4) ≤ bandPlace l φ := by
      simp only [bandPlace]
      obtain ⟨s0, s1⟩ := bandShift_mem l
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcos.le (show 0 ≤ bandGrowth l by linarith)) (sub_nonneg.2 s1)
      rw [show Real.cos (Real.arctan 4) = endCos from rfl]
      linarith
    nlinarith

/-- **The fill holds the band between its sides.** -/
theorem band_mem_kinkFill {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) (hφ : |φ| < Real.arctan 4) :
    bandPoint l φ ∈ kinkFill := by
  have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc (abs_le.1
    (hφ.le.trans (Real.arctan_lt_pi_div_two 4).le))
  rcases le_or_gt l 0 with h | h
  · refine mem_kinkFill_left ?_ (band_ray ⟨hl.1, h⟩ hφ)
    simp only [bandPoint, if_pos h]
    rcases h.eq_or_lt with rfl | h
    · rw [bandPlace_zero]
    · exact (bandPlace_neg hl.1 h hcos).le
  · refine mem_kinkFill_right ?_ ?_
    · simp only [bandPoint, if_neg (not_le.2 h)]
      exact neg_nonneg.2 (bandPlace_neg (by linarith [hl.2]) (by linarith) hcos).le
    · rw [← bandPoint_neg l φ h.ne']
      exact band_ray ⟨by linarith [hl.2], by linarith⟩ hφ

end

end StageHandle

end DiscEmbedding
