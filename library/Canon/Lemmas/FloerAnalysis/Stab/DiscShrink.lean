/-
A radial map of the plane that shrinks a disc away from finitely many points.
-/
import Canon.Lemmas.FloerAnalysis.Stab.NeckBlend

/-!
# Shrinking a disc away from finitely many points

A radial map about a point near the origin is the identity outside the disc of radius `39/10` and
takes the disc of radius `16/5` so close to its centre that it misses given points, and at the
points it takes to them it is differentiable with positive Jacobian.

## Main results

* `FloerAnalysis.Stab.exists_shrink`: the map.
-/

noncomputable section

open Set Filter Metric Complex HeegaardFloer.ModelDisk
open scoped Topology ComplexConjugate

namespace FloerAnalysis.Stab

/-- The radial map about `a` with factor `ε` for `‖z - a‖ ^ 2 ≤ 11`, one from `b` on. -/
private def radial (a : ℂ) (ε b : ℝ) (z : ℂ) : ℂ :=
  a + (ε + (1 - ε) * cutUnit ((normSq (z - a) - 11) / (b - 11)) : ℝ) * (z - a)

/-- The derivative of a radial map with affine factor. -/
private theorem exists_hasFDerivAt_affine (a : ℂ) {A B : ℝ} (hB : 0 ≤ B) {z : ℂ}
    (hpos : 0 < A + B * normSq (z - a)) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun v => a + ((A + B * normSq (v - a) : ℝ) : ℂ) * (v - a)) L z ∧ 0 < L.det := by
  set u := z - a with hu
  set L : ℂ →L[ℝ] ℂ := ((A + 2 * B * normSq u : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ +
    ((B : ℂ) * u ^ 2) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL
  refine ⟨L, ?_, ?_⟩
  · have hP := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).mul
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a))
    have h := (((hP.const_mul (B : ℂ)).const_add (A : ℂ)).mul
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a)).const_add a
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv ?_
    · simp [← Complex.mul_conj]
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [hL, hu, ← Complex.mul_conj]
      ring
  · have h1 : clmHol L = ((A + 2 * B * normSq u : ℝ) : ℂ) := by
      simp [clmHol, hL]
      ring_nf
      simp [Complex.I_sq]
      ring
    have h2 : clmAnti L = (B : ℂ) * u ^ 2 := by
      simp [clmAnti, hL]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [clm_det, h1, h2, map_mul, map_pow, normSq_ofReal, normSq_ofReal]
    have hs := normSq_nonneg u
    nlinarith [mul_pos hpos (show 0 < A + B * normSq u + 2 * (B * normSq u) by
      nlinarith [mul_nonneg hB hs])]

/-- **Shrinking a disc away from finitely many points.** -/
theorem exists_shrink {F : Set ℂ} (hF : F.Finite) :
    ∃ ρ : ℂ → ℂ, Continuous ρ ∧ Function.Injective ρ ∧ MapsTo ρ (ball 0 4) (ball 0 4) ∧
      SurjOn ρ (ball 0 4) (ball 0 4) ∧ (∀ z, 39 / 10 ≤ ‖z‖ → ρ z = z) ∧
      (∀ z, ‖z‖ ≤ 16 / 5 → ρ z ∉ F) ∧
      ∀ z, ρ z ∈ F → ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt ρ L z ∧ 0 < L.det := by
  obtain ⟨a, ha, haF⟩ : ∃ a ∈ ball (0 : ℂ) (1 / 20), a ∉ F :=
    ((infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 (by norm_num))).sdiff hF).nonempty
  rw [mem_ball_zero_iff] at ha
  obtain ⟨b, hb, hbS⟩ := ((Ioo_infinite (show (14 : ℝ) < 72 / 5 by norm_num)).sdiff
    (hF.image fun q => normSq (q - a))).nonempty
  obtain ⟨ε, hεF, hε0, hε1⟩ : ∃ ε : ℝ, (∀ q ∈ F, ε ^ 2 * 11 < normSq (q - a)) ∧ 0 < ε ∧ ε < 1 := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ F, ε ^ 2 * 11 < normSq (q - a) := by
      refine nhdsWithin_le_nhds ((hF.eventually_all).2 fun q hq => ?_)
      exact (((continuous_id (X := ℝ)).pow 2).mul continuous_const).continuousAt.eventually_lt
        continuousAt_const
        (by simpa using (normSq_pos.2 (sub_ne_zero.2 fun h : q = a => haF (h ▸ hq))))
    obtain ⟨ε, h1, h2⟩ := (h.and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  have hb11 : 0 < b - 11 := by linarith [hb.1]
  set m : ℝ → ℝ := fun s => ε + (1 - ε) * cutUnit ((s - 11) / (b - 11)) with hm
  have hm0 : ∀ s, ε ≤ m s := fun s => le_add_of_nonneg_right
    (mul_nonneg (by linarith) (cutUnit_mem _).1)
  have hm1 : ∀ s, m s ≤ 1 := fun s => by
    have := mul_le_of_le_one_right (show 0 ≤ 1 - ε by linarith)
      (cutUnit_mem ((s - 11) / (b - 11))).2
    simp only [hm]; linarith
  have hmm : Monotone m := fun s t h => by
    simp only [hm, cutUnit]
    gcongr
  have hmε : ∀ s ≤ 11, m s = ε := fun s h => by
    have h0 : (s - 11) / (b - 11) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hb11.le
    simp [hm, cutUnit_of_nonpos h0]
  have hmone : ∀ s, b ≤ s → m s = 1 := fun s h => by
    have h0 : 1 ≤ (s - 11) / (b - 11) := (one_le_div hb11).2 (by linarith)
    simp [hm, cutUnit_of_one_le h0]
  have hρ : ∀ z, radial a ε b z = a + (m (normSq (z - a)) : ℂ) * (z - a) := fun z => rfl
  have hns : ∀ z, normSq (radial a ε b z - a) = m (normSq (z - a)) ^ 2 * normSq (z - a) :=
    fun z => by
    rw [hρ, add_sub_cancel_left, map_mul, normSq_ofReal, sq]
  have hφ : StrictMonoOn (fun s => m s ^ 2 * s) (Ici 0) := fun s hs t ht hst => by
    have h1 : m s ^ 2 ≤ m t ^ 2 := pow_le_pow_left₀ (hε0.le.trans (hm0 s)) (hmm hst.le) 2
    have h2 : 0 < m t ^ 2 := pow_pos (hε0.trans_le (hm0 t)) 2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hs) ((mul_lt_mul_iff_right₀ h2).2 hst)
  have hfar : ∀ z, 39 / 10 ≤ ‖z‖ → radial a ε b z = z := fun z hz => by
    have h1 : 77 / 20 ≤ ‖z - a‖ := by linarith [norm_sub_norm_le z a]
    rw [hρ, hmone _ (by rw [normSq_eq_norm_sq]; nlinarith [hb.2])]
    simp
  have hnear : ∀ z, radial a ε b z ∈ F → 11 < normSq (z - a) := fun z hz => by
    by_contra h
    push Not at h
    refine absurd (hεF _ hz) (not_lt.2 ?_)
    rw [hns, hmε _ h]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg ε)
  refine ⟨radial a ε b, ?_, fun z z' h => ?_, fun z hz => ?_, fun w hw => ?_, hfar,
    fun z hz hzF => ?_, fun z hz => ?_⟩
  · exact continuous_const.add ((continuous_ofReal.comp (continuous_const.add
      (continuous_const.mul (continuous_cutUnit.comp (((continuous_normSq.comp
        (continuous_id.sub continuous_const)).sub continuous_const).div_const _))))).mul
          (continuous_id.sub continuous_const))
  · have hs : normSq (z - a) = normSq (z' - a) := hφ.injOn (normSq_nonneg _) (normSq_nonneg _)
      (by simp only [← hns, h])
    rw [hρ, hρ, hs, add_right_inj] at h
    have hne : (m (normSq (z' - a)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (hε0.trans_le (hm0 _)).ne'
    simpa using mul_left_cancel₀ hne h
  · rw [mem_ball_zero_iff] at hz ⊢
    have hcomb : radial a ε b z =
        ((1 - m (normSq (z - a)) : ℝ) : ℂ) * a + (m (normSq (z - a)) : ℂ) * z := by
      rw [hρ]; push_cast; ring
    have h0 : 0 < m (normSq (z - a)) := hε0.trans_le (hm0 _)
    rw [hcomb]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg (sub_nonneg.2 (hm1 _))]
    nlinarith [mul_lt_mul_of_pos_left hz h0, mul_le_mul_of_nonneg_left
      (show ‖a‖ ≤ 4 by linarith) (sub_nonneg.2 (hm1 (normSq (z - a))))]
  · set d := normSq (w - a)
    obtain ⟨s, hs, hsd⟩ : ∃ s ∈ Icc 0 (max d b), m s ^ 2 * s = d := by
      have hc : Continuous fun s => m s ^ 2 * s := ((continuous_const.add (continuous_const.mul
        (continuous_cutUnit.comp ((continuous_id.sub continuous_const).div_const _)))).pow 2).mul
          continuous_id
      refine intermediate_value_Icc (le_max_of_le_right (by linarith)) hc.continuousOn ⟨?_, ?_⟩
      · simpa using normSq_nonneg (w - a)
      · simp [hmone _ (le_max_right d b)]
    have hm' : (m s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hε0.trans_le (hm0 s)).ne'
    refine ⟨a + (w - a) / (m s : ℂ), ?_, ?_⟩
    · have hval : radial a ε b (a + (w - a) / (m s : ℂ)) = w := by
        have : normSq ((w - a) / (m s : ℂ)) = s := by
          rw [map_div₀, normSq_ofReal]
          field_simp [(hε0.trans_le (hm0 s)).ne']
          linarith [hsd]
        rw [hρ, add_sub_cancel_left, this, mul_div_cancel₀ _ hm', add_sub_cancel]
      rw [mem_ball_zero_iff] at hw ⊢
      by_contra h
      push Not at h
      rw [hfar _ (by linarith)] at hval
      rw [hval] at h
      exact absurd hw (not_lt.2 h)
    · have : normSq ((w - a) / (m s : ℂ)) = s := by
        rw [map_div₀, normSq_ofReal]
        field_simp [(hε0.trans_le (hm0 s)).ne']
        linarith [hsd]
      rw [hρ, add_sub_cancel_left, this, mul_div_cancel₀ _ hm', add_sub_cancel]
  · have h1 : ‖z - a‖ ≤ 13 / 4 := by linarith [norm_sub_le z a]
    refine (hnear z hzF).not_ge ?_
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z - a)]
  · have h11 := hnear z hz
    have hne : normSq (z - a) ≠ b := fun h => hbS ⟨_, hz, by
      show normSq (radial a ε b z - a) = b
      rw [hns, hmone _ h.ge, h]; ring⟩
    obtain ⟨A, B, hB, hAB⟩ : ∃ A B : ℝ, 0 ≤ B ∧ ∀ᶠ v in 𝓝 z,
        m (normSq (v - a)) = A + B * normSq (v - a) := by
      have hc : ContinuousAt (fun v : ℂ => normSq (v - a)) z :=
        (continuous_normSq.comp (continuous_id.sub continuous_const)).continuousAt
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨ε - (1 - ε) * 11 / (b - 11), (1 - ε) / (b - 11),
          div_nonneg (by linarith) hb11.le, ?_⟩
        filter_upwards [hc.eventually (Ioo_mem_nhds h11 h)] with v hv
        simp only [hm, cutUnit_of_mem (div_nonneg (show 0 ≤ normSq (v - a) - 11 by linarith [hv.1])
          hb11.le) ((div_le_one hb11).2 (by linarith [hv.2]))]
        field_simp
        ring
      · refine ⟨1, 0, le_rfl, ?_⟩
        filter_upwards [hc.eventually (Ioi_mem_nhds h)] with v hv
        simp [hmone _ (le_of_lt hv)]
    obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_affine a hB (A := A) (z := z) (by
      rw [← hAB.self_of_nhds]; exact hε0.trans_le (hm0 _))
    exact ⟨L, hL.congr_of_eventuallyEq (hAB.mono fun v hv => by rw [hρ, hv]), hdet⟩

end FloerAnalysis.Stab
