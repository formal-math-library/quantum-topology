/-
First lemmas: discs across a surface.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints
import Canon.Lemmas.Manifold.EquationFactor

/-!
# Discs across a surface: first lemmas
-/

open Complex Filter Metric Set Topology
open scoped ContDiff ComplexConjugate Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

section Plane

variable {δ : ℝ} {c : ℕ → (ℂ → ℂ × ℂ) → ℤ}

/-- Numbers of intersections of vertical discs. -/
private theorem eventually_eq_vertical (hδ : 0 < δ)
    (h2 : ∀ H : ℝ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ H → (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ = 1 →
      ‖H (t, z)‖ ≤ δ ∧ (H (t, z)).2 ≠ 0) →
        ∀ᶠ n in atTop, c n (fun z => H (0, z)) = c n fun z => H (1, z))
    {a : ℂ} (ha : a ≠ 0) (haδ : ‖a‖ ≤ δ) :
    ∀ᶠ n in atTop, c n (fun z => (0, a * z)) = c n fun z => (0, δ * z) := by
  have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  have h3 := h2 (fun p => (0, exp ((1 - p.1) * log a + p.1 * log δ) * p.2))
    (contDiff_const.prodMk ((contDiff_exp.comp
      (((contDiff_const.sub (ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_const).add
        ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))).mul contDiff_snd))
    fun t ht z hz => ⟨?_, mul_ne_zero (exp_ne_zero _)
      (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))⟩
  · simpa [exp_log ha, exp_log hδ'] using h3
  · rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul, hz, mul_one, norm_exp]
    have h4 : ((1 - t) * log a + t * log δ : ℂ).re = (1 - t) * Real.log ‖a‖ + t * Real.log δ := by
      simp [log_re, abs_of_pos hδ]
    rw [h4, ← Real.le_log_iff_exp_le hδ]
    have h5 := Real.log_le_log (norm_pos_iff.2 ha) haδ
    nlinarith [ht.1, ht.2]

/-- Numbers of intersections of small discs across the horizontal plane. -/
private theorem eventually_eq_of_norm_lt (hδ : 0 < δ)
    (h2 : ∀ H : ℝ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ H → (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ = 1 →
      ‖H (t, z)‖ ≤ δ ∧ (H (t, z)).2 ≠ 0) →
        ∀ᶠ n in atTop, c n (fun z => H (0, z)) = c n fun z => H (1, z))
    {G : ℂ → ℂ × ℂ} {A : ℂ →L[ℝ] ℂ × ℂ} (hG : HasFDerivAt G A 0) (hG0 : (G 0).2 = 0)
    (hGδ : ‖G 0‖ < δ) (hA : ‖(A 1).2 + I * (A I).2‖ < ‖(A 1).2 - I * (A I).2‖) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (∀ z : ℂ, ‖z‖ = 1 → ‖G (s * z)‖ ≤ δ ∧ (G (s * z)).2 ≠ 0) ∧
      ∀ G' : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G' → (∀ z : ℂ, ‖z‖ = 1 → G' z = G (s * z)) →
        ∀ᶠ n in atTop, c n G' = c n fun z => (0, δ * z) := by
  set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ ∘L A
  set a := (L 1 - I * L I) / 2 with ha
  set b := (L 1 + I * L I) / 2 with hb
  have hL (v : ℂ) : L v = a * v + b * conj v := Manifold.apply_eq_mul_add_mul_conj L v
  have hab : ‖b‖ < ‖a‖ := by
    rw [ha, hb, norm_div, norm_div]
    exact div_lt_div_of_pos_right hA (by simp)
  have ha0 : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt hab)
  have hε : 0 < (‖a‖ - ‖b‖) / 2 := by linarith
  set ε := (‖a‖ - ‖b‖) / 2 with hε'
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(G z).2 - L z‖ ≤ ε * ‖z‖ := by
    have := hG.snd.isLittleO.def hε
    filter_upwards [this] with z hz
    rw [hG0, sub_zero, sub_zero] at hz
    exact hz
  have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖G z‖ ≤ δ :=
    (hG.continuousAt.norm.eventually (eventually_lt_nhds hGδ)).mono fun z hz => hz.le
  obtain ⟨η, hη, hη1⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and h4)
  filter_upwards [Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT (show 0 < δ / ‖a‖ by positivity)]
    with s hs hs'
  have hsa : ‖s * a‖ ≤ δ := by
    rw [norm_mul, Complex.norm_of_nonneg hs.1.le, ← le_div_iff₀ (norm_pos_iff.2 ha0)]
    exact hs'.2.le
  have hsz (z : ℂ) (hz : ‖z‖ = 1) : ‖(s : ℂ) * z‖ = s := by
    rw [norm_mul, hz, mul_one, Complex.norm_of_nonneg hs.1.le]
  have hbd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(1 - t) • G (s * z) + t • (0, s * a * z)‖ ≤ δ ∧
        ((1 - t) • G (s * z) + t • (0, s * a * z)).2 ≠ 0 := by
    obtain ⟨h6, h7⟩ := hη1 (s * z) (mem_ball_zero_iff.2 ((hsz z hz).trans_lt hs.2))
    rw [hsz z hz, hL] at h6
    refine ⟨?_, fun h8 => ?_⟩
    · refine (norm_add_le _ _).trans ?_
      have h8 : ‖((0 : ℂ), (s : ℂ) * a * z)‖ ≤ δ := by
        rwa [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul, hz, mul_one]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      nlinarith [ht.1, ht.2]
    · set w := (G (s * z)).2
      have h9 : (s : ℂ) * a * z = -(((1 - t : ℝ) : ℂ) * (s * b * conj z +
          (w - (a * (s * z) + b * conj (s * z))))) := by
        have h10 : ((1 - t : ℝ) : ℂ) * w + t * (s * a * z) = 0 := by simpa using h8
        simp only [map_mul, conj_ofReal]
        push_cast at h10 ⊢
        linear_combination h10
      have h10 := congrArg norm h9
      rw [norm_neg, norm_mul, norm_mul, norm_mul, hz, mul_one, Complex.norm_of_nonneg hs.1.le,
        Complex.norm_of_nonneg (sub_nonneg.2 ht.2)] at h10
      have h11 := norm_add_le ((s : ℂ) * b * conj z) (w - (a * (s * z) + b * conj (s * z)))
      rw [norm_mul, norm_mul, norm_conj, hz, mul_one, Complex.norm_of_nonneg hs.1.le] at h11
      have h12 : (1 - t) * ‖(s : ℂ) * b * conj z + (w - (a * (s * z) + b * conj (s * z)))‖ ≤
          1 * (s * ‖b‖ + ε * s) :=
        mul_le_mul (by linarith [ht.1]) (h11.trans (by linarith)) (norm_nonneg _) zero_le_one
      nlinarith [hs.1]
  refine ⟨fun z hz => by simpa using hbd 0 (by simp) z hz, fun G' hG' hGG => ?_⟩
  have h5 := h2 (fun p => (1 - p.1) • G' p.2 + p.1 • (0, s * a * p.2))
    (((contDiff_const.sub contDiff_fst).smul (hG'.comp contDiff_snd)).add (contDiff_fst.smul
      (contDiff_const.prodMk (contDiff_const.mul contDiff_snd)))) fun t ht z hz => by
        simpa only [hGG z hz] using hbd t ht z hz
  have h6 := eventually_eq_vertical hδ h2 (mul_ne_zero (ofReal_ne_zero.2 hs.1.ne') ha0) hsa
  filter_upwards [h5, h6] with n h5 h6
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h5
  exact h5.trans h6

/-- **Numbers of intersections** of small discs across the horizontal plane are equal up to the
signs of the discs. -/
theorem eventually_eq_sign_mul (hδ : 0 < δ)
    (h2 : ∀ H : ℝ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ H → (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ = 1 →
      ‖H (t, z)‖ ≤ δ ∧ (H (t, z)).2 ≠ 0) →
        ∀ᶠ n in atTop, c n (fun z => H (0, z)) = c n fun z => H (1, z))
    (h3 : ∀ G : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G → (∀ z, ‖z‖ = 1 → ‖G z‖ ≤ δ ∧ (G z).2 ≠ 0) →
      ∀ᶠ n in atTop, c n (fun z => G (conj z)) = -c n G)
    {G : ℂ → ℂ × ℂ} {A : ℂ →L[ℝ] ℂ × ℂ} (hG : HasFDerivAt G A 0) (hG0 : (G 0).2 = 0)
    (hGδ : ‖G 0‖ < δ) (hA : (A 1).2.re * (A I).2.im - (A 1).2.im * (A I).2.re ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ G' : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G' →
      (∀ z : ℂ, ‖z‖ = 1 → G' z = G (s * z)) → ∀ᶠ n in atTop, c n G' =
        SignType.sign ((A 1).2.re * (A I).2.im - (A 1).2.im * (A I).2.re) *
          c n fun z => (0, δ * z) := by
  have h4 : ‖(A 1).2 - I * (A I).2‖ ^ 2 - ‖(A 1).2 + I * (A I).2‖ ^ 2 =
      4 * ((A 1).2.re * (A I).2.im - (A 1).2.im * (A I).2.re) := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    ring
  rcases hA.lt_or_gt with hA | hA
  · have h5 : HasFDerivAt (fun z => G (conj z)) (A ∘L (conjCLE : ℂ →L[ℝ] ℂ)) 0 :=
      HasFDerivAt.comp (g := G) 0 (by simpa using hG) (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    have h6 := eventually_eq_of_norm_lt hδ h2 h5 (by simpa using hG0) (by simpa using hGδ) (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
        map_one, conj_I, map_neg, Prod.snd_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      linarith)
    filter_upwards [h6] with s hs G' hG' hGG
    obtain ⟨h7, h8⟩ := hs
    have h9 := h8 (fun z => G' (conj z)) (hG'.comp (conjCLE : ℂ →L[ℝ] ℂ).contDiff) fun z hz => by
      rw [hGG _ (by rwa [norm_conj]), map_mul, conj_ofReal]
    have h10 := h3 G' hG' fun z hz => by
      have := h7 (conj z) (by rwa [norm_conj])
      rw [hGG z hz]
      simpa using this
    filter_upwards [h9, h10] with n h9 h10
    rw [sign_neg hA, ← h9, h10]
    simp
  · have h6 := eventually_eq_of_norm_lt hδ h2 hG hG0 hGδ
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith))
    filter_upwards [h6] with s hs G' hG' hGG
    filter_upwards [hs.2 G' hG' hGG] with n h9
    rw [sign_pos hA, h9]
    simp

end Plane

end EmbeddedContact
