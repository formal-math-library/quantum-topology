import Canon.Lemmas.FloerAnalysis.LP.MorreyLimit

/-!
# Interpolation between a Sobolev norm and the mean square

Ehrling's inequality on bounded convex sets, `p` above both `2` and the dimension: the `Lᵖ` norm is
at most a small multiple of that of the differential plus a multiple of the `L²` norm.
-/

open MeasureTheory Module Set Filter
open scoped ENNReal NNReal

namespace FloerAnalysis

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ≥0∞} {R : ℝ}

/-- A bound of the supremum by `K` times the sum of the `Lᵖ` norm and of `G` improves the `Lᵖ`
norm: it is at most `ε * G` plus a multiple of the `L²` norm, the multiple depending only on `K`,
`ε` and `p`. -/
theorem exists_eLpNorm_le_of_ae_le (hp : 2 < p) (hp' : p ≠ ∞) (K : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ (ν : Measure α) (f : α → F) (G : ℝ≥0∞), eLpNorm f p ν ≠ ∞ →
      (∀ᵐ x ∂ν, ‖f x‖ₑ ≤ K * (eLpNorm f p ν + G)) →
      eLpNorm f p ν ≤ ε * G + C * eLpNorm f 2 ν := by
  set q := p.toReal with hq_def
  have hq : 2 < q := by simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  -- the small parameter, and the threshold between the two cases
  set η : ℝ≥0 := min (1 / 2) (ε / 2) / (K + 1)
  have hη : 0 < η := by positivity
  have hηK : η * K ≤ min (1 / 2) (ε / 2) := by
    calc η * K ≤ η * (K + 1) := by gcongr; exact le_self_add
      _ = _ := by simp [η]
  set δ : ℝ≥0 := η ^ (q / 2)
  have hδ : 0 < δ := NNReal.rpow_pos hη
  refine ⟨2 * (δ⁻¹) ^ ((q - 2) / q), fun ν f G hf hb => ?_⟩
  rcases eq_or_ne G ∞ with rfl | hG
  · simp [ENNReal.mul_top, hε.ne']
  set N := eLpNorm f p ν
  set L := eLpNorm f 2 ν
  set M : ℝ≥0∞ := K * (N + G)
  have hM : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hf, hG⟩)
  have hN : N ≤ M ^ ((q - 2) / q) * L ^ (2 / q) := by
    have hpow : ∀ᵐ x ∂ν, ‖f x‖ₑ ^ q ≤ M ^ (q - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
      filter_upwards [hb] with x hx
      calc ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) two_pos.le, sub_add_cancel]
        _ ≤ _ := by gcongr
    have h := lintegral_mono_ae hpow
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hM)] at h
    simp only [N, L]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_two.trans hp).ne' hp',
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top]
    refine le_of_le_of_eq (ENNReal.rpow_le_rpow h (by positivity)) ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    · congr 1; rw [← hq_def]; field_simp
    · congr 1; rw [← hq_def]; field_simp
  have key : N ≤ η * M + (δ⁻¹ : ℝ≥0) ^ ((q - 2) / q) * L := by
    have e₁ : 0 ≤ (q - 2) / q := by
      have : 0 < q := by linarith
      have : 0 ≤ q - 2 := by linarith
      positivity
    have e₂ : (0 : ℝ) ≤ 2 / q := by positivity
    have he : (q - 2) / q + 2 / q = 1 := by field_simp; ring
    rcases le_total L (δ * M) with hc | hc
    · refine le_add_right (hN.trans ?_)
      calc M ^ ((q - 2) / q) * L ^ (2 / q)
          ≤ M ^ ((q - 2) / q) * ((δ : ℝ≥0∞) * M) ^ (2 / q) := by gcongr
        _ = (δ : ℝ≥0∞) ^ (2 / q) * M ^ ((q - 2) / q + 2 / q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ e₂, ENNReal.rpow_add_of_nonneg _ _ e₁ e₂]
            ring
        _ = η * M := by
            rw [he, ENNReal.rpow_one, ← ENNReal.coe_rpow_of_nonneg _ e₂, ← NNReal.rpow_mul,
              show q / 2 * (2 / q) = (1 : ℝ) by field_simp, NNReal.rpow_one]
    · refine le_add_left (hN.trans ?_)
      have hML : M ≤ (δ⁻¹ : ℝ≥0) * L := by
        calc M = (δ⁻¹ : ℝ≥0) * ((δ : ℝ≥0∞) * M) := by
              rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hδ.ne', ENNReal.coe_one, one_mul]
          _ ≤ _ := by gcongr
      calc M ^ ((q - 2) / q) * L ^ (2 / q)
          ≤ ((δ⁻¹ : ℝ≥0) * L : ℝ≥0∞) ^ ((q - 2) / q) * L ^ (2 / q) := by gcongr
        _ = _ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ e₁, mul_assoc,
              ← ENNReal.rpow_add_of_nonneg _ _ e₁ e₂, he, ENNReal.rpow_one]
  have h1 : (η : ℝ≥0∞) * M ≤ (1 / 2 : ℝ≥0) * N + (ε / 2 : ℝ≥0) * G := by
    simp only [M]
    rw [← mul_assoc, ← ENNReal.coe_mul, mul_add]
    gcongr
    · exact hηK.trans (min_le_left _ _)
    · exact hηK.trans (min_le_right _ _)
  have h2 : N + N ≤ N + (ε * G + (2 * δ⁻¹ ^ ((q - 2) / q) : ℝ≥0) * L) := by
    calc N + N = 2 * N := (two_mul N).symm
      _ ≤ 2 * ((1 / 2 : ℝ≥0) * N + (ε / 2 : ℝ≥0) * G + (δ⁻¹ : ℝ≥0) ^ ((q - 2) / q) * L) := by
          gcongr
          exact key.trans (add_le_add h1 le_rfl)
      _ = _ := by
          rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by
            have : 0 < q := by linarith
            have : 0 ≤ q - 2 := by linarith
            positivity)]
          simp only [mul_add, ← mul_assoc, ← add_assoc]
          rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
            mul_div_cancel₀ ε two_ne_zero, mul_one_div_cancel two_ne_zero]
          simp
  exact (ENNReal.add_le_add_iff_left hf).1 h2

/-- Ehrling's inequality for `C¹` maps, uniformly over the convex sets with the same measure `m`
and the same bound `R` of the distances. -/
theorem exists_eLpNorm_le_ehrling (hp : 2 < p) (hp' : p ≠ ∞)
    (hdim : (finrank ℝ E : ℝ) < p.toReal) {m : ℝ≥0∞} (hm : m ≠ 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ D : Set E, Convex ℝ D → MeasurableSet D → (∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ R) →
      μ D = m → ∀ (u : E → V) (u' : E → E →L[ℝ] V),
      (∀ z ∈ D, HasFDerivWithinAt u (u' z) D z) → ContinuousOn u' D →
      eLpNorm u p (μ.restrict D) ≠ ∞ →
      eLpNorm u p (μ.restrict D)
        ≤ ε * eLpNorm u' p (μ.restrict D) + C * eLpNorm u 2 (μ.restrict D) := by
  set c := ENNReal.ofReal (R * (p.toReal / (p.toReal - finrank ℝ E)))
  have htop : m ^ (-(1 / p.toReal)) ≠ ∞ := by
    rcases eq_or_ne m ∞ with rfl | h
    · have : 0 < p.toReal := (Nat.cast_nonneg _).trans_lt hdim
      rw [ENNReal.top_rpow_of_neg (by simp [this])]
      exact ENNReal.zero_ne_top
    · exact ENNReal.rpow_ne_top_of_ne_zero hm h
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_ae_le (α := E) (F := V) hp hp'
    ((m ^ (-(1 / p.toReal))).toNNReal * (c.toNNReal + 1)) hε
  refine ⟨C, fun D hD hDm hR hmD u u' hu hu' hfin => hC _ u _ hfin ?_⟩
  filter_upwards [ae_restrict_mem hDm] with x hx
  refine (enorm_le_eLpNorm_morrey (μ := μ) hD hDm hR ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp) hp'
    hdim (hmD ▸ hm) hu hu' hx).trans ?_
  rw [hmD, ENNReal.coe_mul, ENNReal.coe_toNNReal htop, mul_assoc, ENNReal.coe_add,
    ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.coe_one]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left zero_le le_add_self) (mul_le_mul' le_self_add le_rfl)

end FloerAnalysis
