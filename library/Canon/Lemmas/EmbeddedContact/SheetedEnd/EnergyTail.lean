/-
The energy of a holomorphic curve near a closed orbit tends to zero.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ActionForm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SlopeBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The energy far out

The values of a holomorphic curve that tends to a closed orbit are small far out. By Stokes' theorem
for the action, with a cut-off function, so is the energy of a part of length one.

## Main results

* `EmbeddedContact.Ends.IsSheeted.eventually_integral_le`: the energy tends to zero.
-/

open Complex Filter Topology Function Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace EmbeddedContact.Ends

theorem volume_real_strip {a b : ℝ} (hab : a ≤ b) :
    volume.real (Icc a b ×ˢ Icc (0 : ℝ) 1) = b - a := by
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le zero_le_one,
    Real.volume_real_Icc_of_le hab, sub_zero, mul_one]

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- Between two heights there is a slice without singular points. -/
theorem IsSheeted.exists_slice (h : IsSheeted K s₀ y y') {a b : ℝ} (ha : s₀ ≤ a) (hab : a < b) :
    ∃ s ∈ Ioo a b, ∀ t, Injective (y (s, t)) := by
  obtain ⟨s, hs, h1⟩ := ((h.countable_singular.image Prod.fst).dense_compl ℝ).exists_between hab
  exact ⟨s, h1, fun t => by_contra fun ht => hs ⟨(s, t), ⟨ha.trans_lt h1.1, ht⟩, rfl⟩⟩

/-- The values are small far out. -/
theorem IsSheeted.exists_forall_norm_le (h : IsSheeted K s₀ y y') {ε : ℝ} (hε : 0 < ε) :
    ∃ a > s₀, ∀ x : ℝ × ℝ, a ≤ x.1 → ∀ i, ‖y x i‖ ≤ ε := by
  have h1 := eventually_comap.1 (Metric.tendsto_nhds.1 h.tendsto_zero ε hε)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h1.and (eventually_gt_atTop s₀))
  refine ⟨a, (ha a le_rfl).2, fun x hx i => (norm_le_pi_norm (y x) i).trans ?_⟩
  simpa using ((ha x.1 hx).1 x rfl).le

theorem IsSheeted.integrableOn_energy (h : IsSheeted K s₀ y y') {a b : ℝ} (ha : s₀ < a) :
    IntegrableOn (fun x => ∑ i, (‖y x i‖ ^ 2 + ‖y' x i (0, 1)‖ ^ 2)) (Icc a b ×ˢ Icc 0 1) :=
  h.integrableOn_sum (F := fun _ z L => ‖z‖ ^ 2 + ‖L (0, 1)‖ ^ 2) (by fun_prop) (C := 1)
    (fun _ z L => by
      have h1 : ‖L (0, 1)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (0, 1)
      rw [abs_of_nonneg (by positivity), one_mul]
      gcongr)
    (isCompact_Icc.prod isCompact_Icc) fun x hx => ha.trans_le hx.1.1

/-- **The energy tends to zero.** -/
theorem IsSheeted.eventually_integral_le (hK : IsFibredTube K) (h : IsSheeted K s₀ y y') {η : ℝ}
    (hη : 0 < η) : ∀ᶠ s in atTop, ∫ x in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1,
      ∑ i, (‖y x i‖ ^ 2 + ‖y' x i (0, 1)‖ ^ 2) ≤ η := by
  obtain ⟨C, hC0, hC⟩ := hK.exists_slope_bounds
  obtain ⟨ε, hε, hC⟩ := hC 1 one_pos
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := (f.contDiff (n := 1).continuous_deriv le_rfl).bounded_above_of_compact_support
    f.hasCompactSupport.deriv
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set D := 2 * C + 2 * B ^ 2 with hD
  obtain ⟨ρ, hρ0, hρε, hρ⟩ : ∃ ρ > 0, ρ ≤ ε ∧ n * (1 + 10 * D) * ρ ^ 2 ≤ η := by
    set A := n * (1 + 10 * D) with hA
    have hA0 : 0 ≤ A := by positivity
    refine ⟨min ε (min 1 (η / (A + 1))), by positivity, min_le_left _ _, ?_⟩
    set ρ := min ε (min 1 (η / (A + 1)))
    have h1 : 0 ≤ ρ := by positivity
    have h2 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : (A + 1) * ρ ≤ η := by
      rw [← le_div_iff₀' (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hA0 h1)]
  obtain ⟨a, ha, hy⟩ := h.exists_forall_norm_le hρ0
  filter_upwards [eventually_ge_atTop (a + 2)] with s hs
  obtain ⟨s₁, h1⟩ := exists_between (show s - 2 < s - 1 by linarith)
  obtain ⟨s₂, h2⟩ := exists_between (show s + 2 < s + 3 by linarith)
  let φ (σ : ℝ) : ℝ := f (σ - s) ^ 2
  have hφ : ContDiff ℝ ∞ φ := (f.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2
  have hφ' (σ : ℝ) : deriv φ σ = 2 * f (σ - s) * deriv f (σ - s) := by
    have h3 : HasDerivAt (fun σ => f (σ - s)) (deriv f (σ - s)) σ :=
      HasDerivAt.comp_sub_const σ s (f.contDiff.differentiable one_ne_zero _).hasDerivAt
    simpa using (h3.fun_pow 2).deriv
  have hE {a b : ℝ} (ha : s₀ < a) :
      IntegrableOn (fun x => ∑ i, ‖y' x i (0, 1)‖ ^ 2 / 2) (Icc a b ×ˢ Icc 0 1) :=
    h.integrableOn_sum (F := fun _ _ L => ‖L (0, 1)‖ ^ 2 / 2) (by fun_prop) (C := 1)
      (fun _ z L => by
        have h3 : ‖L (0, 1)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (0, 1)
        rw [abs_of_nonneg (by positivity)]
        linarith [pow_le_pow_left₀ (norm_nonneg _) h3 2, sq_nonneg ‖z‖, sq_nonneg ‖L‖])
      (isCompact_Icc.prod isCompact_Icc) fun x hx => ha.trans_le hx.1.1
  have hI : IntegrableOn ((Icc s (s + 1) ×ˢ univ).indicator fun x => ∑ i, ‖y' x i (0, 1)‖ ^ 2 / 2)
      (Icc s₁ s₂ ×ˢ Icc 0 1) :=
    (hE (by linarith [h1.1])).indicator (measurableSet_Icc.prod MeasurableSet.univ)
  have hc : IntegrableOn (fun _ : ℝ × ℝ => n * (D * ρ ^ 2)) (Icc s₁ s₂ ×ˢ Icc 0 1) :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hφ0 (σ : ℝ) (hσ : σ ≤ s - 1 ∨ s + 2 ≤ σ) : φ σ = 0 := by
    have : f (σ - s) = 0 := f.zero_of_le_dist <| by
      change 3 / 2 ≤ |σ - s - 1 / 2|
      rw [le_abs]
      obtain hσ | hσ := hσ
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
    rw [show φ σ = f (σ - s) ^ 2 from rfl, this, zero_pow two_ne_zero]
  have h3 := h.integral_le_action (c := 0) hK.isSymmetricLoop hφ (s₁ := s₁) (s₂ := s₂)
    (by linarith [h1.1]) (by linarith [h1.2, h2.1])
    (g := fun x => (Icc s (s + 1) ×ˢ univ).indicator (fun x => ∑ i, ‖y' x i (0, 1)‖ ^ 2 / 2) x -
      n * (D * ρ ^ 2)) (fun σ t => ?_) ?_ fun x hx hi => ?_
  · simp only [hφ0 _ (Or.inl h1.2.le), hφ0 _ (Or.inr h2.1.le), zero_mul, sub_zero,
      Finset.sum_const_zero, intervalIntegral.integral_zero] at h3
    rw [integral_sub hI hc, setIntegral_indicator (measurableSet_Icc.prod
      MeasurableSet.univ), prod_inter_prod, inter_univ, inter_eq_right.2 (Icc_subset_Icc
        (by linarith [h1.2]) (by linarith [h2.1])), setIntegral_const] at h3
    rw [volume_real_strip (by linarith [h1.2, h2.1]), smul_eq_mul] at h3
    have hc' : IntegrableOn (fun _ : ℝ × ℝ => n * ρ ^ 2) (Icc s (s + 1) ×ˢ Icc 0 1) :=
      continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    calc _ ≤ ∫ x in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1,
          (n * ρ ^ 2 + 2 * ∑ i, ‖y' x i (0, 1)‖ ^ 2 / 2) := by
          refine setIntegral_mono_on (h.integrableOn_energy (by linarith))
            (hc'.add ((hE (by linarith)).const_mul 2)) (measurableSet_Icc.prod measurableSet_Icc)
              fun x hx => ?_
          have h5 (i : Fin n) : ‖y x i‖ ^ 2 ≤ ρ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hy x (by linarith [hx.1.1]) i) 2
          have h6 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h5 i
          rw [Finset.sum_add_distrib, ← Finset.sum_div, mul_div_cancel₀ _ two_ne_zero]
          simpa using h6
      _ = n * ρ ^ 2 + 2 * ∫ x in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, ∑ i, ‖y' x i (0, 1)‖ ^ 2 / 2 := by
          rw [integral_add hc' ((hE (by linarith)).const_mul 2), setIntegral_const,
            integral_const_mul, volume_real_strip (by linarith), add_sub_cancel_left, one_smul]
      _ ≤ n * ρ ^ 2 + 2 * (5 * (n * (D * ρ ^ 2))) := by
          have h4 : (s₂ - s₁) * (n * (D * ρ ^ 2)) ≤ 5 * (n * (D * ρ ^ 2)) := by
            gcongr
            linarith [h1.1, h2.2]
          linarith
      _ ≤ η := by linarith
  · simp only [indicator, mem_prod, mem_univ, (h.map_add_one σ t).2]
  · exact hI.sub hc
  · have hx' := hy x (by linarith [h1.1, hx.1])
    have hF0 := f.nonneg (x := x.1 - s)
    have hF1 := f.le_one (x := x.1 - s)
    calc _ ≤ ∑ i, (f (x.1 - s) ^ 2 * ‖y' x i (0, 1)‖ ^ 2 / 2 - D * ρ ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          refine sub_le_sub_right (indicator_apply_le' (fun h' => ?_) fun _ => by positivity) _
          have : f (x.1 - s) = 1 := f.one_of_mem_closedBall <| by
            change |x.1 - s - 1 / 2| ≤ 1 / 2
            exact abs_le.2 ⟨by linarith [h'.1.1], by linarith [h'.1.2]⟩
          simp only [this, one_pow, one_mul, le_refl]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have h3 := (hC x.2 (y x i) (y' x i) ((hx' i).trans hρε)
            (h.isComplexSlope x i (ha.trans_le (by linarith [h1.1, hx.1])) hi)).2.1
          have h4 : |f (x.1 - s) * deriv f (x.1 - s) * ⟪I * y x i, y' x i (0, 1)⟫| ≤
              f (x.1 - s) * B * (‖y x i‖ * ‖y' x i (0, 1)‖) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hF0]
            gcongr
            · exact hB _
            · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_mul, norm_I, one_mul])
          rw [hφ', show φ x.1 = f (x.1 - s) ^ 2 from rfl]
          set F := f (x.1 - s)
          set Z := ‖y x i‖
          set Q := ‖y' x i (0, 1)‖
          have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg F)
          have h6 : Z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx' i) 2
          have h7 : F ^ 2 * (C * Z ^ 2) ≤ 1 * (C * ρ ^ 2) := by
            gcongr
            exact pow_le_one₀ hF0 hF1
          have h8 : B ^ 2 * Z ^ 2 ≤ B ^ 2 * ρ ^ 2 := by gcongr
          linarith [(abs_le.1 h4).1, sq_nonneg (F * Q - 2 * B * Z)]

end EmbeddedContact.Ends
