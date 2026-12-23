/-
The energy of the distances between the values of a function with several values.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Sums
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The energy of the distances

The energy of the logarithms of the distances between the values of a holomorphic curve near a
closed orbit, cut off where the distances are very small, is continuous off the singular points and
integrable.

## Main results

* `EmbeddedContact.Ends.IsSheeted.continuousAt_separationEnergy`: continuity.
* `EmbeddedContact.Ends.IsSheeted.integrableOn_separationEnergy`: integrability.
-/

open Complex Filter Topology Function Set MeasureTheory Metric
open scoped ContDiff

namespace EmbeddedContact.Ends

theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothTransition_of_nonpos {t : ℝ} (ht : t ≤ 0) : deriv Real.smoothTransition t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [Real.smoothTransition.zero_of_nonpos ht]
    exact Real.smoothTransition.nonneg s)

theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl

theorem exists_deriv_smoothTransition_le : ∃ B > 0, ∀ t, deriv Real.smoothTransition t ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_smoothTransition.continuousOn
  refine ⟨max B 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc 0 1
  · exact (le_abs_self _).trans ((hB t ht).trans (le_max_left _ _))
  · have : deriv Real.smoothTransition t = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      obtain ht | ht := ht
      · exact deriv_smoothTransition_of_nonpos ht.le
      · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
          rw [Real.smoothTransition.one_of_one_le ht.le]
          exact Real.smoothTransition.le_one s)
    rw [this]
    positivity

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ} {R T : ℝ}

theorem separationEnergy_nonneg (hT : 0 ≤ T) (x : ℝ × ℝ) : 0 ≤ separationEnergy R T y y' x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.2 hT)
    (deriv_smoothTransition_nonneg _)) (sq_nonneg _)

/-- The energy is continuous off the singular points. -/
theorem IsSheeted.continuousAt_separationEnergy (h : IsSheeted K s₀ y y') {x : ℝ × ℝ}
    (hx : s₀ < x.1) (hi : Injective (y x)) : ContinuousAt (separationEnergy R T y y') x := by
  obtain ⟨f, hf, hfi, -, hΦ⟩ := h.exists_localSheets hx hi
  refine ContinuousAt.congr ?_ (hΦ (fun v w _ => ∑ i, ∑ j, T⁻¹ *
    deriv Real.smoothTransition (1 + (Real.log ‖v i - v j‖ + R) / T) *
      (‖w i - w j‖ / ‖v i - v j‖) ^ 2) fun σ v w => funext fun _ => ?_).symm
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    obtain rfl | hij := eq_or_ne i j
    · simp
    · have h1 (i) : ContinuousAt (f i) x := (hf i).continuousAt
      have h2 (i) : ContinuousAt (fderiv ℝ (f i)) x :=
        ((hf i).fderiv_right (m := 0) (by simp)).continuousAt
      have h3 : ‖f i x - f j x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hfi.ne hij))
      exact (((continuous_deriv_smoothTransition.continuousAt.comp (continuousAt_const.add
        (((((h1 i).sub (h1 j)).norm.log h3).add continuousAt_const).div_const T))).const_mul _).mul
          ((((h2 i).sub (h2 j)).norm.div ((h1 i).sub (h1 j)).norm h3).pow 2))
  · let F (i j) := T⁻¹ * deriv Real.smoothTransition (1 + (Real.log ‖v i - v j‖ + R) / T) *
      (‖w i - w j‖ / ‖v i - v j‖) ^ 2
    exact (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (F (σ i))).trans
      (Equiv.sum_comp σ fun i => ∑ j, F i j)

/-- The energy is bounded by the squares of the derivatives. -/
theorem exists_separationEnergy_le (n : ℕ) (R : ℝ) (hT : 0 < T) : ∃ C, ∀ (y : ℝ × ℝ → Fin n → ℂ)
    (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ) (x : ℝ × ℝ),
      separationEnergy R T y y' x ≤ C * ∑ i, ‖y' x i‖ ^ 2 := by
  obtain ⟨B, hB, h⟩ := exists_deriv_smoothTransition_le
  refine ⟨4 * n * (T⁻¹ * B * Real.exp (R + T) ^ 2), fun y y' x => ?_⟩
  have h1 (i j : Fin n) : T⁻¹ *
      deriv Real.smoothTransition (1 + (Real.log ‖y x i - y x j‖ + R) / T) *
        (‖y' x i - y' x j‖ / ‖y x i - y x j‖) ^ 2 ≤
      T⁻¹ * B * Real.exp (R + T) ^ 2 * (2 * ‖y' x i‖ ^ 2 + 2 * ‖y' x j‖ ^ 2) := by
    obtain h2 | h2 := eq_or_ne ‖y x i - y x j‖ 0
    · rw [h2]
      simp
      positivity
    obtain h3 | h3 := le_or_gt (1 + (Real.log ‖y x i - y x j‖ + R) / T) 0
    · rw [deriv_smoothTransition_of_nonpos h3]
      simp
      positivity
    · have h4 : 0 < ‖y x i - y x j‖ := (norm_nonneg _).lt_of_ne' h2
      have h5 : ‖y x i - y x j‖⁻¹ ≤ Real.exp (R + T) := by
        rw [inv_le_comm₀ h4 (Real.exp_pos _), ← Real.exp_neg, ← Real.le_log_iff_exp_le h4]
        have := (neg_lt_iff_pos_add'.2 h3).le
        rw [le_div_iff₀ hT] at this
        linarith
      have h6 : ‖y' x i - y' x j‖ ^ 2 ≤ 2 * ‖y' x i‖ ^ 2 + 2 * ‖y' x j‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
        linarith [add_sq_le (a := ‖y' x i‖) (b := ‖y' x j‖)]
      rw [mul_assoc (T⁻¹ * B)]
      gcongr
      · exact h _
      · rw [div_eq_inv_mul, mul_pow]
        gcongr
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The energy is integrable on compact sets. -/
theorem IsSheeted.integrableOn_separationEnergy (h : IsSheeted K s₀ y y') {Q : Set (ℝ × ℝ)}
    (hQ : IsCompact Q) (hs : ∀ x ∈ Q, s₀ < x.1) (hT : 0 < T) :
    IntegrableOn (separationEnergy R T y y') Q := by
  obtain ⟨C, hC⟩ := exists_separationEnergy_le n R hT
  refine h.integrableOn hQ hs (fun x hx hi => h.continuousAt_separationEnergy hx hi) fun x _ =>
    ⟨|C|, Eventually.of_forall fun x' => ?_⟩
  rw [Real.norm_of_nonneg (separationEnergy_nonneg hT.le x')]
  refine (hC y y' x').trans ?_
  gcongr
  · exact le_abs_self C
  · exact le_add_of_nonneg_left zero_le_one

end EmbeddedContact.Ends
