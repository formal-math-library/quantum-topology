import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Sesquilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The finite part of a regularised integral

The constant term of an expansion in `log δ` and `δ ^ (-2)` is unique. An example is the finite part
of the integral of the product of two inverse squares of distances.
-/

open MeasureTheory Set Real Metric Filter Topology

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

/-- An expansion that tends to zero is trivial. -/
theorem eq_zero_of_tendsto {a b c : ℂ} (h : Tendsto (fun δ : ℝ => a * ((log δ : ℝ) : ℂ) +
    b * (((δ ^ 2)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 c)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : Tendsto (fun δ : ℝ => ((δ ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (by fun_prop : Continuous fun δ : ℝ => ((δ ^ 2 : ℝ) : ℂ)).tendsto 0
  have h2 : Tendsto (fun δ : ℝ => ((log δ * δ ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero two_pos
    simp only [rpow_two] at h
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp h
  have hb : b = 0 := by
    have h3 := (h.mul h1).sub (h2.const_mul a)
    simp only [mul_zero, sub_zero] at h3
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hδ)
    push_cast
    field_simp
    ring
  subst hb
  simp only [zero_mul, add_zero] at h
  have h3 : Tendsto (fun δ : ℝ => (((log δ)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero)
  have ha : a = 0 := by
    have h4 := h.mul h3
    rw [mul_zero] at h4
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4
    filter_upwards [tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with δ hδ
    have hδ' : ((log δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne
    push_cast at hδ' ⊢
    field_simp
  subst ha
  simp only [zero_mul] at h
  exact ⟨rfl, rfl, tendsto_nhds_unique h tendsto_const_nhds⟩

/-- **The finite part is unique.** -/
theorem finitePart_unique {F : ℝ → ℂ} {a b c a' b' c' : ℂ}
    (h : Tendsto (fun δ => F δ + a * ((log δ : ℝ) : ℂ) + b * (((δ ^ 2)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 c))
    (h' : Tendsto (fun δ => F δ + a' * ((log δ : ℝ) : ℂ) + b' * (((δ ^ 2)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 c')) : a = a' ∧ b = b' ∧ c = c' := by
  have h1 := eq_zero_of_tendsto (a := a - a') (b := b - b')
    ((h.sub h').congr fun δ => by ring)
  exact ⟨sub_eq_zero.1 h1.1, sub_eq_zero.1 h1.2.1, sub_eq_zero.1 h1.2.2⟩

/-- The product of the inverse squares of the distances to two points. -/
theorem tendsto_inv_mul_inv {P : Finset ℂ} {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    Tendsto (fun δ => (∫ z in region 0 P δ, (((‖z - x‖ ^ 2 * ‖z - y‖ ^ 2)⁻¹ : ℝ) : ℂ)) +
      ((4 * π / ‖x - y‖ ^ 2 : ℝ) : ℂ) * ((log δ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((4 * π * log ‖x - y‖ / ‖x - y‖ ^ 2 : ℝ) : ℂ)) := by
  have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hs : Function.Injective ![x, y] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hsP : ∀ i, ![x, y] i ∈ P := by
    intro i
    fin_cases i <;> simpa
  have h1 := tendsto_poles_one_one ![(x - y)⁻¹, -(x - y)⁻¹] ![(x - y)⁻¹, -(x - y)⁻¹] hs hsP
  have h2 : (x - y)⁻¹ * conj (x - y)⁻¹ = ((‖x - y‖ : ℂ) ^ 2)⁻¹ := by
    rw [map_inv₀, ← mul_inv, Complex.mul_conj']
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_neg_cancel, zero_mul,
    map_neg, neg_mul, mul_neg, h2, sub_self, norm_zero, log_zero, Complex.ofReal_zero,
    mul_zero, zero_add, norm_sub_rev y x] at h1
  convert h1.congr' ?_ using 2
  · push_cast
    ring
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h3 : ∫ z in region 0 P δ, (((‖z - x‖ ^ 2 * ‖z - y‖ ^ 2)⁻¹ : ℝ) : ℂ) =
        ∫ z in region 0 P δ, poles 1 ![(x - y)⁻¹, -(x - y)⁻¹] ![x, y] z *
          conj (poles 1 ![(x - y)⁻¹, -(x - y)⁻¹] ![x, y] z) := by
      refine setIntegral_congr_fun (isOpen_region _ _ _).measurableSet fun z hz => ?_
      have hzx : z - x ≠ 0 := norm_pos_iff.1 (lt_trans hδ (hz.2 x hx))
      have hzy : z - y ≠ 0 := norm_pos_iff.1 (lt_trans hδ (hz.2 y hy))
      have h4 : poles 1 ![(x - y)⁻¹, -(x - y)⁻¹] ![x, y] z = ((z - x) * (z - y))⁻¹ := by
        simp only [poles, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
        field_simp
        ring
      rw [h4, map_inv₀, ← mul_inv, Complex.mul_conj', norm_mul]
      push_cast
      rw [mul_pow]
    rw [h3]
    push_cast
    ring

end ComplementaryLemmas.PlaneIntegral
