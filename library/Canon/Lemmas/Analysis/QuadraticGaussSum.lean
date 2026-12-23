import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The value of the quadratic Gauss sum

For `m = 2a` the value of Jacobi's theta function at `1/m + it` is computed twice as `t` falls to
`0`.  Split by residues modulo `m` it is a combination of even Hurwitz kernels, each asymptotic to
`1/(m√t)`, with the terms of the Gauss sum as coefficients; moved by the modular group it is a
square root times a value near `i∞`, which tends to `1`.

## Main results

* `Complex.sum_range_exp_pi_I_sq_div`: `∑ k < 2a, exp (πik²/2a) = √(2a) exp (πi/4)`.
-/

noncomputable section

open Filter Topology Finset Asymptotics HurwitzZeta
open scoped Real UpperHalfPlane

namespace Complex

/-- The functional equation of Jacobi's theta function, for a point of the upper half plane. -/
private theorem jacobiTheta_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (-τ)⁻¹ = (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ := by
  have h := jacobiTheta_S_smul ⟨τ, hτ⟩
  rw [UpperHalfPlane.modular_S_smul] at h
  exact h

/-- The theta function has period `2a` for every natural number `a`. -/
private theorem jacobiTheta_sub_two_mul (τ : ℂ) : ∀ a : ℕ,
    jacobiTheta (τ - 2 * a) = jacobiTheta τ
  | 0 => by simp
  | a + 1 => by
    rw [← jacobiTheta_sub_two_mul τ a, ← jacobiTheta_two_add (τ - 2 * (a + 1 : ℕ))]
    congr 1
    push_cast
    ring

variable {a : ℕ} {t : ℝ}

/-- The theta function at `1/2a + it` is a combination of even Hurwitz kernels. -/
private theorem jacobiTheta_eq_sum_evenKernel (ha : 0 < a) (ht : 0 < t) :
    jacobiTheta (1 / (2 * a : ℕ) + I * t) =
      ∑ c ∈ range (2 * a), cexp (π * I * (c : ℂ) ^ 2 / (2 * a : ℕ)) *
        evenKernel (((c : ℝ) / (2 * a : ℕ) : ℝ) : UnitAddCircle) (((2 * a : ℕ) : ℝ) ^ 2 * t) := by
  set m := 2 * a with hm
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  set τ : ℂ := 1 / m + I * t with hτ
  have him : 0 < τ.im := by
    simpa [hτ, div_natCast_im] using ht
  let f : ℤ → ℂ := fun n => cexp (π * I * (n : ℂ) ^ 2 * τ)
  have hf : HasSum f (jacobiTheta τ) := by
    have h := hasSum_jacobiTheta₂_term 0 him
    rw [← jacobiTheta_eq_jacobiTheta₂] at h
    exact h.congr_fun fun n => by simp [f, jacobiTheta₂_term]
  have hclass : ∀ c : Fin m, HasSum (fun k : ℤ => f (k * m + (c : ℕ)))
      (cexp (π * I * ((c : ℕ) : ℂ) ^ 2 / m) *
        evenKernel (((c : ℕ) / m : ℝ) : UnitAddCircle) ((m : ℝ) ^ 2 * t)) := fun c => by
    have h := (hasSum_ofReal.2 (hasSum_int_evenKernel ((c : ℕ) / m : ℝ)
      (t := (m : ℝ) ^ 2 * t) (by positivity))).mul_left (cexp (π * I * ((c : ℕ) : ℂ) ^ 2 / m))
    refine h.congr_fun fun k => ?_
    rw [ofReal_exp, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨(a : ℤ) * k ^ 2 + k * (c : ℕ), ?_⟩
    have hma : (m : ℂ) = 2 * a := by simp [hm]
    simp only [hτ]
    push_cast
    field_simp
    rw [hma]
    ring_nf
    simp only [I_sq]
    ring
  have h : HasSum (fun p : Fin m × ℤ => f (p.2 * m + (p.1 : ℕ))) (jacobiTheta τ) := by
    have h1 := (Int.divModEquiv m).symm.hasSum_iff.2 hf
    exact ((Equiv.prodComm (Fin m) ℤ).hasSum_iff.2 h1).congr_fun fun p => by
      simp [Int.divModEquiv, f]
  rw [← (hasSum_fintype _).unique (h.prod_fiberwise hclass), Finset.sum_range]

/-- Scaled by `√t`, the theta function at `1/2a + it` tends to the Gauss sum over `2a`. -/
private theorem tendsto_sqrt_mul_jacobiTheta (ha : 0 < a) :
    Tendsto (fun t : ℝ => (√t : ℂ) * jacobiTheta (1 / (2 * a : ℕ) + I * t)) (𝓝[>] 0)
      (𝓝 ((∑ c ∈ range (2 * a), cexp (π * I * (c : ℂ) ^ 2 / (2 * a : ℕ))) / (2 * a : ℕ))) := by
  have hmR : (0 : ℝ) < (2 * a : ℕ) := Nat.cast_pos.2 (by omega)
  have hker : ∀ b : UnitAddCircle, Tendsto
      (fun t : ℝ => √t * evenKernel b (((2 * a : ℕ) : ℝ) ^ 2 * t)) (𝓝[>] 0)
      (𝓝 (1 / (2 * a : ℕ))) := fun b => by
    obtain ⟨p, hp, hO⟩ := isBigO_atTop_cosKernel_sub b
    have hcos : Tendsto (cosKernel b) atTop (𝓝 1) := by
      refine tendsto_sub_nhds_zero_iff.1 (hO.trans_tendsto ?_)
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hinv : Tendsto (fun t : ℝ => 1 / (((2 * a : ℕ) : ℝ) ^ 2 * t)) (𝓝[>] 0) atTop := by
      simp only [one_div, mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 (pow_pos hmR 2))
    have h := (hcos.comp hinv).const_mul (1 / ((2 * a : ℕ) : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Function.comp_apply, evenKernel_functional_equation, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmR.le]
    have := Real.sqrt_ne_zero'.2 ht
    field_simp
  rw [sum_div]
  refine (tendsto_finsetSum (range (2 * a)) fun c _ =>
    ((hker (((c : ℝ) / (2 * a : ℕ) : ℝ) : UnitAddCircle)).ofReal).const_mul
      (cexp (π * I * (c : ℂ) ^ 2 / (2 * a : ℕ)))).congr' ?_ |>.trans ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [jacobiTheta_eq_sum_evenKernel ha ht, mul_sum]
    exact sum_congr rfl fun c _ => by push_cast; ring
  · simp [div_eq_mul_inv]

/-- The classical value of the quadratic Gauss sum: `∑ exp (πik²/2a)` over `k` modulo `2a` is
`√(2a) exp (πi/4)`. -/
theorem sum_range_exp_pi_I_sq_div (a : ℕ) (ha : 0 < a) :
    ∑ k ∈ range (2 * a), cexp (π * I * (k : ℂ) ^ 2 / (2 * a : ℕ)) =
      (√(2 * a) : ℂ) * cexp (π * I / 4) := by
  set m := 2 * a with hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the image `-1/m + i/(m²t)` of `1/m + it`
  let w : ℝ → ℂ := fun t => -1 / m + I / ((m : ℂ) ^ 2 * t)
  have hwimeq : ∀ t : ℝ, (w t).im = ((m : ℝ) ^ 2)⁻¹ * t⁻¹ := fun t => by
    rw [show w t = ((-1 / m : ℝ) : ℂ) + ((((m : ℝ) ^ 2)⁻¹ * t⁻¹ : ℝ) : ℂ) * I by
      simp only [w]; push_cast; ring]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
      zero_add]
  have him : Tendsto (fun t => (w t).im) (𝓝[>] 0) atTop := by
    have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 (pow_pos hmR 2))
    exact h.congr fun t => (hwimeq t).symm
  have hone : Tendsto (fun t => jacobiTheta (w t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun τ => jacobiTheta τ) (comap im atTop) (𝓝 1) := by
      refine tendsto_sub_nhds_zero_iff.1
        (isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto ?_)
      exact (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))).comp tendsto_comap
    exact h.comp (tendsto_comap_iff.2 him)
  have key : ∀ t : ℝ, 0 < t → (√t : ℂ) * jacobiTheta (1 / m + I * t) *
      (-I * (1 / m + I * t)) ^ (1 / 2 : ℂ) =
      (1 / (m : ℂ) ^ 2 + I * t / m) ^ (1 / 2 : ℂ) * jacobiTheta (w t) := fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hτ : 0 < (1 / (m : ℂ) + I * t).im := by simpa [div_natCast_im] using ht
    have hwim : 0 < (w t).im := by
      rw [hwimeq]
      exact mul_pos (inv_pos.2 (pow_pos hmR 2)) (inv_pos.2 ht)
    have hw0 : w t ≠ 0 := fun h => by simp [h] at hwim
    have hτ0 : 1 / (m : ℂ) + I * t ≠ 0 := fun h => hτ.ne' (by rw [h, zero_im])
    have h1 := jacobiTheta_neg_inv hτ
    have h2 := jacobiTheta_neg_inv hwim
    have hrel : (-(1 / (m : ℂ) + I * t))⁻¹ = (-(w t))⁻¹ - 2 * a := by
      have hma : (m : ℂ) = 2 * a := by simp [hm]
      have hmul : (1 / (m : ℂ) + I * t) * ((m : ℂ) * w t + 1) - w t = 0 := by
        simp only [w]
        field_simp
        ring_nf
        simp [I_sq]
      rw [← hma]
      field_simp
      have hn : 1 + (m : ℂ) * I * t ≠ 0 := fun h => hτ0 (by field_simp; linear_combination h)
      field_simp
      linear_combination (norm := (field_simp; ring)) (m : ℂ) * hmul
    rw [hrel, jacobiTheta_sub_two_mul, h2] at h1
    rw [mul_assoc, mul_comm (jacobiTheta _), ← h1, ← mul_assoc]
    congr 1
    have hz : -I * w t ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0
    rw [show 1 / (m : ℂ) ^ 2 + I * t / m = (t : ℂ) * (-I * w t) by
        simp only [w]; field_simp; ring_nf; simp [I_sq]; ring,
      cpow_def_of_ne_zero (mul_ne_zero ht0 hz), log_ofReal_mul ht hz, add_mul, exp_add,
      ← cpow_def_of_ne_zero hz, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ofReal_exp]
    push_cast
    ring_nf
  have hcont : ∀ u : ℝ → ℂ, Continuous u → u 0 ∈ slitPlane →
      Tendsto (fun t => u t ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (u 0 ^ (1 / 2 : ℂ))) := fun u hu h0 =>
    ((continuousAt_cpow_const h0).tendsto.comp (hu.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hl := (tendsto_sqrt_mul_jacobiTheta ha).mul
    (hcont (fun t => -I * (1 / m + I * t)) (by fun_prop) (by simp [mem_slitPlane_iff]; omega))
  have hr := (hcont (fun t => 1 / (m : ℂ) ^ 2 + I * t / m) (by fun_prop)
    (by simp [mem_slitPlane_iff, ← ofReal_natCast, ← ofReal_pow, hmR])).mul hone
  have h := tendsto_nhds_unique (hl.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht using key t ht)) hr
  have hsq : (1 / (m : ℂ) ^ 2) ^ (1 / 2 : ℂ) = 1 / m := by
    rw [show (1 / (m : ℂ) ^ 2) = (((1 / m : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (sq_nonneg _),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  have hroot : (-I / m : ℂ) ^ (1 / 2 : ℂ) = (√m : ℂ)⁻¹ * cexp (-(π * I / 4)) := by
    rw [show -I / (m : ℂ) = ((m⁻¹ : ℝ) : ℂ) * -I by push_cast; ring,
      cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (inv_ne_zero hmR.ne'))
        (neg_ne_zero.2 I_ne_zero)), log_ofReal_mul (inv_pos.2 hmR) (neg_ne_zero.2 I_ne_zero),
      log_neg_I, Real.log_inv, add_mul, exp_add, ← ofReal_inv, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hmR, ← Real.exp_neg, ofReal_exp]
    push_cast
    ring_nf
  simp only [ofReal_zero, mul_zero, add_zero, zero_div, mul_one, hsq] at h
  rw [show -I * (1 / (m : ℂ)) = -I / m by ring, hroot] at h
  have hs : (√m : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hmR).ne'
  have he : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [show (2 * (a : ℝ)) = ((m : ℕ) : ℝ) by simp [hm]]
  simp only [← hm] at h
  field_simp at h
  refine mul_right_cancel₀ (exp_ne_zero (-(π * I / 4))) ?_
  linear_combination h - (√m : ℂ) * he

end Complex

end
