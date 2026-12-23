/-
The theta functions of a given level on an elliptic curve form a space of that dimension.
-/
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Theta functions of level `k` in genus one

Let `τ` be a point of the upper half-plane. A theta function of level `k` is an entire function `θ`
with `θ (z + 1) = θ z` and `θ (z + τ) = exp (-π i k (τ + 2 z)) θ z`. Its Fourier coefficients
satisfy a recursion of step `k`, so `k` of them in a row determine it, and the functions made from
Jacobi's theta function show that these `k` coefficients may be chosen freely.

## Main results

* `ComplementaryLemmas.thetaFunctions`: the space of theta functions of level `k`.
* `ComplementaryLemmas.finrank_thetaFunctions`: its dimension is `k`.
-/

noncomputable section

open Complex Set
open scoped Real

namespace ComplementaryLemmas

/-- The theta functions of level `k` for the point `τ` of the upper half-plane. -/
def thetaFunctions (k : ℕ) (τ : ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {θ | Differentiable ℂ θ ∧ (∀ z, θ (z + 1) = θ z) ∧
    ∀ z, θ (z + τ) = exp (-(π * I * k * (τ + 2 * z))) * θ z}
  add_mem' ha hb := ⟨ha.1.add hb.1, fun z => by simp only [Pi.add_apply, ha.2.1, hb.2.1],
    fun z => by simp only [Pi.add_apply, ha.2.2, hb.2.2, mul_add]⟩
  zero_mem' := ⟨differentiable_const 0, fun _ => rfl, fun _ => by simp⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun z => by simp only [Pi.smul_apply, h.2.1],
    fun z => by simp only [Pi.smul_apply, h.2.2, smul_eq_mul, mul_left_comm]⟩

/-- The mean of an entire function of period `1` over a period is the same on all horizontal
lines and from all starting points. -/
theorem integral_add_of_periodic {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h1 : ∀ z, g (z + 1) = g z)
    (w : ℂ) : ∫ x in (0 : ℝ)..1, g (x + w) = ∫ x in (0 : ℝ)..1, g x := by
  obtain ⟨G, hG⟩ := hg.isExactOn_univ
  have hG' : ∀ z, HasDerivAt G (g z) z := fun z => hG z (mem_univ z)
  have h2 : ∀ w : ℂ, ∫ x in (0 : ℝ)..1, g (x + w) = G (w + 1) - G w := by
    intro w
    have h3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G (x + w)) (g (x + w)) x := fun x =>
      ((hG' _).comp_add_const (x : ℂ) w).comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h3 x)
      (Continuous.intervalIntegrable (hg.continuous.comp (by fun_prop)) _ _)]
    simp [add_comm]
  have h3 : ∀ w, HasDerivAt (fun w => G (w + 1) - G w) 0 w := fun w => by
    have := ((hG' (w + 1)).comp_add_const w 1).sub (hG' w)
    rwa [h1, sub_self] at this
  have h4 := is_const_of_deriv_eq_zero (fun w => (h3 w).differentiableAt)
    (fun w => (h3 w).deriv) w 0
  have h5 := h2 0
  simp only [add_zero] at h5
  rw [h2 w, h4, h5]

/-- The Fourier coefficients of a function along the unit interval. -/
def coefficient (θ : ℂ → ℂ) (n : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, exp (-(2 * π * I * n * x)) * θ x

variable {k : ℕ} {τ : ℂ} {θ : ℂ → ℂ}

/-- The Fourier coefficients of a theta function of level `k` satisfy a recursion of step `k`. -/
theorem coefficient_eq (hθ : θ ∈ thetaFunctions k τ) (n : ℤ) :
    coefficient θ n = exp (-(π * I * (k + 2 * n) * τ)) * coefficient θ (n + k) := by
  obtain ⟨hd, h1, h2⟩ := hθ
  have h3 : Differentiable ℂ fun z => exp (-(2 * π * I * n * z)) * θ z :=
    (Differentiable.cexp (by fun_prop)).mul hd
  have h4 := integral_add_of_periodic h3 (fun z => by
    rw [h1, exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩]
    push_cast
    ring) τ
  rw [coefficient, ← h4, coefficient, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  show exp (-(2 * π * I * n * (x + τ))) * θ (x + τ) = _
  rw [h2, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  push_cast
  ring

/-- Whether a Fourier coefficient of a theta function of level `k` vanishes depends on its index
modulo `k`. -/
theorem periodic_coefficient (hθ : θ ∈ thetaFunctions k τ) :
    Function.Periodic (fun n => coefficient θ n = 0) (k : ℤ) := fun n => by
  simp [coefficient_eq hθ n, exp_ne_zero]

/-- A continuous function of period `1` whose Fourier coefficients all vanish is zero. -/
theorem eq_zero_of_integral_eq_zero {f : ℝ → ℂ} (hf : Continuous f) (h1 : Function.Periodic f 1)
    (h0 : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, exp (-(2 * π * I * n * x)) * f x = 0) (x : ℝ) : f x = 0 := by
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨h1.lift, continuous_coinduced_dom.2 hf⟩
  have hF : ∀ n, fourierCoeff F n = 0 := fun n => by
    have h2 : ∫ y in (0 : ℝ)..1, fourier (-n) (y : AddCircle (1 : ℝ)) • F y = 0 := by
      refine Eq.trans (intervalIntegral.integral_congr fun y _ => ?_) (h0 n)
      show fourier (-n) (y : AddCircle (1 : ℝ)) • f y = _
      simp only [fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
    have h3 := fourierCoeff_eq_intervalIntegral F n 0
    rw [zero_add, h2, smul_zero] at h3
    exact h3
  have hs : Summable (fourierCoeff F) := by
    rw [funext hF]
    exact summable_zero
  have h2 := has_pointwise_sum_fourier_series_of_summable hs x
  simp only [hF, zero_smul] at h2
  exact h2.unique hasSum_zero

/-- **A theta function of level `k` is determined by `k` of its Fourier coefficients.** -/
theorem eq_zero_of_coefficient (hk : k ≠ 0) (hθ : θ ∈ thetaFunctions k τ)
    (h : ∀ j : Fin k, coefficient θ j = 0) : θ = 0 := by
  have h0 : ∀ n : ℤ, coefficient θ n = 0 := fun n => by
    have hk' : 0 < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hk'.ne')
    have hj' : j < k := by exact_mod_cast hj ▸ Int.emod_lt_of_pos n hk'
    have h1 := (periodic_coefficient hθ).int_mul (n / k) (n % k)
    have h2 : n % k + n / k * k = n := by
      rw [mul_comm]
      exact Int.emod_add_mul_ediv n k
    simp only [Int.cast_id, h2] at h1
    exact h1.mpr (hj ▸ h ⟨j, hj'⟩)
  have h3 : ∀ y x : ℝ, θ (x + y * I) = 0 := fun y => by
    refine eq_zero_of_integral_eq_zero (hθ.1.continuous.comp (by fun_prop)) (fun x => ?_)
      fun n => ?_
    · show θ ((x + 1 : ℝ) + y * I) = θ (x + y * I)
      rw [← hθ.2.1 (x + y * I)]
      congr 1
      push_cast
      ring
    · have h4 := integral_add_of_periodic (g := fun z => exp (-(2 * π * I * n * z)) * θ z)
        ((Differentiable.cexp (by fun_prop)).mul hθ.1) (fun z => by
          rw [hθ.2.1, exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩]
          push_cast
          ring) (y * I)
      have h5 : ∀ x : ℝ, exp (-(2 * π * I * n * x)) * θ (x + y * I) =
          exp (2 * π * I * n * (y * I)) *
            (exp (-(2 * π * I * n * (x + y * I))) * θ (x + y * I)) := by
        intro x
        rw [← mul_assoc, ← exp_add]
        congr 2
        ring
      simp only [h5]
      rw [intervalIntegral.integral_const_mul, h4]
      exact mul_eq_zero_of_right _ (h0 n)
  funext z
  rw [← re_add_im z]
  exact h3 z.im z.re

/-! ### Theta functions with given coefficients -/

/-- The mean of an exponential function of integer frequency. -/
theorem integral_exp_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, exp (2 * π * I * m * x) = if m = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (2 * π * I * m : ℂ) ≠ 0 :=
      mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.2 h)
    rw [integral_exp_mul_complex hc, ofReal_one, ofReal_zero, mul_one, mul_zero, exp_zero,
      show (2 * π * I * m : ℂ) = m * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, sub_self,
      zero_div]

/-- The Fourier coefficients of Jacobi's theta function on a line, up to the order `k`, when it is
run through `k` times. -/
theorem integral_exp_mul_jacobiTheta₂ {σ : ℂ} (hσ : 0 < σ.im) (w : ℂ) {m : ℤ} (hm : |m| < k) :
    ∫ x in (0 : ℝ)..1, exp (2 * π * I * m * x) * jacobiTheta₂ (k * x + w) σ =
      if m = 0 then 1 else 0 := by
  let f : ℤ → C(ℝ, ℂ) := fun n =>
    ⟨fun x => exp (2 * π * I * m * x) * jacobiTheta₂_term n (k * x + w) σ, by
      unfold jacobiTheta₂_term
      fun_prop⟩
  have hs : Summable fun n => ‖(f n).restrict (⟨uIcc 0 1, isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using summable_pow_mul_jacobiTheta₂_term_bound |w.im| hσ 0)
    refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).2 fun x => ?_
    show ‖exp (2 * π * I * m * x) * jacobiTheta₂_term n (k * x + w) σ‖ ≤ _
    rw [norm_mul, show (2 * π * I * m * (x : ℝ) : ℂ) = ((2 * π * m * (x : ℝ) : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
    have hi : |(k * ((x : ℝ) : ℂ) + w).im| ≤ |w.im| := by
      simp
    simpa using norm_jacobiTheta₂_term_le hσ hi le_rfl n
  have h1 := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hs
  have h2 : ∀ x : ℝ, ∑' n, f n x = exp (2 * π * I * m * x) * jacobiTheta₂ (k * x + w) σ :=
    fun x => tsum_mul_left
  have h3 : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, f n x = if n = 0 then (if m = 0 then 1 else 0) else 0 := by
    intro n
    have h4 : ∀ x : ℝ, f n x = exp (2 * π * I * n * w + π * I * n ^ 2 * σ) *
        exp (2 * π * I * (m + n * k : ℤ) * x) := fun x => by
      show exp (2 * π * I * m * x) * jacobiTheta₂_term n (k * x + w) σ = _
      rw [jacobiTheta₂_term, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    simp only [h4]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
    by_cases hn : n = 0
    · subst hn
      simp
    · have h5 : m + n * k ≠ 0 := fun h6 => by
        have h7 : |m| = |n| * k := by
          rw [eq_neg_of_add_eq_zero_left h6, abs_neg, abs_mul, Nat.abs_cast]
        have h8 : 1 ≤ |n| := Int.one_le_abs hn
        nlinarith [abs_nonneg m]
      rw [if_neg h5, if_neg hn, mul_zero]
  simp only [h2, h3] at h1
  exact h1.unique (hasSum_ite_eq 0 _)

/-- The theta function of level `k` with prescribed frequencies modulo `k`. -/
def levelTheta (k : ℕ) (τ : ℂ) (j : ℤ) (z : ℂ) : ℂ :=
  exp (2 * π * I * j * z) * jacobiTheta₂ (k * z + j * τ) (k * τ)

/-- These functions are theta functions of level `k`. -/
theorem levelTheta_mem (hk : k ≠ 0) (hτ : 0 < τ.im) (j : ℤ) :
    levelTheta k τ j ∈ thetaFunctions k τ := by
  have hσ : 0 < (k * τ : ℂ).im := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    simp
    positivity
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · refine Differentiable.mul (Differentiable.cexp (by fun_prop)) fun z => ?_
    exact (differentiableAt_jacobiTheta₂_fst (k * z + j * τ) hσ).comp z
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => k * z + j * τ) z)
  · have h1 : Function.Periodic (fun w => jacobiTheta₂ w (k * τ)) 1 :=
      fun w => jacobiTheta₂_add_left w _
    have h2 := h1.nat_mul k (k * z + j * τ)
    unfold levelTheta
    rw [show (k * (z + 1) + j * τ : ℂ) = k * z + j * τ + k * 1 by ring]
    refine congrArg₂ _ ?_ h2
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨j, by ring⟩
  · unfold levelTheta
    rw [show (k * (z + τ) + j * τ : ℂ) = k * z + j * τ + k * τ by ring, jacobiTheta₂_add_left',
      ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
    congr 2
    ring

/-- The first `k` Fourier coefficients of these functions. -/
theorem coefficient_levelTheta (hk : k ≠ 0) (hτ : 0 < τ.im) (i j : Fin k) :
    coefficient (levelTheta k τ (j : ℕ)) (i : ℕ) = if i = j then 1 else 0 := by
  have hσ : 0 < (k * τ : ℂ).im := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    simp
    positivity
  have hm : |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| < k := by
    rw [abs_lt]
    constructor <;> omega
  have h := integral_exp_mul_jacobiTheta₂ hσ (((j : ℕ) : ℤ) * τ) hm
  rw [coefficient]
  refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_) (h.trans ?_)
  · show exp (-(2 * π * I * ((i : ℕ) : ℤ) * x)) * levelTheta k τ (j : ℕ) x = _
    rw [levelTheta, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  · refine if_congr ?_ rfl rfl
    rw [sub_eq_zero]
    constructor
    · intro h1
      exact Fin.ext (by exact_mod_cast h1.symm)
    · rintro rfl
      rfl

/-- The first `k` Fourier coefficients of a theta function of level `k`. -/
def coefficients (k : ℕ) (τ : ℂ) : thetaFunctions k τ →ₗ[ℂ] (Fin k → ℂ) where
  toFun θ i := coefficient θ (i : ℕ)
  map_add' θ θ' := by
    funext i
    simp only [coefficient, Submodule.coe_add, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by have := θ.2.1.continuous; fun_prop) _ _)
      (Continuous.intervalIntegrable (by have := θ'.2.1.continuous; fun_prop) _ _)
  map_smul' c θ := by
    funext i
    simp only [coefficient, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      intervalIntegral.integral_const_mul, RingHom.id_apply]

/-- **The theta functions of level `k` are given by their first `k` Fourier coefficients.** -/
theorem bijective_coefficients (hk : k ≠ 0) (hτ : 0 < τ.im) :
    Function.Bijective (coefficients k τ) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun θ h => Subtype.ext ?_
    exact eq_zero_of_coefficient hk θ.2 fun j => congrFun h j
  · intro c
    refine ⟨∑ j, c j • ⟨levelTheta k τ (j : ℕ), levelTheta_mem hk hτ _⟩, funext fun i => ?_⟩
    have h : ∀ j : Fin k, coefficients k τ ⟨levelTheta k τ (j : ℕ), levelTheta_mem hk hτ _⟩ i =
        if i = j then 1 else 0 := fun j => coefficient_levelTheta hk hτ i j
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, h, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The theta functions of level `k` form a space of dimension `k`.** -/
theorem finrank_thetaFunctions (hk : k ≠ 0) (hτ : 0 < τ.im) :
    Module.finrank ℂ (thetaFunctions k τ) = k := by
  rw [(LinearEquiv.ofBijective _ (bijective_coefficients hk hτ)).finrank_eq, Module.finrank_fin_fun]

end ComplementaryLemmas
