import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# One-parameter subgroups of the units of a Banach algebra

A continuous homomorphism from the real line to the units of a real Banach algebra is given by the
exponential function; in particular it is smooth.  The units have no small subgroups.

## Main results

* `ComplementaryLemmas.exists_oneParameter_eq_exp`: one-parameter subgroups are exponential functions.
* `ComplementaryLemmas.contDiff_oneParameter`: one-parameter subgroups are smooth.
* `ComplementaryLemmas.exists_nhds_forall_subgroup_eq_bot`: a neighbourhood of `1` contains no other
  subgroup than the trivial one.
-/

open Set Filter Topology
open scoped ContDiff

namespace ComplementaryLemmas

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section Exponential

variable [CompleteSpace A]

/-- A continuous function on the line with `x (s + t) = x s * x t` and `x 0 = 1` has the derivative
`x t * B` at `t`, for a fixed element `B`. -/
theorem exists_hasDerivAt_mul {x : ℝ → A} (hx : Continuous x) (h0 : x 0 = 1)
    (hadd : ∀ s t, x (s + t) = x s * x t) : ∃ B : A, ∀ t, HasDerivAt x (x t * B) t := by
  let F : ℝ → A := fun t => ∫ s in (0 : ℝ)..t, x s
  have hF : ∀ t, HasDerivAt F (x t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable _ _)
      (hx.stronglyMeasurableAtFilter _ _) hx.continuousAt
  have hshift : ∀ t a, F (t + a) - F t = x t * F a := by
    intro t a
    have h1 : F (t + a) - F t = ∫ s in t..t + a, x s :=
      intervalIntegral.integral_interval_sub_left (hx.intervalIntegrable _ _)
        (hx.intervalIntegrable _ _)
    have h2 : (∫ s in (0 : ℝ)..a, x (t + s)) = ∫ s in t..t + a, x s := by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
    have h3 : (∫ s in (0 : ℝ)..a, x (t + s)) = x t * F a := by
      simp only [hadd]
      exact (ContinuousLinearMap.mul ℝ A (x t)).intervalIntegral_comp_comm
        (hx.intervalIntegrable _ _)
    rw [h1, ← h2, h3]
  obtain ⟨a, ha⟩ : ∃ a, IsUnit (F a) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hF 0)
    rw [h0] at h1
    obtain ⟨a, ha, ha0⟩ := ((h1.eventually (Units.isOpen.mem_nhds isUnit_one)).and
      self_mem_nhdsWithin).exists
    refine ⟨a, ?_⟩
    have h2 : F a = a • a⁻¹ • (F (0 + a) - F 0) := by
      rw [smul_inv_smul₀ ha0, zero_add, show F 0 = 0 from intervalIntegral.integral_same, sub_zero]
    rw [h2]
    exact (ha : IsUnit _).smul (Units.mk0 a ha0)
  obtain ⟨c, hc⟩ := ha
  refine ⟨(x a - 1) * ↑c⁻¹, fun t => ?_⟩
  have h1 : HasDerivAt (fun t => (F (t + a) - F t) * ↑c⁻¹) ((x (t + a) - x t) * ↑c⁻¹) t :=
    ((HasDerivAt.comp_add_const t a (hF (t + a))).sub (hF t)).mul_const _
  have h2 : (fun t => (F (t + a) - F t) * ↑c⁻¹) = x := funext fun t => by
    rw [hshift, ← hc, Units.mul_inv_cancel_right]
  rw [h2] at h1
  convert h1 using 1
  rw [hadd, ← mul_assoc, mul_sub, mul_one]

theorem exp_neg_mul_exp (x : A) : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← NormedSpace.exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

/-- **One-parameter subgroups are exponential functions.** -/
theorem exists_oneParameter_eq_exp (X : Multiplicative ℝ →ₜ* Aˣ) :
    ∃ B : A, ∀ t : ℝ, (X (.ofAdd t) : A) = NormedSpace.exp (t • B) := by
  obtain ⟨B, hB⟩ := exists_hasDerivAt_mul (x := fun t => (X (.ofAdd t) : A))
    (Units.continuous_val.comp (X.continuous_toFun.comp continuous_ofAdd))
    (by rw [ofAdd_zero, map_one, Units.val_one])
    (fun s t => by rw [ofAdd_add, map_mul, Units.val_mul])
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => (X (.ofAdd t) : A) * NormedSpace.exp (t • -B)) 0 t :=
    fun t => by
      convert HasDerivAt.fun_mul (hB t) (hasDerivAt_exp_smul_const' (-B) t) using 1
      noncomm_ring
  have h2 : ∀ t : ℝ, (X (.ofAdd t) : A) * NormedSpace.exp (t • -B) = 1 := fun t => by
    have h3 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    simpa using h3
  refine ⟨B, fun t => ?_⟩
  have h3 := congrArg (· * NormedSpace.exp (t • B)) (h2 t)
  simpa only [smul_neg, mul_assoc, exp_neg_mul_exp, mul_one, one_mul] using h3

/-- **One-parameter subgroups are smooth.** -/
theorem contDiff_oneParameter (X : Multiplicative ℝ →ₜ* Aˣ) {n : ℕ∞ω} :
    ContDiff ℝ n fun t : ℝ => (X (.ofAdd t) : A) := by
  obtain ⟨B, hB⟩ := exists_oneParameter_eq_exp X
  rw [funext hB]
  have h : ContDiff ℝ n (NormedSpace.exp : A → A) := contDiff_iff_contDiffAt.2 fun x =>
    (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h.comp (contDiff_id.smul contDiff_const)

end Exponential

/-- **The units of a normed algebra have no small subgroups.** -/
theorem exists_nhds_forall_subgroup_eq_bot :
    ∃ U ∈ 𝓝 (1 : Aˣ), ∀ K : Subgroup Aˣ, (K : Set Aˣ) ⊆ U → K = ⊥ := by
  refine ⟨{u | ‖(u : A) - 1‖ < 1 / 2}, ?_, fun K hK => ?_⟩
  · have h : Continuous fun u : Aˣ => ‖(u : A) - 1‖ :=
      (Units.continuous_val.sub continuous_const).norm
    exact (isOpen_lt h continuous_const).mem_nhds (by simp)
  · rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    have h1 : ∀ v : Aˣ, v ∈ K → 3 / 2 * ‖(v : A) - 1‖ ≤ ‖((v ^ 2 : Aˣ) : A) - 1‖ := by
      intro v hv
      have h2 : ((v ^ 2 : Aˣ) : A) - 1 = (2 : ℝ) • ((v : A) - 1) + ((v : A) - 1) * (v - 1) := by
        rw [Units.val_pow_eq_pow_val, two_smul]
        noncomm_ring
      have h3 : ‖((v : A) - 1) * (v - 1)‖ ≤ ‖(v : A) - 1‖ * (1 / 2) :=
        (norm_mul_le _ _).trans (by gcongr; exact (hK hv).le)
      have h4 : ‖(2 : ℝ) • ((v : A) - 1)‖ = 2 * ‖(v : A) - 1‖ := by
        rw [norm_smul, Real.norm_ofNat]
      have h5 := norm_sub_le (((v ^ 2 : Aˣ) : A) - 1) (((v : A) - 1) * (v - 1))
      rw [h2, add_sub_cancel_right, h4, ← h2] at h5
      linarith
    have h2 : ∀ k : ℕ, (3 / 2) ^ k * ‖(u : A) - 1‖ ≤ ‖((u ^ 2 ^ k : Aˣ) : A) - 1‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h3 := h1 (u ^ 2 ^ k) (K.pow_mem hu _)
        rw [← pow_mul, ← pow_succ] at h3
        rw [pow_succ' (3 / 2 : ℝ), mul_assoc]
        linarith
    have h3 : ‖(u : A) - 1‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖(u : A) - 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 2 / ‖(u : A) - 1‖)
        (show (1 : ℝ) < 3 / 2 by norm_num)
      rw [div_lt_iff₀ hpos] at hk
      exact absurd (hk.trans_le (h2 k)) (hK (K.pow_mem hu (2 ^ k))).not_gt
    exact Units.ext (sub_eq_zero.1 (norm_eq_zero.1 h3))

end ComplementaryLemmas
