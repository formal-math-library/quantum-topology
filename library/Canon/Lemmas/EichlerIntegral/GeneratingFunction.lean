import Canon.Lemmas.EichlerIntegral.Series
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The generating function `∑ ψ(n) exp (-n s)` of a function on `ℤ/M`

It is a rational function of `exp (-s)`. When `∑ ψ = 0` it has no pole at `0` and is bounded in
cones around the positive real axis.

## Main results

* `EichlerIntegral.hasSum_gen`
* `EichlerIntegral.gen_neg`
* `EichlerIntegral.exists_norm_gen_le_cone`
-/

noncomputable section

open Complex Filter Topology

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] (ψ : ZMod M → ℂ)

/-- The numerator `∑ ψ(r) exp (-r s)` over the residues `0 ≤ r < M`. -/
def num (s : ℂ) : ℂ := ∑ r : ZMod M, ψ r * cexp (-(r.val : ℂ) * s)

/-- The continuation `num ψ s / (1 - exp (-M s))` of the generating function. -/
def gen (s : ℂ) : ℂ := num ψ s / (1 - cexp (-(M : ℂ) * s))

/-- The numerator is entire. -/
theorem differentiable_num : Differentiable ℂ (num ψ) :=
  Differentiable.fun_sum fun _ _ => ((differentiable_id.const_mul _).cexp).const_mul _

/-- The numerator at zero is the sum of the values. -/
theorem num_zero : num ψ 0 = ∑ r, ψ r := by simp [num]

/-- The denominator does not vanish off the imaginary axis. -/
theorem one_sub_exp_ne_zero {s : ℂ} (hs : s.re ≠ 0) : 1 - cexp (-(M : ℂ) * s) ≠ 0 := by
  intro h
  have h1 := congr_arg norm (sub_eq_zero.1 h).symm
  rw [norm_one, norm_exp, Real.exp_eq_one_iff, mul_re, neg_re, neg_im, natCast_re, natCast_im,
    neg_zero, zero_mul, sub_zero, mul_eq_zero, neg_eq_zero, Nat.cast_eq_zero] at h1
  exact h1.elim (NeZero.ne M) hs

/-- The generating function is differentiable where the denominator does not vanish. -/
theorem differentiableAt_gen {s : ℂ} (hs : 1 - cexp (-(M : ℂ) * s) ≠ 0) :
    DifferentiableAt ℂ (gen ψ) s :=
  (differentiable_num ψ s).div
    ((((differentiable_id.const_mul _).cexp).const_sub 1) s) hs

/-- In the half plane `0 < re s` the continuation is the sum of the series. -/
theorem hasSum_gen {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ => ψ n * cexp (-(n : ℂ) * s)) (gen ψ s) := by
  set a : ℕ → ℂ := fun n => ψ n * cexp (-(n : ℂ) * s)
  have hsum : Summable a := by
    refine .of_norm_bounded ((Real.summable_pow_mul_exp_neg_nat_mul 0 hs).mul_left
      (∑ r, ‖ψ r‖)) fun n => ?_
    rw [norm_mul, norm_exp, pow_zero, one_mul]
    refine mul_le_mul (norm_le_sum ψ _) (le_of_eq ?_) (Real.exp_pos _).le
      (Finset.sum_nonneg fun r _ => norm_nonneg _)
    simp [mul_comm]
  have hshift : ∀ n, a (n + M) = cexp (-(M : ℂ) * s) * a n := fun n => by
    simp only [a]
    rw [Nat.cast_add n M (R := ZMod M), ZMod.natCast_self, add_zero, mul_left_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hfin : ∑ i ∈ Finset.range M, a i = num ψ s := by
    refine Finset.sum_bij' (fun n _ => (n : ZMod M)) (fun r _ => r.val)
      (fun n _ => Finset.mem_univ _) (fun r _ => Finset.mem_range.2 (ZMod.val_lt r))
      (fun n hn => ZMod.val_cast_of_lt (Finset.mem_range.1 hn))
      (fun r _ => ZMod.natCast_zmod_val r) (fun n hn => ?_)
    simp only [a, ZMod.val_cast_of_lt (Finset.mem_range.1 hn)]
  have h := hsum.sum_add_tsum_nat_add M
  simp only [hshift, tsum_mul_left, hfin] at h
  have hne := one_sub_exp_ne_zero (M := M) hs.ne'
  have : gen ψ s = ∑' n, a n := by
    rw [gen, div_eq_iff hne]
    linear_combination h
  rw [this]
  exact hsum.hasSum

/-- The parity of the continuation. -/
theorem gen_neg {p : ℂ} (hp : ∀ r, ψ (-r) = p * ψ r) (h0 : ψ 0 = 0) (s : ℂ) :
    gen ψ (-s) = -p * gen ψ s := by
  have hnum : num ψ (-s) = p * cexp ((M : ℂ) * s) * num ψ s := by
    rw [num, num, Finset.mul_sum, ← Equiv.sum_comp (Equiv.neg (ZMod M))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases eq_or_ne r 0 with rfl | hr
    · simp [h0]
    · rw [Equiv.neg_apply, hp r, ZMod.neg_val, if_neg hr, mul_assoc, mul_assoc,
        mul_left_comm (cexp ((M : ℂ) * s)), ← Complex.exp_add, Nat.cast_sub (ZMod.val_le r)]
      congr 3
      ring
  have hden : 1 - cexp (-(M : ℂ) * -s) =
      -(cexp ((M : ℂ) * s) * (1 - cexp (-(M : ℂ) * s))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    ring_nf
    simp [sub_eq_neg_add]
  rw [gen, gen, hnum, hden, div_neg, mul_assoc, mul_div_assoc, mul_div_mul_left _ _
    (Complex.exp_ne_zero _)]
  ring

/-- With sum `0` over a period the continuation is bounded near `0`. -/
theorem exists_norm_gen_le_near_zero (hm : ∑ r, ψ r = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → ‖gen ψ s‖ ≤ C := by
  set D : ℂ → ℂ := fun s => 1 - cexp (-(M : ℂ) * s)
  have hD : HasDerivAt D (M : ℂ) 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul (-(M : ℂ))).cexp).const_sub 1
    simpa [D] using h
  have hD0 : D 0 = 0 := by simp [D]
  have hne : dslope D 0 0 ≠ 0 := by
    rw [dslope_same, hD.deriv]
    exact Nat.cast_ne_zero.2 (NeZero.ne M)
  have hc : ContinuousAt (fun s => dslope (num ψ) 0 s / dslope D 0 s) 0 :=
    (continuousAt_dslope_same.2 (differentiable_num ψ 0)).div
      (continuousAt_dslope_same.2 hD.differentiableAt) hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨δ, hδ, ‖dslope (num ψ) 0 0 / dslope D 0 0‖ + 1, fun s hs hsd => ?_⟩
  have h := hball (x := s) (by simpa [dist_eq_norm] using hsd)
  have heq : gen ψ s = dslope (num ψ) 0 s / dslope D 0 s := by
    rw [dslope_of_ne _ hs, dslope_of_ne _ hs, slope_def_field, slope_def_field, num_zero, hm,
      hD0, sub_zero, sub_zero, sub_zero, div_div_div_cancel_right₀ hs]
    rfl
  rw [dist_eq_norm] at h
  rw [heq]
  exact le_trans (norm_le_norm_add_norm_sub' _ _) (add_le_add le_rfl h.le)

/-- With sum `0` over a period the continuation is bounded in cones around the positive axis. -/
theorem exists_norm_gen_le_cone (hm : ∑ r, ψ r = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℂ, κ * |s.im| ≤ s.re → s ≠ 0 → ‖gen ψ s‖ ≤ C := by
  obtain ⟨δ, hδ, C, hC⟩ := exists_norm_gen_le_near_zero ψ hm
  set c := δ * κ / (1 + κ)
  have hc : 0 < c := by positivity
  have hc1 : 0 < 1 - Real.exp (-(M * c)) := by
    have := mul_pos (natCast_pos' (M := M)) hc
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  refine ⟨max C 0 + (∑ r, ‖ψ r‖) / (1 - Real.exp (-(M * c))),
    add_nonneg (le_max_right _ _) (div_nonneg (Finset.sum_nonneg fun r _ => norm_nonneg _) hc1.le),
    fun s hs hs0 => ?_⟩
  have hre : 0 ≤ s.re := le_trans (by positivity) hs
  rcases lt_or_ge ‖s‖ δ with h | h
  · exact le_add_of_le_of_nonneg ((hC s hs0 h).trans (le_max_left _ _))
      (div_nonneg (Finset.sum_nonneg fun r _ => norm_nonneg _) hc1.le)
  refine le_add_of_nonneg_of_le (le_max_right _ _) ?_
  have hres : c ≤ s.re := by
    rw [div_le_iff₀ (by positivity)]
    have := norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hre] at this
    nlinarith
  have hden : 1 - Real.exp (-(M * c)) ≤ ‖1 - cexp (-(M : ℂ) * s)‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_exp, sub_le_sub_iff_left, Real.exp_le_exp]
    simpa using mul_le_mul_of_nonneg_left hres (natCast_pos' (M := M)).le
  rw [gen, norm_div]
  refine div_le_div₀ (Finset.sum_nonneg fun r _ => norm_nonneg _) ?_ hc1 hden
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_exp]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) hre
  rw [neg_mul, neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
  linarith

end EichlerIntegral
