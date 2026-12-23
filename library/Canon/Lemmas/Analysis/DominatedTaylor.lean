/-
Asymptotic expansions of sums of entire functions sampled at `1 / n`.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Asymptotic expansion of a dominated series of entire functions

Let `f s` be entire functions with `‖f s x‖ ≤ b s` for `‖x‖ * D s ≤ 1`, such that all series
`∑ b s * D s ^ j` converge, and let `F n s` be bounded by `b s` and equal to `f s (1 / n)` for
`D s ≤ n`.  Then `∑' s, F n s` has an asymptotic expansion in powers of `1 / n` to every order.
The coefficients are the sums of the Taylor coefficients of the `f s` at `0`, which Cauchy's
estimate bounds by `b s * D s ^ k`.

## Main result

* `exists_asymptoticExpansion_tsum_of_dominated`
-/

open Finset

/-- **Taylor's formula with the Cauchy bound.** An entire function bounded by `b` on the disc
`‖x‖ * D ≤ 1` has Taylor coefficients `c k` of norm at most `b * D ^ k`, and at a point `x` with
`‖x‖ * D ≤ 1 / 2` differs from its Taylor polynomial of degree `M` by at most
`2 * b * (‖x‖ * D) ^ (M + 1)`. -/
theorem exists_taylorCoeff_of_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {D b : ℝ} (hD : 0 < D)
    (hb : ∀ x, ‖x‖ * D ≤ 1 → ‖f x‖ ≤ b) :
    ∃ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ b * D ^ k) ∧ ∀ (x : ℂ) (M : ℕ), ‖x‖ * D ≤ 1 / 2 →
      ‖f x - ∑ k ∈ range (M + 1), c k * x ^ k‖ ≤ 2 * b * (‖x‖ * D) ^ (M + 1) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (by simp))
  let c : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  have hc : ∀ k, ‖c k‖ ≤ b * D ^ k := by
    intro k
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (inv_pos.mpr hD)
      (hf.diffContOnCl (s := Metric.ball (0 : ℂ) D⁻¹)) (fun z hz => hb z (by
        rw [mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ hD.ne']))
    simp only [c, norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ (by exact_mod_cast k.factorial_pos)]
    refine h.trans_eq ?_
    rw [inv_pow, div_inv_eq_mul, mul_assoc]
  refine ⟨c, hc, fun x M hx => ?_⟩
  set u := ‖x‖ * D with hu
  have hu0 : 0 ≤ u := by positivity
  have hsum : HasSum (fun k => c k * x ^ k) (f x) := by
    have h := Complex.hasSum_taylorSeries_of_entire hf 0 x
    simp only [sub_zero, smul_eq_mul] at h
    exact h.congr_fun fun k => by simp only [c]; ring
  have htail := (hasSum_nat_add_iff' (M + 1)).mpr hsum
  have hgeo : HasSum (fun j => b * u ^ (M + 1) * u ^ j) (b * u ^ (M + 1) * (1 - u)⁻¹) :=
    (hasSum_geometric_of_lt_one hu0 (by linarith)).mul_left _
  have hle : ∀ j, ‖c (j + (M + 1)) * x ^ (j + (M + 1))‖ ≤ b * u ^ (M + 1) * u ^ j := by
    intro j
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (hc _) (by positivity)).trans_eq ?_
    rw [hu]
    ring
  refine (htail.norm_le_of_bounded hgeo hle).trans ?_
  calc b * u ^ (M + 1) * (1 - u)⁻¹ ≤ b * u ^ (M + 1) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
    _ = 2 * b * u ^ (M + 1) := by ring

/-- **Asymptotic expansion of a dominated series.** For entire functions `f s` bounded by `b s`
on the discs `‖x‖ * D s ≤ 1`, with all series `∑ b s * D s ^ j` convergent, and `F n s` bounded
by `b s` for `n ≥ 1` and equal to `f s (1 / n)` for `D s ≤ n`, the sums `∑' s, F n s` have an
asymptotic expansion in powers of `1 / n` to every order, with error constants that depend on `b`
and `D` alone. -/
theorem exists_asymptoticExpansion_tsum_of_dominated {β : Type*} (f : β → ℂ → ℂ)
    (F : ℕ → β → ℂ) (b : β → ℝ) (D : β → ℕ) (hD : ∀ s, 1 ≤ D s)
    (hf : ∀ s, Differentiable ℂ (f s)) (hb : ∀ s x, ‖x‖ * (D s : ℝ) ≤ 1 → ‖f s x‖ ≤ b s)
    (hF : ∀ n, 1 ≤ n → ∀ s, ‖F n s‖ ≤ b s)
    (hFf : ∀ n, 1 ≤ n → ∀ s, D s ≤ n → F n s = f s ((n : ℂ)⁻¹))
    (hsum : ∀ j : ℕ, Summable fun s => b s * (D s : ℝ) ^ j) :
    ∃ a : ℕ → ℂ, ∀ M n : ℕ, 1 ≤ n →
      ‖(∑' s, F n s) - ∑ k ∈ range (M + 1), a k * ((n : ℂ)⁻¹) ^ k‖ ≤
        (((M : ℝ) + 2) * 2 ^ (M + 1) * (∑' s, b s * (D s : ℝ) ^ (M + 1))) *
          ((n : ℝ)⁻¹) ^ (M + 1) := by
  have hD0 : ∀ s, (0 : ℝ) < D s := fun s => by exact_mod_cast hD s
  have hb0 : ∀ s, 0 ≤ b s := fun s => (norm_nonneg _).trans (hb s 0 (by simp))
  choose c hc htay using fun s => exists_taylorCoeff_of_bound (hf s) (hD0 s) (hb s)
  refine ⟨fun k => ∑' s, c s k, fun M n hn => ?_⟩
  set B : ℝ := ∑' s, b s * (D s : ℝ) ^ (M + 1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcsum : ∀ k, Summable fun s => c s k := fun k =>
    Summable.of_norm_bounded (hsum k) fun s => hc s k
  have hb' : Summable b := (hsum 0).congr fun s => by simp
  have hFsum : Summable fun s => F n s := Summable.of_norm_bounded hb' (hF n hn)
  have hkey : ∀ s, ‖F n s - ∑ k ∈ range (M + 1), c s k * ((n : ℂ)⁻¹) ^ k‖ ≤
      ((M : ℝ) + 2) * 2 ^ (M + 1) * ((n : ℝ)⁻¹) ^ (M + 1) * (b s * (D s : ℝ) ^ (M + 1)) := by
    intro s
    have hbs := hb0 s
    have hnorm : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    by_cases h : 2 * D s ≤ n
    · have hx : ‖(n : ℂ)⁻¹‖ * (D s : ℝ) ≤ 1 / 2 := by
        rw [hnorm, inv_mul_le_iff₀ hn0]
        have : 2 * (D s : ℝ) ≤ n := by exact_mod_cast h
        linarith
      rw [hFf n hn s (by omega)]
      refine (htay s _ M hx).trans ?_
      rw [hnorm, mul_pow]
      calc 2 * b s * (((n : ℝ)⁻¹) ^ (M + 1) * (D s : ℝ) ^ (M + 1))
          = 2 * (((n : ℝ)⁻¹) ^ (M + 1) * (b s * (D s : ℝ) ^ (M + 1))) := by ring
        _ ≤ ((M : ℝ) + 2) * 2 ^ (M + 1) * (((n : ℝ)⁻¹) ^ (M + 1) * (b s * (D s : ℝ) ^ (M + 1))) :=
            mul_le_mul_of_nonneg_right (by
              have h1 : (1 : ℝ) ≤ 2 ^ (M + 1) := one_le_pow₀ one_le_two
              nlinarith [Nat.cast_nonneg (α := ℝ) M]) (by positivity)
        _ = _ := by ring
    · set u := (n : ℝ)⁻¹ * (D s : ℝ) with hu
      have hu2 : 1 ≤ 2 * u := by
        have : (n : ℝ) ≤ 2 * D s := by exact_mod_cast (Nat.le_of_lt (not_le.mp h))
        rw [hu, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, le_inv_mul_iff₀ hn0]
        linarith
      have hu0 : 0 ≤ u := by linarith
      have hpow : ∀ k, k ≤ M + 1 → b s * u ^ k ≤ b s * (2 * u) ^ (M + 1) := fun k hk =>
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hu0 (by linarith) k).trans (pow_le_pow_right₀ hu2 hk)) hbs
      calc ‖F n s - ∑ k ∈ range (M + 1), c s k * ((n : ℂ)⁻¹) ^ k‖
          ≤ b s + ∑ k ∈ range (M + 1), b s * u ^ k := by
            refine (norm_sub_le _ _).trans (add_le_add (hF n hn s) ((norm_sum_le _ _).trans
              (sum_le_sum fun k _ => ?_)))
            rw [norm_mul, norm_pow, hnorm, hu]
            refine (mul_le_mul_of_nonneg_right (hc s k) (by positivity)).trans_eq ?_
            ring
        _ ≤ b s * (2 * u) ^ (M + 1) + ∑ k ∈ range (M + 1), b s * (2 * u) ^ (M + 1) := by
            refine add_le_add ?_ (sum_le_sum fun k hk => hpow k (mem_range.mp hk).le)
            exact le_mul_of_one_le_right hbs (one_le_pow₀ hu2)
        _ = _ := by
            rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hu]
            ring
  have hmaj : HasSum
      (fun s => ((M : ℝ) + 2) * 2 ^ (M + 1) * ((n : ℝ)⁻¹) ^ (M + 1) *
        (b s * (D s : ℝ) ^ (M + 1)))
      (((M : ℝ) + 2) * 2 ^ (M + 1) * ((n : ℝ)⁻¹) ^ (M + 1) * B) :=
    ((hsum (M + 1)).hasSum).mul_left _
  have hdiff : HasSum (fun s => F n s - ∑ k ∈ range (M + 1), c s k * ((n : ℂ)⁻¹) ^ k)
      ((∑' s, F n s) - ∑ k ∈ range (M + 1), (∑' s, c s k) * ((n : ℂ)⁻¹) ^ k) :=
    hFsum.hasSum.sub (hasSum_sum fun k _ => ((hcsum k).hasSum).mul_right _)
  exact (hdiff.norm_le_of_bounded hmaj hkey).trans_eq (by ring)
