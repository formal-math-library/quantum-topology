/-
The sums over the integers of a cyclic expansion near a root of unity, with their rate.
-/
import Canon.CyclicExpansion
import Canon.Lemmas.CyclicExpansion.Evaluation
import Canon.Lemmas.CyclicExpansion.Reindex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The sums over the integers near a root of unity

Proposition 1.4 (3) of Marché and Santharoubane, with its remainder: for maps `f_α` that are
continuous, compactly supported and piecewise polynomial, and for `u ^ (2β) = 1`, the sums over `ℤ`
of a cyclic expansion, evaluated at `u e^{iπθ/p}`, are `∑_α u ^ α ∫ f_α(x) e^{2πiβθx} dx + O(1/p)`.
For maps that are only continuous with compact support they have the same limit, but the remainder
can be larger; the maps of `classC` are Lipschitz.

## Main results

* `Checks.CyclicExpansion.norm_smul_finsum_sub_integral_le`: the Riemann sums of a Lipschitz map.
* `Checks.CyclicExpansion.exists_norm_algHom_cyclicSum_sub_integral_le`: the proposition.
-/

open MeasureTheory Polynomial CyclicExpansion

namespace Checks.CyclicExpansion

/-- For a map `g` with Lipschitz constant `L` that vanishes outside `(-R, R)`, the average
`(1/p) ∑_{n ∈ ℤ} g (n/p)` differs from the integral of `g` by at most `2 R L / p`. -/
theorem norm_smul_finsum_sub_integral_le {g : ℝ → ℂ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ s t, ‖g s - g t‖ ≤ L * |s - t|) {R : ℕ} (hR : ∀ t : ℝ, (R : ℝ) ≤ |t| → g t = 0)
    {p : ℕ} (hp : p ≠ 0) :
    ‖(1 / (p : ℝ)) • ∑ᶠ n : ℤ, g ((n : ℝ) / p) - ∫ x, g x‖ ≤ 2 * R * L / p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hc : Continuous g := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun s t => by
    rw [dist_eq_norm, Real.dist_eq]
    exact hL s t).continuous
  have hint : ∫ x, g x = ∫ x in (-(R : ℝ))..R, g x :=
    (intervalIntegral.integral_eq_integral_of_support_subset fun x hx => by
      by_contra h
      refine hx (hR x ?_)
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
      rcases h with h | h
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans h.le (le_abs_self x)).symm
  set a : ℕ → ℝ := fun k => -(R : ℝ) + k / p with ha
  have hsum : ∑ᶠ n : ℤ, g ((n : ℝ) / p) = ∑ k ∈ Finset.range (2 * R * p), g (a k) := by
    have hsupp : (Function.support fun n : ℤ => g ((n : ℝ) / p)) ⊆
        ((Finset.range (2 * R * p)).image fun k : ℕ => (k : ℤ) - R * p : Finset ℤ) := by
      intro n hn
      rw [Finset.coe_image, Set.mem_image]
      have habs : |(n : ℝ) / p| < R := lt_of_not_ge fun h => hn (hR _ h)
      rw [abs_div, abs_of_pos hpR, div_lt_iff₀ hpR] at habs
      have hnat : |n| < (R : ℤ) * p := by exact_mod_cast habs
      rw [abs_lt] at hnat
      refine ⟨(n + R * p).toNat, ?_, by omega⟩
      rw [Finset.coe_range, Set.mem_Iio, Int.toNat_lt (by omega)]
      push_cast
      linarith
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun x _ y _ h => by
      simpa using h]
    refine Finset.sum_congr rfl fun k _ => congrArg g ?_
    simp only [ha]
    push_cast
    field_simp
    ring
  have hstep : ∀ k, a (k + 1) - a k = 1 / (p : ℝ) := fun k => by
    simp only [ha]
    push_cast
    field_simp
    ring
  have hsplit : ∫ x in (-(R : ℝ))..R, g x =
      ∑ k ∈ Finset.range (2 * R * p), ∫ x in a k..a (k + 1), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hc.intervalIntegrable _ _]
    congr 1
    · simp [ha]
    · simp only [ha]
      push_cast
      field_simp
      ring
  have hterm : ∀ k, ‖(1 / (p : ℝ)) • g (a k) - ∫ x in a k..a (k + 1), g x‖ ≤
      L * (1 / p) * (1 / p) := by
    intro k
    have hk : 0 < a (k + 1) - a k := by rw [hstep]; positivity
    rw [norm_sub_rev, ← hstep, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_).trans
      (by rw [abs_of_pos hk])
    rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hx
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rw [abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  rw [hint, hsplit, hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- The map `x ↦ f x e^{icx}` is Lipschitz, for a bounded Lipschitz map `f`. -/
theorem norm_mul_exp_sub_le {f : ℝ → ℝ} {L B : ℝ} (hL : ∀ s t, |f s - f t| ≤ L * |s - t|)
    (hB : ∀ t, |f t| ≤ B) (c s t : ℝ) :
    ‖(f s : ℂ) * Complex.exp (c * s * Complex.I) - (f t : ℂ) * Complex.exp (c * t * Complex.I)‖ ≤
      (L + B * |c|) * |s - t| := by
  have hexp : ∀ x : ℝ, ‖Complex.exp (c * x * Complex.I)‖ = 1 := fun x => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hdiff : ‖Complex.exp (c * s * Complex.I) - Complex.exp (c * t * Complex.I)‖ ≤
      |c| * |s - t| := by
    have h : Complex.exp (c * s * Complex.I) - Complex.exp (c * t * Complex.I) =
        Complex.exp (c * t * Complex.I) *
          (Complex.exp (Complex.I * ((c * (s - t) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      push_cast
      ring_nf
    rw [h, norm_mul, hexp, one_mul, ← abs_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  calc ‖(f s : ℂ) * Complex.exp (c * s * Complex.I) - (f t : ℂ) * Complex.exp (c * t * Complex.I)‖
      = ‖((f s - f t : ℝ) : ℂ) * Complex.exp (c * s * Complex.I) +
          (f t : ℂ) * (Complex.exp (c * s * Complex.I) - Complex.exp (c * t * Complex.I))‖ := by
        push_cast
        ring_nf
    _ ≤ |f s - f t| * 1 + |f t| * (|c| * |s - t|) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hexp, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ ≤ L * |s - t| * 1 + B * (|c| * |s - t|) :=
        add_le_add (mul_le_mul_of_nonneg_right (hL s t) zero_le_one)
          (mul_le_mul_of_nonneg_right (hB t) (by positivity))
    _ = (L + B * |c|) * |s - t| := by ring

/-- **Proposition 1.4 (3) of Marché and Santharoubane, with the remainder `O(1/p)`.**  At the
roots of unity `ζ = u e^{iπθ/p}`, with `u ^ (2β) = 1`, the sums over `ℤ` of a cyclic expansion with
maps `f_α` in `classC` are `∑_α u ^ α ∫ f_α(x) e^{2πiβθx} dx + O(1/p)`. -/
theorem exists_norm_algHom_cyclicSum_sub_integral_le {β : ℕ} (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) {u : ℂ} (hu : u ^ (2 * β) = 1) (θ : ℝ) :
    ∃ C : ℝ, ∀ p : ℕ, p ≠ 0 → ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
      φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) =
          u * Complex.exp (Real.pi * θ / p * Complex.I) →
        ‖φ (cyclicSum p β f) - ∑ α : Fin (2 * β), u ^ (α : ℕ) *
          ∫ x : ℝ, (f α x : ℂ) * Complex.exp (2 * Real.pi * β * θ * x * Complex.I)‖ ≤ C / p := by
  obtain ⟨L, R, hL0, hL, hR⟩ := exists_lipschitz_bound_of_piecewise_eval f hf
  have hR1 : ∀ α, ∀ t : ℝ, ((R + 1 : ℕ) : ℝ) ≤ |t| → f α t = 0 := fun α t ht =>
    hR α t (lt_of_lt_of_le (by push_cast; linarith) ht)
  set c : ℝ := 2 * Real.pi * β * θ with hc
  set B : ℝ := L * (2 * (R + 1 : ℕ)) with hB
  have hfB : ∀ α t, |f α t| ≤ B := fun α t => by
    rcases le_total ((R + 1 : ℕ) : ℝ) |t| with h | h
    · rw [hR1 α t h, abs_zero]
      positivity
    · have h0 : f α ((R + 1 : ℕ) : ℝ) = 0 := hR1 α _ (le_abs_self _)
      have h1 := hL α t ((R + 1 : ℕ) : ℝ)
      rw [h0, sub_zero] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL0)
      refine (abs_sub _ _).trans ?_
      rw [Nat.abs_cast]
      linarith
  set g : Fin (2 * β) → ℝ → ℂ := fun α x => (f α x : ℂ) * Complex.exp (c * x * Complex.I) with hg
  set M : ℝ := L + B * |c| with hM
  have hM0 : 0 ≤ M := by positivity
  have hgM : ∀ α s t, ‖g α s - g α t‖ ≤ M * |s - t| := fun α =>
    norm_mul_exp_sub_le (hL α) (hfB α) c
  have hgR : ∀ α, ∀ t : ℝ, ((R + 1 : ℕ) : ℝ) ≤ |t| → g α t = 0 := fun α t ht => by
    simp [hg, hR1 α t ht]
  refine ⟨∑ α : Fin (2 * β), (|Real.pi * θ * (α : ℕ)| * ‖∫ x, g α x‖ + 2 * (R + 1 : ℕ) * M),
    fun p hp φ hφ => ?_⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  set e : ℂ := Complex.exp (Real.pi * θ / p * Complex.I) with he
  have hrate : ∀ α, ‖(1 / (p : ℝ)) • ∑ᶠ n : ℤ, g α ((n : ℝ) / p) - ∫ x, g α x‖ ≤
      2 * (R + 1 : ℕ) * M / p := fun α =>
    norm_smul_finsum_sub_integral_le hM0 (hgM α) (hgR α) hp
  have hval : φ (cyclicSum p β f) = ∑ α : Fin (2 * β), u ^ (α : ℕ) * (e ^ (α : ℕ) *
      ((1 / (p : ℝ)) • ∑ᶠ n : ℤ, g α ((n : ℝ) / p))) := by
    rw [cyclicSum, algHom_smul_sum_finsum_zpow p hp φ (rootUnit p) rfl (2 * β)
      (fun α : Fin (2 * β) => (α : ℕ)) f fun α => ⟨(hf α).1, (hf α).2.1⟩, hφ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hu0 : u ≠ 0 := fun h => by
      rw [h, zero_pow (by have := α.2; omega)] at hu
      exact zero_ne_one hu
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hterm : ∀ n : ℤ, f α (n / p) • (u * e) ^ (2 * (β : ℤ) * n + ((α : ℕ) : ℤ)) =
        (u * e) ^ (α : ℕ) * g α ((n : ℝ) / p) := fun n => by
      have h1 : (u * e) ^ (2 * (β : ℤ)) = Complex.exp (c / p * Complex.I) := by
        rw [show (2 * (β : ℤ)) = ((2 * β : ℕ) : ℤ) by push_cast; ring, zpow_natCast, mul_pow, hu,
          one_mul, he, ← Complex.exp_nat_mul]
        congr 1
        rw [hc]
        push_cast
        ring
      rw [zpow_add₀ (mul_ne_zero hu0 he0), zpow_natCast, zpow_mul, h1, ← Complex.exp_int_mul,
        Complex.real_smul, hg]
      push_cast
      ring_nf
    simp_rw [hterm]
    rw [← mul_finsum, mul_pow, mul_assoc, mul_smul_comm, mul_smul_comm]
  have hint : ∀ α, ∫ x : ℝ, (f α x : ℂ) * Complex.exp (2 * Real.pi * β * θ * x * Complex.I) =
      ∫ x, g α x := fun α => by
    simp only [hg, hc]
    push_cast
    rfl
  have hexp : ∀ k : ℕ, ‖e ^ k‖ = 1 ∧ ‖e ^ k - 1‖ ≤ |Real.pi * θ * k| / p := fun k => by
    have h : e ^ k = Complex.exp (Complex.I * ((Real.pi * θ * k / p : ℝ) : ℂ)) := by
      rw [he, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine ⟨by rw [h, mul_comm, Complex.norm_exp_ofReal_mul_I], ?_⟩
    rw [h]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  have hnu : ∀ α : Fin (2 * β), ‖u ^ (α : ℕ)‖ = 1 := fun α => by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hu (by have := α.2; omega), one_pow]
  simp only [hint]
  rw [hval, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [← mul_sub, norm_mul, hnu, one_mul]
  set H : ℂ := (1 / (p : ℝ)) • ∑ᶠ n : ℤ, g α ((n : ℝ) / p)
  calc ‖e ^ (α : ℕ) * H - ∫ x, g α x‖
      = ‖(e ^ (α : ℕ) - 1) * (∫ x, g α x) + e ^ (α : ℕ) * (H - ∫ x, g α x)‖ := by ring_nf
    _ ≤ |Real.pi * θ * (α : ℕ)| / p * ‖∫ x, g α x‖ + 1 * (2 * (R + 1 : ℕ) * M / p) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hexp α).2 (norm_nonneg _)
        · rw [norm_mul, (hexp α).1]
          exact mul_le_mul_of_nonneg_left (hrate α) zero_le_one
    _ = (|Real.pi * θ * (α : ℕ)| * ‖∫ x, g α x‖ + 2 * (R + 1 : ℕ) * M) / p := by ring

end Checks.CyclicExpansion
