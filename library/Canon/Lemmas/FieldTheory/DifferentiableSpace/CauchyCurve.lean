/-
A smooth curve whose derivative is the limit of a Mackey Cauchy sequence.
-/
import Canon.Lemmas.FieldTheory.SmoothBilinear

/-!
# Completeness and derivatives of smooth curves

In a real vector space with linear forms a curve is smooth when the forms are smooth on it.  Its
derivative need not lie in the space.  Here a smooth curve is built from a Mackey Cauchy sequence so
that its derivative is the limit of the sequence.  So when smooth curves have derivatives in the
space, it is convenient.

## Main results

* `ConvenientCurves.contDiff_tsum_tail`: the sum of `t χ (2 ^ n t)`, with rapidly decreasing
  coefficients, is smooth.
* `ConvenientCurves.exists_curve_of_cauchy`: **a smooth curve whose derivative is the limit of a
  Mackey Cauchy sequence**.
* `ConvenientCurves.isConvenientOn_iff_exists_deriv`: **a space is convenient exactly when its
  smooth curves have derivatives in it**.
-/

open Filter Topology Set Finset
open scoped ContDiff

namespace ConvenientCurves

/-- A smooth function that is one near zero and vanishes outside the unit interval. -/
noncomputable def plateau : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem plateau_eq_zero {n : ℕ} {s : ℝ} (h : ⌈|s|⁻¹⌉₊ ≤ n) : s * plateau (2 ^ n * s) = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [plateau.zero_of_le_dist, mul_zero]
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity)]
    have h1 : |s|⁻¹ ≤ 2 ^ n :=
      (Nat.ceil_le.1 h).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
    exact (inv_le_iff_one_le_mul₀ (abs_pos.2 hs)).1 h1

/-- Functions that are linear on smaller and smaller intervals add up to a smooth function when
their slopes decrease rapidly. -/
theorem contDiff_tsum_tail {r : ℕ → ℝ} {C : ℝ} (hr : ∀ n, |r n| ≤ C * SpecialCurve.size n) :
    ContDiff ℝ ∞ fun s : ℝ => ∑' n, s * plateau (2 ^ n * s) * r n := by
  let g (s : ℝ) : ℝ := s * plateau s
  have hg : ContDiff ℝ ∞ g := contDiff_id.mul plateau.contDiff
  have hgc : HasCompactSupport g := plateau.hasCompactSupport.mul_left
  have hB (l : ℕ) : ∃ K : ℝ, ∀ t, ‖iteratedDeriv l g t‖ ≤ K := by
    obtain ⟨K, hK⟩ := (hgc.iteratedFDeriv (𝕜 := ℝ) l).exists_bound_of_continuous
      (hg.continuous_iteratedFDeriv (m := l) (by exact_mod_cast le_top))
    exact ⟨K, fun t => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hK t⟩
  choose K hK using hB
  have hK0 (l) : 0 ≤ K l := (norm_nonneg _).trans (hK l 0)
  have e (n : ℕ) : (fun s : ℝ => s * plateau (2 ^ n * s) * r n) =
      fun s => (r n * (2 ^ n)⁻¹) * g (2 ^ n * s) := by
    funext s
    simp only [g]
    field_simp
  have hC : 0 ≤ C := by
    by_contra! h
    exact (abs_nonneg _).not_gt
      ((hr 0).trans_lt (mul_neg_of_neg_of_pos h (SpecialCurve.size_pos 0)))
  refine contDiff_tsum_of_eventually (fun n => ?_) (v := fun l n => C * K l * 2⁻¹ ^ n)
    (fun l _ => (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun l _ => ?_
  · rw [e]
    exact contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop l] with n hn s
    have hgl : ContDiff ℝ l g := hg.of_le (by exact_mod_cast le_top)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, e, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul hgl, norm_mul, norm_mul, norm_mul, norm_inv]
    have h2 : ((2 : ℝ) ^ n) ^ l ≤ (2 ^ (n + 3)) ^ n :=
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hn).trans
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) n)
    calc ‖r n‖ * ‖(2 : ℝ) ^ n‖⁻¹ * (‖((2 : ℝ) ^ n) ^ l‖ * ‖iteratedDeriv l g (2 ^ n * s)‖)
        ≤ C * SpecialCurve.size n * 1 * ((2 ^ (n + 3)) ^ n * K l) := by
          refine mul_le_mul (mul_le_mul (hr n) ?_ (by positivity) ?_) (mul_le_mul ?_ (hK l _)
            (norm_nonneg _) (by positivity)) (by positivity) ?_
          · rw [Real.norm_of_nonneg (by positivity)]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
          · exact mul_nonneg hC (SpecialCurve.size_pos n).le
          · rwa [Real.norm_of_nonneg (by positivity)]
          · exact mul_nonneg (mul_nonneg hC (SpecialCurve.size_pos n).le) zero_le_one
      _ = C * K l * 2⁻¹ ^ n := by
          rw [SpecialCurve.size, inv_pow]
          field_simp

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ} {S : Set V}

/-- **A smooth curve whose derivative is the limit of a Mackey Cauchy sequence.** -/
theorem exists_curve_of_cauchy (h0 : 0 ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hsmul : ∀ (c : ℝ), ∀ x ∈ S, c • x ∈ S)
    (hφadd : ∀ i, ∀ x ∈ S, ∀ y ∈ S, φ i (x + y) = φ i x + φ i y)
    (hφsmul : ∀ i (c : ℝ), ∀ x ∈ S, φ i (c • x) = c * φ i x) {x : ℕ → V} {t : ℕ → ℕ → ℝ} {B : Set V}
    (hx : ∀ j, x j ∈ S) (hB : B ⊆ S) (hBb : IsScalarlyBounded φ B)
    (ht : Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0))
    (hxt : ∀ j k, ∃ b ∈ B, x j - x k = t j k • b) :
    ∃ c : ℝ → V, (∀ s, c s ∈ S) ∧ (∀ i, ContDiff ℝ ∞ fun s => φ i (c s)) ∧
      ∀ i, Tendsto (fun j => φ i (x j)) atTop (𝓝 (deriv (fun s => φ i (c s)) 0)) := by
  have hφ0 (i) : φ i 0 = 0 := by simpa using hφsmul i 0 0 h0
  have hsub {a b : V} (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b]
    exact hadd _ ha _ (hsmul _ _ hb)
  have hφsub (i) {a b : V} (ha : a ∈ S) (hb : b ∈ S) : φ i (a - b) = φ i a - φ i b := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, hφadd i _ ha _ (hsmul _ _ hb), hφsmul i _ _ hb]
    ring
  have hsum (f : ℕ → V) (hf : ∀ n, f n ∈ S) (s : Finset ℕ) : ∑ n ∈ s, f n ∈ S ∧
      ∀ i, φ i (∑ n ∈ s, f n) = ∑ n ∈ s, φ i (f n) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using ⟨h0, hφ0⟩
    | insert a s ha ih =>
      rw [sum_insert ha]
      exact ⟨hadd _ (hf a) _ ih.1, fun i => by rw [hφadd i _ (hf a) _ ih.1, ih.2, sum_insert ha]⟩
  -- a subsequence with rapidly decreasing differences
  have hJ (n : ℕ) : ∃ J, ∀ j ≥ J, ∀ k ≥ J, |t j k| ≤ SpecialCurve.size n := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht _ (SpecialCurve.size_pos n)
    refine ⟨max N.1 N.2, fun j hj k hk => ?_⟩
    simpa [Real.dist_eq] using
      (hN (j, k) ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hk⟩).le
  choose J hJ using hJ
  let m (n : ℕ) : ℕ := n + ∑ k ∈ range (n + 1), J k
  have hm (n) : J n ≤ m n :=
    (single_le_sum (f := J) (fun _ _ => Nat.zero_le _) (self_mem_range_succ n)).trans
      (Nat.le_add_left _ _)
  have hm' (n) : J n ≤ m (n + 1) := (hm n).trans (by
    simp only [m, sum_range_succ _ (n + 1)]
    omega)
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right _ _) tendsto_id
  let z (n : ℕ) : V := x (m (n + 1)) - x (m n)
  have hz (n) : z n ∈ S := hsub (hx _) (hx _)
  have hzφ (i) : ∃ C, ∀ n, |φ i (z n)| ≤ C * SpecialCurve.size n := by
    obtain ⟨C, hC⟩ := hBb i
    refine ⟨|C|, fun n => ?_⟩
    obtain ⟨b, hb, e⟩ := hxt (m (n + 1)) (m n)
    rw [show z n = _ from e, hφsmul i _ _ (hB hb), abs_mul, mul_comm]
    exact mul_le_mul ((hC b hb).trans (le_abs_self C)) (hJ n _ (hm' n) _ (hm n)) (abs_nonneg _)
      (abs_nonneg _)
  -- the curve
  let c (s : ℝ) : V := s • x (m 0) + ∑ n ∈ range ⌈|s|⁻¹⌉₊, (s * plateau (2 ^ n * s)) • z n
  have hcφ (i) (s : ℝ) : φ i (c s) =
      s * φ i (x (m 0)) + ∑' n, s * plateau (2 ^ n * s) * φ i (z n) := by
    have h1 := hsum (fun n => (s * plateau (2 ^ n * s)) • z n) (fun n => hsmul _ _ (hz n))
      (range ⌈|s|⁻¹⌉₊)
    rw [hφadd i _ (hsmul _ _ (hx _)) _ h1.1, h1.2, hφsmul i _ _ (hx _), tsum_eq_sum fun n hn => ?_]
    · exact congrArg _ (sum_congr rfl fun n _ => hφsmul i _ _ (hz n))
    · rw [plateau_eq_zero (by simpa using hn), zero_mul]
  have hcs (i) : ContDiff ℝ ∞ fun s => φ i (c s) := by
    obtain ⟨C, hC⟩ := hzφ i
    simp only [hcφ]
    exact (contDiff_id.mul contDiff_const).add (contDiff_tsum_tail hC)
  refine ⟨c, fun s => hadd _ (hsmul _ _ (hx _)) _ (hsum _ (fun n => hsmul _ _ (hz n)) _).1, hcs,
    fun i => ?_⟩
  -- the slopes of the curve are the values of the subsequence
  have hd := ((hcs i).differentiable (by simp) 0).hasDerivAt
  have hq (n : ℕ) : φ i (c (2⁻¹ ^ (n + 1))) = 2⁻¹ ^ (n + 1) * φ i (x (m (n + 1))) := by
    have h1 (k : ℕ) (hk : k ∈ range (n + 1)) : plateau (2 ^ k * 2⁻¹ ^ (n + 1)) = 1 := by
      refine plateau.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity), inv_pow,
        ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_succ]
      have h2 : (2 : ℝ) ^ k ≤ 2 ^ n :=
        pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      change (2 : ℝ) ^ k ≤ 1 / 2 * (2 ^ n * 2)
      linarith
    have h2 (k : ℕ) (hk : k ∉ range (n + 1)) : plateau (2 ^ k * 2⁻¹ ^ (n + 1)) = 0 := by
      refine plateau.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), inv_pow, ← div_eq_mul_inv]
      change 1 ≤ (2 : ℝ) ^ k / 2 ^ (n + 1)
      rw [one_le_div (by positivity)]
      exact pow_le_pow_right₀ one_le_two (by simpa using hk)
    rw [hcφ, tsum_eq_sum fun k hk => by rw [h2 k hk, mul_zero, zero_mul],
      sum_congr rfl fun k hk => by rw [h1 k hk, mul_one], ← mul_sum, ← mul_add]
    simp only [z, hφsub i (hx _) (hx _)]
    rw [sum_range_sub fun k => φ i (x (m k)), add_sub_cancel]
  have hcau : CauchySeq fun j => φ i (x j) := by
    obtain ⟨C, hC⟩ := hBb i
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    refine squeeze_zero (g := fun p => |t p.1 p.2| * C) (fun _ => dist_nonneg) (fun p => ?_)
      (by simpa using ht.abs.mul_const C)
    obtain ⟨b, hb, e⟩ := hxt p.1 p.2
    rw [Real.dist_eq, ← hφsub i (hx _) (hx _), e, hφsmul i _ _ (hB hb), abs_mul]
    exact mul_le_mul_of_nonneg_left (hC b hb) (abs_nonneg _)
  refine tendsto_nhds_of_cauchySeq_of_subseq hcau (hmt.comp (tendsto_add_atTop_nat 1)) ?_
  have h1 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1), Eventually.of_forall fun n =>
        pow_ne_zero (n + 1) (inv_ne_zero two_ne_zero)⟩
  refine (hd.tendsto_slope_zero.comp h1).congr fun n => ?_
  have h2 : φ i (c 0) = 0 := by simpa using hcφ i 0
  rw [Function.comp_apply, zero_add, hq, h2, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]
  rfl

/-- **Convenient spaces are those whose smooth curves have derivatives**: a subspace with separating
linear forms is Mackey complete exactly when each curve on which the forms are smooth has its
derivatives in the subspace. -/
theorem isConvenientOn_iff_exists_deriv : IsConvenientOn φ S ↔
    (0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ (c : ℝ), ∀ x ∈ S, c • x ∈ S) ∧
      (∀ i, ∀ x ∈ S, ∀ y ∈ S, φ i (x + y) = φ i x + φ i y) ∧
      (∀ i (c : ℝ), ∀ x ∈ S, φ i (c • x) = c * φ i x) ∧ ∀ x ∈ S, (∀ i, φ i x = 0) → x = 0) ∧
    ∀ c : ℝ → V, (∀ s, c s ∈ S) → (∀ i, ContDiff ℝ ∞ fun s => φ i (c s)) →
      ∀ s, ∃ a ∈ S, ∀ i, φ i a = deriv (fun s => φ i (c s)) s := by
  refine ⟨fun h => ⟨⟨h.zero_mem, h.add_mem, h.smul_mem, h.map_add, h.map_smul, h.eq_zero⟩,
    fun c hc hs s => exists_deriv h hc hs s⟩, ?_⟩
  rintro ⟨⟨h0, hadd, hsmul, hφadd, hφsmul, hz⟩, h⟩
  refine ⟨h0, hadd, hsmul, hφadd, hφsmul, hz, fun x t B hx hB hBb ht hxt => ?_⟩
  obtain ⟨c, hc, hs, hcx⟩ := exists_curve_of_cauchy h0 hadd hsmul hφadd hφsmul hx hB hBb ht hxt
  obtain ⟨a, ha, e⟩ := h c hc hs 0
  exact ⟨a, ha, fun i => by rw [e]; exact hcx i⟩

end ConvenientCurves
