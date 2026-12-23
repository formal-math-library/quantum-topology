import Canon.Lemmas.EichlerIntegral.BrieskornGauss.QuadraticSum
import Canon.Lemmas.EichlerIntegral.GaussianLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Partial theta series

A partial theta series is the sum of `sign m P m exp (2πi a (m + b)² τ)` over the integers, for a
periodic `P` and rational `a > 0` and `b`.  It is no modular form, but it has a limit as `τ` goes
down to a rational point.

## Main results

* `EichlerIntegral.exists_tendsto_tsum_mul_exp_sq_add`
-/

open Filter Topology Finset

namespace EichlerIntegral

/-- Exponentials of squares are summable over the integers, also against a bounded factor. -/
theorem summable_mul_exp_neg_sq {F : ℤ → ℂ} {B : ℝ} (hF : ∀ j, ‖F j‖ ≤ B) {t : ℝ} (ht : 0 < t) :
    Summable fun j : ℤ => F j * Complex.exp (-(t : ℂ) * (j : ℂ) ^ 2) := by
  have hs : Summable fun j : ℤ => Real.exp (-(t * (j : ℝ) ^ 2)) :=
    .of_nat_of_neg (by simpa using (summable_exp_neg_sq_and_tsum_le ht).1)
      (by simpa using (summable_exp_neg_sq_and_tsum_le ht).1)
  refine .of_norm_bounded (hs.mul_left B) fun j => ?_
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul (hF j) (Real.exp_le_exp.2 (le_of_eq ?_)) (Real.exp_pos _).le
    ((norm_nonneg _).trans (hF j))
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_re, neg_mul]

/-- A periodic function on the integers is bounded. -/
theorem exists_norm_le_of_int_periodic {F : ℤ → ℂ} {L : ℕ} (hL : 0 < L)
    (hF : Function.Periodic F L) : ∃ B, ∀ j, ‖F j‖ ≤ B := by
  refine ⟨∑ j ∈ range L, ‖F j‖, fun j => ?_⟩
  have h : F j = F ((j % L).toNat : ℤ) := by
    have h0 : 0 ≤ j % L := Int.emod_nonneg _ (by positivity)
    rw [Int.toNat_of_nonneg h0]
    have := (hF.int_mul (j / L)) (j % L)
    rw [← this]
    congr 1
    have := Int.emod_add_mul_ediv j L
    push_cast
    linarith
  rw [h]
  refine single_le_sum (f := fun j : ℕ => ‖F j‖) (fun j _ => norm_nonneg _) (mem_range.2 ?_)
  have := Int.emod_lt_of_pos j (by exact_mod_cast hL : (0 : ℤ) < L)
  omega

/-- **Partial theta series.**  The sum of `sign j F j exp (-t j²)` over the integers has a limit as
`t` tends to `0`, if `F` is periodic. -/
theorem exists_tendsto_tsum_sign_mul_exp_sq {F : ℤ → ℂ} {L : ℕ} (hL : 0 < L)
    (hF : Function.Periodic F L) : ∃ r : ℂ, Tendsto (fun t : ℝ =>
      ∑' j : ℤ, (j.sign : ℂ) * F j * Complex.exp (-(t : ℂ) * (j : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_int_periodic hL hF
  set u : ℕ → ℂ := fun n => F n - F (-n) with hu
  have hper : Function.Periodic u L := fun n => by
    simp only [hu, Nat.cast_add]
    rw [hF, ← hF (-((n : ℤ) + L)), neg_add, neg_add_cancel_right]
  have h0 : ∑ j ∈ range L, u j = 0 := by
    rw [hu, sum_sub_distrib, sum_range_neg_of_periodic hF, sub_self]
  have hs : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ⟨_, (tendsto_tsum_mul_exp_sq hL hper h0 one_pos hs ?_).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg ht.le, one_mul]
    exact ⟨ht, le_rfl⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set g : ℤ → ℂ := fun j => (j.sign : ℂ) * F j * Complex.exp (-(t : ℂ) * (j : ℂ) ^ 2) with hg
    have hsum : Summable g := summable_mul_exp_neg_sq (B := B) (fun j => by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hB j)
      rcases j.sign_trichotomy with h | h | h <;> simp [h]) ht
    have h1 : Summable fun n : ℕ => g n := hsum.comp_injective Nat.cast_injective
    have h2 : Summable fun n : ℕ => g (-n) :=
      hsum.comp_injective (neg_injective.comp Nat.cast_injective)
    rw [Summable.tsum_of_nat_of_neg h1 h2, ← h1.tsum_add h2, show g 0 = 0 by simp [hg], sub_zero]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hu, hg]
    · simp [hu, hg, Int.sign_eq_one_of_pos (by exact_mod_cast hn : (0 : ℤ) < n)]
      ring

/-- Finitely many summands do not change whether a sum has a limit. -/
theorem exists_tendsto_tsum_of_eq_of_notMem {f g : ℝ → ℤ → ℂ} (S : Finset ℤ)
    (h : ∀ t, ∀ m ∉ S, f t m = g t m) (hs : ∀ t, 0 < t → Summable (g t))
    (hd : ∀ m ∈ S, ∃ r, Tendsto (fun t => f t m - g t m) (𝓝[>] 0) (𝓝 r))
    (hg : ∃ r, Tendsto (fun t => ∑' m, g t m) (𝓝[>] 0) (𝓝 r)) :
    ∃ r, Tendsto (fun t => ∑' m, f t m) (𝓝[>] 0) (𝓝 r) := by
  choose! d hd using hd
  obtain ⟨r, hr⟩ := hg
  refine ⟨r + ∑ m ∈ S, d m, (hr.add (tendsto_finsetSum S hd)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h1 : HasSum (fun m => f t m - g t m) (∑ m ∈ S, (f t m - g t m)) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by rw [h t m hm, sub_self]
  rw [← ((hs t ht).hasSum.add h1).tsum_eq]
  exact tsum_congr fun m => by rw [add_sub_cancel]

/-- **Partial theta series at a rational point.**  Let `c m = sign m P m` for all but finitely many
`m`, with `P` periodic.  Then `∑ c m exp (2πi a (m + b)² τ)` has a limit as `τ` goes down to the
rational point `x`. -/
theorem exists_tendsto_tsum_mul_exp_sq_add {c P : ℤ → ℂ} {L : ℕ} (hL : 0 < L)
    (hP : Function.Periodic P L) (S : Finset ℤ) (hc : ∀ m ∉ S, c m = m.sign * P m) {a : ℚ}
    (ha : 0 < a) (b x : ℚ) : ∃ r : ℂ, Tendsto (fun t : ℝ => ∑' m : ℤ, c m *
      Complex.exp (2 * Real.pi * Complex.I * ((a * (m + b) ^ 2 : ℚ) : ℂ) * (x + t * Complex.I)))
        (𝓝[>] 0) (𝓝 r) := by
  -- the phase of the rational point is periodic
  set N : ℕ := (a * x).den * (2 * a * b * x).den with hN
  set F : ℤ → ℂ := fun m =>
    P m * Complex.exp (2 * Real.pi * Complex.I * ((a * (m + b) ^ 2 * x : ℚ) : ℂ)) with hF
  have hN0 : 0 < N := Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
  have hFper : Function.Periodic F (L * N : ℕ) := fun m => by
    simp only [hF]
    congr 1
    · rw [Nat.cast_mul, mul_comm]
      exact hP.int_mul N m
    · rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨L * (a * x).num * (2 * a * b * x).den * (2 * m + (L * N : ℕ)) +
        L * (2 * a * b * x).num * (a * x).den, ?_⟩
      have h1 := Rat.mul_den_eq_num (a * x)
      have h2 := Rat.mul_den_eq_num (2 * a * b * x)
      have key : a * (((m + (L * N : ℕ) : ℤ) : ℚ) + b) ^ 2 * x = a * (m + b) ^ 2 * x +
          ((L * (a * x).num * (2 * a * b * x).den * (2 * m + (L * N : ℕ)) +
            L * (2 * a * b * x).num * (a * x).den : ℤ) : ℚ) := by
        push_cast
        rw [← h1, ← h2, hN]
        push_cast
        ring
      rw [key]
      push_cast
      ring
  -- the square of `m + b` is that of an integer over the square of the denominator of `b`
  set D : ℕ := b.den with hD
  set p : ℤ := b.num with hp
  have hD0 : 0 < D := b.den_pos
  have hDz : (D : ℤ) ≠ 0 := by exact_mod_cast hD0.ne'
  set G : ℤ → ℂ := fun j => if (D : ℤ) ∣ j - p then F ((j - p) / D) else 0 with hG
  have hGper : Function.Periodic G (D * (L * N) : ℕ) := fun j => by
    have h : j + ((D * (L * N) : ℕ) : ℤ) - p = j - p + D * (L * N : ℕ) := by push_cast; ring
    simp only [hG, h, dvd_add_left (dvd_mul_right (D : ℤ) _), Int.add_mul_ediv_left _ _ hDz,
      hFper _]
  obtain ⟨r, hr⟩ := exists_tendsto_tsum_sign_mul_exp_sq (by positivity) hGper
  set κ : ℝ := 2 * Real.pi * a / D ^ 2 with hκ
  have hκ0 : 0 < κ := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hscale : Tendsto (fun t : ℝ => κ * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul κ).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hκ0 ht⟩
  set g : ℝ → ℤ → ℂ := fun t m => ((D * m + p).sign : ℂ) * F m *
    Complex.exp (-((κ * t : ℝ) : ℂ) * ((D * m + p : ℤ) : ℂ) ^ 2) with hg
  have hinj : Function.Injective fun m : ℤ => D * m + p := fun m m' h => by
    simpa [hD0.ne'] using h
  have hGg : ∀ t m, g t m = ((D * m + p).sign : ℂ) * G (D * m + p) *
      Complex.exp (-((κ * t : ℝ) : ℂ) * ((D * m + p : ℤ) : ℂ) ^ 2) := fun t m => by
    simp only [hg, hG, add_sub_cancel_right, dvd_mul_right, if_true,
      Int.mul_ediv_cancel_left _ hDz]
  refine exists_tendsto_tsum_of_eq_of_notMem (g := g) (S ∪ Finset.Icc (-|p|) |p|) ?_ ?_ ?_ ?_
  · intro t m hm
    simp only [Finset.mem_union, Finset.mem_Icc, not_or, not_and_or, not_le] at hm
    have hsign : (D * m + p).sign = m.sign := by
      have hD1 : (1 : ℤ) ≤ D := by exact_mod_cast hD0
      rcases hm.2 with h | h
      · have hm0 : m < 0 := by linarith [abs_nonneg p]
        rw [Int.sign_eq_neg_one_of_neg hm0, Int.sign_eq_neg_one_of_neg]
        nlinarith [le_abs_self p]
      · have hm0 : 0 < m := by linarith [abs_nonneg p]
        rw [Int.sign_eq_one_of_pos hm0, Int.sign_eq_one_of_pos]
        nlinarith [neg_abs_le p]
    have hb : (b : ℂ) = p / D := Rat.cast_def b
    have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD0.ne'
    rw [hc m hm.1, hg]
    simp only [hsign, hF, mul_assoc, ← Complex.exp_add]
    congr 3
    simp only [hκ]
    push_cast
    rw [hb]
    field_simp
    linear_combination ((D * m + p) ^ 2 * t : ℂ) * Complex.I_sq
  · intro t ht
    obtain ⟨B, hB⟩ := exists_norm_le_of_int_periodic (by positivity) hFper
    refine ((summable_mul_exp_neg_sq (F := fun j => (j.sign : ℂ) * G j) (B := B) (fun j => ?_)
      (mul_pos hκ0 ht)).comp_injective hinj).congr fun m => (hGg t m).symm
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · rcases j.sign_trichotomy with h | h | h <;> simp [h]
    · simp only [hG]
      split_ifs
      · exact hB _
      · simpa using (norm_nonneg _).trans (hB 0)
  · intro m _
    refine ⟨_, (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds⟩
    simp only [hg]
    fun_prop
  · refine ⟨r, (hr.comp hscale).congr fun t => ?_⟩
    simp only [Function.comp_apply, hGg]
    symm
    refine hinj.tsum_eq (f := fun j : ℤ => (j.sign : ℂ) * G j *
      Complex.exp (-((κ * t : ℝ) : ℂ) * (j : ℂ) ^ 2)) fun j hj => ?_
    by_contra h
    refine hj ?_
    have : ¬ (D : ℤ) ∣ j - p := fun ⟨q, hq⟩ => h ⟨q, by simp only; omega⟩
    simp [hG, this]

end EichlerIntegral
