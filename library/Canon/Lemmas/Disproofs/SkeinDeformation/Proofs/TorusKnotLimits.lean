/-
The two limits of the coloured values of the torus knot of type (4, 3).
-/
import Canon.Lemmas.Disproofs.SkeinDeformation.Pentagonal
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Gaussian

/-!
# The limits of the torus knot and the pentagonal numbers

For `‖A‖ < 1` the normalised coloured values of the torus knot of type `(4, 3)` tend to one limit
along the even and to another along the odd colours. Up to a common factor the sum and the
difference of the two limits are Euler's products `∏ (1 - (∓ A ^ 2) ^ n)`, so the limits differ by
more than a sign.

## Main results

* `Disproofs.apply_one_ne_of_hasExpansion`
-/

open Filter Topology ConjectureProofs.DAHA Skein Skein.QuantumTorus

noncomputable section

namespace Disproofs

variable (A : ℂˣ) {ε : ℂ}

/-- A power of `ε A ^ 2` at a pentagonal number. -/
theorem mul_sq_pow_pentagonal (hε : ε ^ 2 = 1) {k : ℤ} {N : ℕ} (h : (pentagonal k) % 2 = N % 2) :
    (ε * (A : ℂ) ^ 2) ^ pentagonal k = ε ^ N * ((A ^ (k * (3 * k - 1)) : ℂˣ) : ℂ) := by
  have he : ∀ a : ℕ, ε ^ a = ε ^ (a % 2) := fun a => by
    conv_lhs => rw [← Nat.mod_add_div a 2, pow_add, pow_mul, hε, one_pow, mul_one]
  rw [mul_pow, ← two_mul_natCast_pentagonal, he, h, ← he, ← pow_mul,
    show (2 : ℤ) * (pentagonal k : ℤ) = ((2 * pentagonal k : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, Units.val_pow_eq_pow_val]

/-- The value of the torus knot itself, by two Gaussian sums. -/
theorem torusKnotValue_one_one (n : ℕ) :
    ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹ *
        (((A ^ (2 : ℤ) : ℂˣ) : ℂ) * gaussianSum A 14 n -
          ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) * gaussianSum A (-2) n) = torusKnotValue A 1 1 n := by
  have h := torusKnotValue_e A 0 0 n
  rw [neg_zero, show e A detForm ((0 : ℤ), (0 : ℤ)) = (1 : QuantumTorus ℂ A detForm) from e_zero]
    at h
  rw [h]
  norm_num

/-- The sum of two consecutive values, by the first pentagonal numbers. -/
theorem sub_torusKnotValue (hd : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0) (hε : ε ^ 2 = 1) (n : ℕ) :
    (A : ℂ) ^ 2 * ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) *
        ((-ε) ^ n * (torusKnotValue A 1 1 (n + 1) - ε * torusKnotValue A 1 1 n)) =
      (ε * (A : ℂ) ^ 2) ^ pentagonal (-(2 * n + 1 : ℕ)) -
        (ε * (A : ℂ) ^ 2) ^ pentagonal (2 * n + 1 : ℕ) -
        ∑ k ∈ Finset.range (2 * n + 1), (-1) ^ k * ((ε * (A : ℂ) ^ 2) ^ pentagonal (-k) -
          (ε * (A : ℂ) ^ 2) ^ pentagonal (k + 1)) := by
  set d := (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hd'
  set y := ε * (A : ℂ) ^ 2 with hy
  induction n with
  | zero =>
    rw [← torusKnotValue_one_one, ← torusKnotValue_one_one, ← hd']
    have g0 : ∀ b : ℤ, gaussianSum A b 0 = 0 := fun b => by simp [gaussianSum]
    have g1 : ∀ b : ℤ, gaussianSum A b (0 + 1) = 1 := fun b => by simp [gaussianSum]
    have p1 : pentagonal (-(2 * 0 + 1 : ℕ)) = 2 := by decide
    have p2 : pentagonal (2 * 0 + 1 : ℕ) = 1 := by decide
    have p3 : pentagonal (-(0 : ℕ)) = 0 := by decide
    have p4 : pentagonal ((0 : ℕ) + 1) = 1 := by decide
    have e2 : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) = d := by
      rw [hd', zpow_neg, ← inv_zpow]; rfl
    rw [g0, g0, g1, g1, p1, p2, mul_zero, mul_zero, sub_zero, mul_zero, mul_zero, sub_zero,
      pow_zero, one_mul, mul_one, mul_one, e2, inv_mul_cancel₀ hd, mul_one, Finset.sum_range_one,
      pow_zero, one_mul, p3, p4, pow_zero, pow_one, hy, hd']
    have h := A.mul_inv
    linear_combination (-((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1)) * h - (A : ℂ) ^ 4 * hε
  | succ n ih =>
    set N : ℕ := n + 1 with hN
    have hstep : d * (torusKnotValue A 1 1 (n + 2) - torusKnotValue A 1 1 n) =
        ((A ^ (2 : ℤ) : ℂˣ) : ℂ) * (gaussianSum A 14 (n + 2) - gaussianSum A 14 n) -
          ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) * (gaussianSum A (-2) (n + 2) - gaussianSum A (-2) n) := by
      rw [← torusKnotValue_one_one, ← torusKnotValue_one_one, ← hd']
      field_simp
      ring
    have hpar : ∀ k : ℤ, k = -(2 * (N : ℤ) + 1) ∨ k = 2 * (N : ℤ) - 1 ∨ k = 2 * (N : ℤ) ∨
        k = -(2 * (N : ℤ)) → pentagonal k % 2 = N % 2 := fun k hk => by
      have h := two_mul_natCast_pentagonal k
      rcases hk with rfl | rfl | rfl | rfl
      · have : (pentagonal (-(2 * (N : ℤ) + 1)) : ℤ) = 6 * (N * N) + 7 * N + 2 := by linarith
        omega
      · have : (pentagonal (2 * (N : ℤ) - 1) : ℤ) = 6 * (N * N) - 7 * N + 2 := by linarith
        omega
      · have : (pentagonal (2 * (N : ℤ)) : ℤ) = 6 * (N * N) - N := by linarith
        omega
      · have : (pentagonal (-(2 * (N : ℤ))) : ℤ) = 6 * (N * N) + N := by linarith
        omega
    have hA2 : (A : ℂ) ^ 2 = ((A ^ (2 : ℤ) : ℂˣ) : ℂ) := by
      rw [← Units.val_pow_eq_pow_val]; rfl
    have hsum : (A : ℂ) ^ 2 * d * (torusKnotValue A 1 1 (n + 2) - torusKnotValue A 1 1 n) *
        (-ε) ^ N = y ^ pentagonal (-(2 * (N : ℤ) + 1)) + y ^ pentagonal (2 * (N : ℤ) - 1) -
          y ^ pentagonal (2 * (N : ℤ)) - y ^ pentagonal (-(2 * (N : ℤ))) := by
      rw [mul_assoc ((A : ℂ) ^ 2), hstep, gaussianSum_add_two, gaussianSum_add_two,
        mul_sq_pow_pentagonal A hε (hpar _ (Or.inl rfl)),
        mul_sq_pow_pentagonal A hε (hpar _ (Or.inr (Or.inl rfl))),
        mul_sq_pow_pentagonal A hε (hpar _ (Or.inr (Or.inr (Or.inl rfl)))),
        mul_sq_pow_pentagonal A hε (hpar _ (Or.inr (Or.inr (Or.inr rfl))))]
      have key : ∀ c k b : ℤ, 2 + c + b = k * (3 * k - 1) →
          (A : ℂ) ^ 2 * (((A ^ c : ℂˣ) : ℂ) * (((-1) ^ ((n : ℤ) + 1) * A ^ b : ℂˣ) : ℂ)) *
            (-ε) ^ N = ε ^ N * ((A ^ (k * (3 * k - 1)) : ℂˣ) : ℂ) := fun c k b h => by
        have e1 : (((-1) ^ ((n : ℤ) + 1) : ℂˣ) : ℂ) = (-1) ^ N := by
          rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]; simp [hN]
        have e2 : ((-1 : ℂ)) ^ N * (-ε) ^ N = ε ^ N := by rw [← mul_pow]; simp
        rw [← h, Units.val_mul, e1, ← e2, zpow_add, zpow_add A 2 c, Units.val_mul, Units.val_mul,
          ← hA2]
        ring
      have k1 := key 2 (-(2 * (N : ℤ) + 1)) (12 * ((n : ℤ) + 1) ^ 2 + 14 * ((n : ℤ) + 1))
        (by simp only [hN]; push_cast; ring)
      have k2 := key 2 (2 * (N : ℤ) - 1) (12 * ((n : ℤ) + 1) ^ 2 - 14 * ((n : ℤ) + 1))
        (by simp only [hN]; push_cast; ring)
      have k3 := key (-2) (2 * (N : ℤ)) (12 * ((n : ℤ) + 1) ^ 2 + -2 * ((n : ℤ) + 1))
        (by simp only [hN]; push_cast; ring)
      have k4 := key (-2) (-(2 * (N : ℤ))) (12 * ((n : ℤ) + 1) ^ 2 - -2 * ((n : ℤ) + 1))
        (by simp only [hN]; push_cast; ring)
      linear_combination k1 + k2 - k3 - k4
    have hsucc : (-ε) ^ N * (torusKnotValue A 1 1 (N + 1) - ε * torusKnotValue A 1 1 N) =
        (-ε) ^ n * (torusKnotValue A 1 1 (n + 1) - ε * torusKnotValue A 1 1 n) +
          (torusKnotValue A 1 1 (n + 2) - torusKnotValue A 1 1 n) * (-ε) ^ N := by
      rw [hN, pow_succ]
      linear_combination (-ε) ^ n * (torusKnotValue A 1 1 (n + 1)) * hε
    rw [hsucc, mul_add, ih, ← mul_assoc ((A : ℂ) ^ 2 * d), hsum,
      show 2 * N + 1 = 2 * n + 1 + 1 + 1 by omega, Finset.sum_range_succ _ (2 * n + 1 + 1),
      Finset.sum_range_succ _ (2 * n + 1)]
    have o1 : (-1 : ℂ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    have o2 : (-1 : ℂ) ^ (2 * n + 1 + 1) = 1 := Even.neg_one_pow ⟨n + 1, by ring⟩
    rw [o1, o2]
    have c1 : ((2 * n + 1 + 1 + 1 : ℕ) : ℤ) = 2 * (N : ℤ) + 1 := by push_cast [hN]; ring
    have c2 : ((2 * n + 1 : ℕ) : ℤ) = 2 * (N : ℤ) - 1 := by push_cast [hN]; ring
    have c3 : ((2 * n + 1 + 1 : ℕ) : ℤ) = 2 * (N : ℤ) := by push_cast [hN]; ring
    rw [c1, c2, c3, sub_add_cancel]
    ring

/-- **The two limits** of the torus knot differ by more than a sign. -/
theorem apply_one_ne_of_hasExpansion (hA : ‖(A : ℂ)‖ < 1) {H : ZMod 2 → ℂˣ → ℂ}
    (hH : HasExpansion A (torusKnotValue A 1 1) H) (m : ℤ) (z z' : ℂˣ) :
    H 1 z ≠ (-1) ^ m * H 0 z' := by
  intro heq
  have hnorm : ‖((-1 : ℂ)) ^ m‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
  have hε : (((-1 : ℂ)) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, zpow_comm]; norm_num
  obtain ⟨G, hG⟩ := exists_hasExpansion_torusKnotValue A hA 0 0
  rw [pow_zero] at hG
  rw [hH.unique hA hG 1 z, hH.unique hA hG 0 z'] at heq
  set ε : ℂ := (-1) ^ m
  have hd : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => by
    have h1 : (A : ℂ) ^ 4 = 1 := by
      have := A.mul_inv
      linear_combination (A : ℂ) ^ 2 * h + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * this
    have h2 := congrArg norm h1
    rw [norm_pow, norm_one] at h2
    exact (pow_lt_one₀ (norm_nonneg _) hA four_ne_zero).ne h2
  have hpar : ∀ n : ℕ, G (n + 1 : ℕ) = ε * G n := fun n => by
    rw [Nat.cast_add, Nat.cast_one]
    generalize (n : ZMod 2) = π
    fin_cases π
    · exact heq
    · show G 0 = ε * G 1
      rw [heq, ← mul_assoc, ← sq, hε, one_mul]
  have hlim : Tendsto (fun n => torusKnotValue A 1 1 n - G n) atTop (𝓝 0) := by
    simpa using hG.2 1
  have hzero : Tendsto (fun n => (-ε) ^ n *
      (torusKnotValue A 1 1 (n + 1) - ε * torusKnotValue A 1 1 n)) atTop (𝓝 0) := by
    have h1 := ((hlim.comp (tendsto_add_atTop_nat 1)).sub (hlim.const_mul ε)).norm
    rw [mul_zero, sub_zero, norm_zero] at h1
    refine squeeze_zero_norm (fun n => le_of_eq ?_) h1
    rw [norm_mul, norm_pow, norm_neg, hnorm, one_pow, one_mul, Function.comp_apply, hpar]
    congr 1
    ring
  have hy : ‖ε * (A : ℂ) ^ 2‖ < 1 := by
    rw [norm_mul, hnorm, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hA two_ne_zero
  set y := ε * (A : ℂ) ^ 2
  have hpow : ∀ f : ℕ → ℤ, (∀ n : ℕ, n ≤ pentagonal (f n)) →
      Tendsto (fun n => y ^ pentagonal (f n)) atTop (𝓝 0) := fun f hf =>
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy).comp (tendsto_atTop_mono hf tendsto_id)
  have h1 := hpow (fun n => -(2 * n + 1 : ℕ)) fun n => by
    have := two_mul_natCast_pentagonal_neg (2 * n + 1 : ℕ)
    zify; push_cast at this ⊢; nlinarith
  have h2 := hpow (fun n => (2 * n + 1 : ℕ)) fun n => by
    have := two_mul_natCast_pentagonal (2 * n + 1 : ℕ)
    zify; push_cast at this ⊢; nlinarith
  have h3 := (summable_pentagonal hy).hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n + 1 by omega) tendsto_id)
  have h4 := (h1.sub h2).sub h3
  have h5 := hzero.const_mul ((A : ℂ) ^ 2 * ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))
  simp only [sub_torusKnotValue A hd hε] at h5
  have h6 := tendsto_nhds_unique h5 h4
  rw [mul_zero, sub_zero, zero_sub, zero_eq_neg] at h6
  exact tsum_pentagonal_ne_zero hy h6

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
