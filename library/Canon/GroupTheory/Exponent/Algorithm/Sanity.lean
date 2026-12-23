import Canon.GroupTheory.Exponent.Algorithm

namespace ExponentAlgorithmSanity

/-- `0` kills every abelian group, and `n` kills
`ℤ_n`.
Catalogue: nt-def-an-integer-kills-a-group. -/
theorem kills_test (G : Type*) [AddCommGroup G] (n : ℕ) :
    (0 : ℤ) ∈ Module.annihilator ℤ G ∧ (n : ℤ) ∈ Module.annihilator ℤ (ZMod n) := by
  refine ⟨Module.mem_annihilator.2 fun a => zero_smul ℤ a, Module.mem_annihilator.2 fun a => ?_⟩
  rw [zsmul_eq_mul]
  simp

/-- Non-instance of `nt-def-an-integer-kills-a-group`: `1` does not kill `ℤ_2`, since
`1 • 1 = 1 ≠ 0` there.
Catalogue: nt-def-an-integer-kills-a-group. -/
theorem one_notMem_annihilator_zmod_two : (1 : ℤ) ∉ Module.annihilator ℤ (ZMod 2) := by
  rw [Module.mem_annihilator]
  intro h
  have := h 1
  revert this
  decide

/-- The exponent of `ℤ` is `0`, the exponent of `ℤ_n` is
`n`, and the exponent of `Z*_15` is `4`.
Catalogue: nt-def-exponent-of-a-group. -/
theorem exponent_test :
    AddMonoid.exponent ℤ = 0 ∧ (∀ n : ℕ, AddMonoid.exponent (ZMod n) = n) ∧
      Monoid.exponent (ZMod 15)ˣ = 4 := by
  refine ⟨AddMonoid.exponent_eq_zero_iff_forall.2 fun n hn => ⟨1, ?_⟩, ZMod.exponent, ?_⟩
  · simp only [nsmul_eq_mul, mul_one]
    exact_mod_cast hn.ne'
  · have h4 : Monoid.exponent (ZMod 15)ˣ ∣ 2 ^ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
    have h2 : ¬ Monoid.exponent (ZMod 15)ˣ ∣ 2 := fun h => by
      have := Monoid.exponent_dvd_iff_forall_pow_eq_one.1 h
      revert this
      decide
    obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h4
    interval_cases i <;> simp_all

/-- Degenerate case of `nt-def-exponent-of-a-group`: the trivial group has exponent `1`
(Shoup: `K_G = ℤ = 1ℤ`).
Catalogue: nt-def-exponent-of-a-group. -/
theorem exponent_punit : AddMonoid.exponent PUnit = 1 :=
  AddMonoid.exp_eq_one_of_subsingleton

/-- Characterisation (success through `β`): on `n = 21`, `f = 6` and the unit `α = 2`,
`β = 2^3 = 8 ≡ (−1, 1) mod (3, 7)`, so `gcd(8 + 1, 21) = 3` is output.
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
theorem splitThreeModFourStep_21_two : Nat.splitThreeModFourStep 21 6 2 = some 3 := by
  have hdiv : Nat.divMaxPow 6 2 = 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.divMaxPow_base_mul two_ne_zero, Nat.divMaxPow,
      Nat.maxPowDvdDiv_of_not_dvd (by norm_num)]
  simp only [Nat.splitThreeModFourStep, hdiv]
  decide

/-- Characterisation (non-unit draw): on `n = 21`, `f = 6` and `α = 3`, `gcd(3, 21) = 3` is output
before `β` is formed.
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
theorem splitThreeModFourStep_21_three : Nat.splitThreeModFourStep 21 6 3 = some 3 := by
  have hdiv : Nat.divMaxPow 6 2 = 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.divMaxPow_base_mul two_ne_zero, Nat.divMaxPow,
      Nat.maxPowDvdDiv_of_not_dvd (by norm_num)]
  simp only [Nat.splitThreeModFourStep, hdiv]
  decide

/-- Non-instance: on `n = 21`, `f = 6` and `α = −1`, `β = −1` and `gcd(rep(β) + 1, 21) = 21` is the
trivial divisor `n`, so the run fails.
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
theorem splitThreeModFourStep_21_neg_one : Nat.splitThreeModFourStep 21 6 (-1) = none := by
  have hdiv : Nat.divMaxPow 6 2 = 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.divMaxPow_base_mul two_ne_zero, Nat.divMaxPow,
      Nat.maxPowDvdDiv_of_not_dvd (by norm_num)]
  simp only [Nat.splitThreeModFourStep, hdiv]
  decide

/-- Characterisation: the splitting algorithm never outputs the trivial divisor `n` itself, for
every `n > 1` and every `f`.
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
theorem some_self_notMem_support_splitThreeModFour (n f : ℕ) [NeZero n] (hn : 1 < n) :
    some n ∉ (Nat.splitThreeModFour n f hn).support := by
  rw [Nat.splitThreeModFour, PMF.support_map, PMF.support_uniformOfFinset]
  rintro ⟨α, hα, he⟩
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα
  simp only [Nat.splitThreeModFourStep] at he
  split_ifs at he with h1 h2
  · have hg : Nat.gcd α.val n = n := Option.some.inj he
    have hd : n ∣ α.val := by
      have := Nat.gcd_dvd_left α.val n
      rwa [hg] at this
    have hlt := ZMod.val_lt α
    have h0 : α.val = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    exact hα ((ZMod.val_eq_zero α).1 h0)
  · exact h2.2 (Option.some.inj he)

/-- Test (computation): on `n = 21`, `f = 6` the possible outputs are exactly the two prime
factors `3`, `7` and ⸢failure⸣.
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
theorem support_splitThreeModFour_21 :
    (Nat.splitThreeModFour 21 6 (by norm_num)).support = {some 3, some 7, none} := by
  rw [Nat.splitThreeModFour, PMF.support_map, PMF.support_uniformOfFinset, ← Finset.coe_image]
  have hdiv : Nat.divMaxPow 6 2 = 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.divMaxPow_base_mul two_ne_zero, Nat.divMaxPow,
      Nat.maxPowDvdDiv_of_not_dvd (by norm_num)]
  have h : ((Finset.univ : Finset (ZMod 21)).filter (· ≠ 0)).image
      (Nat.splitThreeModFourStep 21 6) = {some 3, some 7, none} := by
    unfold Nat.splitThreeModFourStep
    simp only [hdiv]
    decide
  rw [h]
  simp

/-- Degenerate case `f = 0`: the odd part of `0` is `Nat.divMaxPow 0 2 = 0`, so `β = α^0 = 1` and
`gcd(1 + 1, 21) = 1`; on `n = 21` and the unit `α = 2` the run fails, where `f = 6` outputs `3`
(`splitThreeModFourStep_21_two`).
Catalogue: nt-con-probabilistic-splitting-algorithm-for-n-pq-with-p-q-3-mod-4. -/
theorem splitThreeModFourStep_21_zero : Nat.splitThreeModFourStep 21 0 2 = none := by
  have h : Nat.divMaxPow 0 2 = 0 := by simp [Nat.divMaxPow, Nat.maxPowDvdDiv]
  simp only [Nat.splitThreeModFourStep, h]
  decide

/-- Characterisation (even case): an even `n` is split off as `2`, whatever the probabilistic
splitter.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
theorem splitComposite_ten (gen : ℕ → ℕ → PMF (Option ℕ)) (f : ℕ) :
    Nat.splitComposite gen f 10 = PMF.pure (some 2) := by
  simp [Nat.splitComposite]

open Classical in
/-- Characterisation (perfect power): `27 = 3^3` is split off as its base `3`.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
theorem splitComposite_twentySeven (gen : ℕ → ℕ → PMF (Option ℕ)) (f : ℕ) :
    Nat.splitComposite gen f 27 = PMF.pure (some 3) := by
  have hex : ∃ a, 2 ≤ a ∧ ∃ b, 2 ≤ b ∧ a ^ b = 27 := ⟨3, Nat.le_succ 2, 3, Nat.le_succ 2, rfl⟩
  rw [Nat.splitComposite, if_neg (by norm_num), dif_pos hex]
  congr 2
  rw [Nat.find_eq_iff]
  refine ⟨⟨Nat.le_succ 2, 3, Nat.le_succ 2, rfl⟩, fun a ha ⟨h2, b, hb, hab⟩ => ?_⟩
  interval_cases a
  have : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
  omega

/-- Characterisation (general case): `21` is odd and not a perfect power, so it is passed to the
probabilistic splitter with the same `f`.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
theorem splitComposite_twentyOne (gen : ℕ → ℕ → PMF (Option ℕ)) (f : ℕ) :
    Nat.splitComposite gen f 21 = gen 21 f := by
  have hne : ¬ ∃ a, 2 ≤ a ∧ ∃ b, 2 ≤ b ∧ a ^ b = 21 := by
    rintro ⟨a, ha, b, hb, hab⟩
    have h2 : a ^ 2 ∣ 21 := hab ▸ pow_dvd_pow a hb
    have h4 : a ≤ 4 := by nlinarith [Nat.le_of_dvd (by norm_num) h2]
    interval_cases a <;> norm_num at h2
  rw [Nat.splitComposite, if_neg (by norm_num), dif_neg hne]

/-- Degenerate case: on `n = 1` the reduction halts with the empty factorization.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
theorem factorBySplitting_one (test : ℕ → PMF Bool) (gen : ℕ → ℕ → PMF (Option ℕ)) (f : ℕ) :
    Nat.factorBySplitting test gen f 1 = PMF.pure (some 0) := by
  rw [Nat.factorBySplitting]
  simp

/-- Test (computation): with an exact primality test, the reduction factors `6` as `{2, 3}`
with probability one, whatever the splitter of the general case.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
theorem factorBySplitting_six (gen : ℕ → ℕ → PMF (Option ℕ)) (f : ℕ) :
    Nat.factorBySplitting (fun m => PMF.pure (decide (Nat.Prime m))) gen f 6 =
      PMF.pure (some {2, 3}) := by
  have h2 : Nat.factorBySplitting (fun m => PMF.pure (decide (Nat.Prime m))) gen f 2 =
      PMF.pure (some {2}) := by
    rw [Nat.factorBySplitting]
    simp [Nat.prime_two]
  have h3 : Nat.factorBySplitting (fun m => PMF.pure (decide (Nat.Prime m))) gen f 3 =
      PMF.pure (some {3}) := by
    rw [Nat.factorBySplitting]
    simp [Nat.prime_three]
  have p6 : ¬ Nat.Prime 6 := by decide
  have s6 : Nat.splitComposite gen f 6 = PMF.pure (some 2) := by
    simp [Nat.splitComposite]
  rw [Nat.factorBySplitting]
  simp [p6, s6, h2, h3, PMF.pure_map]

/-- Non-instance: with an exact primality test and a splitter that always fails, the reduction
fails on the composite `21`. It does not return `21` as if it were prime.
Catalogue: nt-con-recursive-reduction-of-factoring-n-to-splitting-given-a-mult. -/
theorem factorBySplitting_twentyOne_fail (f : ℕ) :
    Nat.factorBySplitting (fun m => PMF.pure (decide (Nat.Prime m)))
      (fun _ _ => PMF.pure none) f 21 = PMF.pure none := by
  have p21 : ¬ Nat.Prime 21 := by decide
  rw [Nat.factorBySplitting]
  simp [p21, splitComposite_twentyOne]

end ExponentAlgorithmSanity
