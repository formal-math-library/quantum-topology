import Canon.Lemmas.Algebra.RootOfUnityAutomorphism

/-!
# Squares and fourth powers of field automorphisms of the complex numbers on roots of unity

A power of a field automorphism of `ℂ` raises a root of unity to a power whose exponent is a
power of a unit; for roots of unity of small order this leaves few possibilities.

* `Complex.ringAut_pow_four_apply_eq_or_eq_neg`: the fourth power of a field automorphism
  carries a `480`-th root of unity to itself or to its negative.
* `Complex.forall_map_map_eq_or_exists_map_map_eq_neg`: for a `240`-th root of unity `t`,
  either the square of every field automorphism carries `t` to `t` or to `t ^ 49`, or the
  square of some field automorphism carries `t` to `-t`.
-/

namespace Complex

set_option maxRecDepth 8000 in
/-- The fourth power of a field automorphism of `ℂ` carries a `480`-th root of unity to itself
or to its negative. -/
theorem ringAut_pow_four_apply_eq_or_eq_neg (σ : ℂ ≃+* ℂ) {z : ℂ} (hz : z ^ 480 = 1) :
    (σ ^ 4) z = z ∨ (σ ^ 4) z = -z := by
  obtain ⟨u, hu, hσ⟩ := exists_coprime_forall_map_eq_pow σ (M := 480) (by norm_num)
  have h1 : ∀ r, r < 480 → r.Coprime 480 → r ^ 4 % 480 = 1 ∨ r ^ 4 % 480 = 241 := by decide
  have h2 : (u % 480).Coprime 480 := by
    unfold Nat.Coprime
    rw [(Nat.mod_modEq u 480).gcd_eq]
    exact hu
  have h3 : u ^ 4 % 480 = 1 ∨ u ^ 4 % 480 = 241 := by
    rw [Nat.pow_mod]
    exact h1 _ (Nat.mod_lt _ (by norm_num)) h2
  have h4 : (z ^ 240) ^ 2 = 1 := by rw [← pow_mul, hz]
  rw [ringAut_pow_apply_eq_pow σ (hσ z hz) 4, pow_eq_pow_mod _ hz]
  rcases h3 with h3 | h3
  · left
    rw [h3, pow_one]
  · rw [h3, show 241 = 240 + 1 from rfl, pow_succ]
    rcases sq_eq_one_iff.mp h4 with h5 | h5
    · left
      rw [h5, one_mul]
    · right
      rw [h5, neg_one_mul]

/-- For a `240`-th root of unity `t`, either the square of every field automorphism of `ℂ`
carries `t` to `t` or to `t ^ 49`, or the square of some field automorphism carries `t` to
`-t`. -/
theorem forall_map_map_eq_or_exists_map_map_eq_neg {t : ℂ} (ht : t ^ 240 = 1) :
    (∀ σ : ℂ ≃+* ℂ, σ (σ t) = t ∨ σ (σ t) = t ^ 49) ∨ ∃ σ : ℂ ≃+* ℂ, σ (σ t) = -t := by
  have h4 : (t ^ 120) ^ 2 = 1 := by rw [← pow_mul, ht]
  rcases sq_eq_one_iff.mp h4 with h5 | h5
  · left
    intro σ
    obtain ⟨u, hu, hσ⟩ := exists_coprime_forall_map_eq_pow σ (M := 120) (by norm_num)
    have h1 : ∀ r, r < 120 → r.Coprime 120 → r ^ 2 % 120 = 1 ∨ r ^ 2 % 120 = 49 := by decide
    have h2 : (u % 120).Coprime 120 := by
      unfold Nat.Coprime
      rw [(Nat.mod_modEq u 120).gcd_eq]
      exact hu
    have h3 : u ^ 2 % 120 = 1 ∨ u ^ 2 % 120 = 49 := by
      rw [Nat.pow_mod]
      exact h1 _ (Nat.mod_lt _ (by norm_num)) h2
    rw [hσ t h5, map_pow, hσ t h5, ← pow_mul, ← pow_two, pow_eq_pow_mod _ h5]
    rcases h3 with h3 | h3
    · left
      rw [h3, pow_one]
    · right
      rw [h3]
  · right
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_forall_map_eq_pow (M := 240) (u := 11) (by norm_num)
      (by norm_num)
    refine ⟨σ, ?_⟩
    rw [hσ t ht, map_pow, hσ t ht, ← pow_mul, show 11 * 11 = 120 + 1 from rfl, pow_succ, h5,
      neg_one_mul]

end Complex
