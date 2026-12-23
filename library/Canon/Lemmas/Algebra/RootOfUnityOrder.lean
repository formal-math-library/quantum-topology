import Canon.Lemmas.Algebra.RootOfUnityAutomorphism
import Mathlib.Tactic.NormNum.Prime

/-!
# Roots of unity fixed by powers of the field automorphisms

A field automorphism of `ℂ` raises the `24`-th roots of unity to a power prime to `24`, and the
square of such a power is `1` modulo `24`: the square of a field automorphism fixes the `24`-th
roots of unity.  Conversely a root of unity fixed by the square of every field automorphism is
a `24`-th root of unity, and one fixed by the sixth power of every field automorphism is a
`504`-th root of unity (`Complex.pow_eq_one_of_forall_ringEquiv_pow`).

* `Complex.apply_apply_eq_of_pow_twentyFour_eq_one`: the square of a field automorphism fixes
  the `24`-th roots of unity.
* `Complex.pow_twentyFour_eq_one_of_forall_apply_apply_eq`,
  `Complex.pow_eq_one_of_forall_iterate_six_eq`: the two bounds.
* `Complex.add_add_eq_zero_or_mul_eq_two_of_orbit`: three roots of unity `ζ`, `ζ₁`, `ζ₂` that
  the squares of the field automorphisms permute among themselves, cyclically under one of
  them, are equal, or add up to zero, or their sum has square norm two.
-/

namespace Complex

/-- The square of a field automorphism fixes the `24`-th roots of unity. -/
theorem apply_apply_eq_of_pow_twentyFour_eq_one {z : ℂ} (hz : z ^ 24 = 1) (τ : ℂ ≃+* ℂ) :
    τ (τ z) = z := by
  obtain ⟨u, hu, hτ⟩ := exists_coprime_forall_map_eq_pow τ (M := 24) (by norm_num)
  have key : ∀ r < 24, r.Coprime 24 → r ^ 2 % 24 = 1 := by decide
  have h1 : u ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    exact key (u % 24) (Nat.mod_lt _ (by norm_num)) (by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hu)
  rw [hτ z hz, map_pow, hτ z hz, ← pow_mul, ← pow_two, ← Nat.div_add_mod (u ^ 2) 24, h1,
    pow_add, pow_mul, hz, one_pow, one_mul, pow_one]

/-- A root of unity fixed by the square of every field automorphism of `ℂ` is a `24`-th root
of unity. -/
theorem pow_twentyFour_eq_one_of_forall_apply_apply_eq {z : ℂ}
    (hz : ∃ m : ℕ, 0 < m ∧ z ^ m = 1) (h : ∀ τ : ℂ ≃+* ℂ, τ (τ z) = z) : z ^ 24 = 1 := by
  obtain ⟨M, hM, hzM⟩ := hz
  exact pow_eq_one_of_forall_ringEquiv_pow hM hzM (k := 2) (fun φ => h φ) (a := 3) (m₃ := 1)
    (b := 1) (m₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- A root of unity fixed by the sixth power of every field automorphism of `ℂ` is a `504`-th
root of unity. -/
theorem pow_eq_one_of_forall_iterate_six_eq {z : ℂ} (hz : ∃ m : ℕ, 0 < m ∧ z ^ m = 1)
    (h : ∀ τ : ℂ ≃+* ℂ, τ (τ (τ (τ (τ (τ z))))) = z) : z ^ 504 = 1 := by
  obtain ⟨M, hM, hzM⟩ := hz
  exact pow_eq_one_of_forall_ringEquiv_pow hM hzM (k := 6) (fun φ => h φ) (a := 3) (m₃ := 91)
    (b := 2) (m₂ := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **Three roots of unity in an orbit.**  Let `ζ` be a root of unity and let the square of a
field automorphism `σ` carry `ζ` to `ζ₁` and `ζ₁` to `ζ₂`.  If the square of every field
automorphism carries `ζ` to one of `ζ`, `ζ₁`, `ζ₂`, and its sixth power fixes `ζ`, then
`ζ₁ = ζ`, or `ζ + ζ₁ + ζ₂ = 0` (the orbit of a ninth root of unity), or
`(ζ + ζ₁ + ζ₂) * (ζ⁻¹ + ζ₁⁻¹ + ζ₂⁻¹) = 2` (the orbit of a seventh root of unity). -/
theorem add_add_eq_zero_or_mul_eq_two_of_orbit {ζ ζ₁ ζ₂ : ℂ} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1)
    {σ : ℂ ≃+* ℂ} (h1 : σ (σ ζ) = ζ₁) (h2 : σ (σ ζ₁) = ζ₂)
    (h6 : ∀ τ : ℂ ≃+* ℂ, τ (τ (τ (τ (τ (τ ζ))))) = ζ)
    (hτ : ∀ τ : ℂ ≃+* ℂ, τ (τ ζ) = ζ ∨ τ (τ ζ) = ζ₁ ∨ τ (τ ζ) = ζ₂) :
    ζ₁ = ζ ∨ ζ + ζ₁ + ζ₂ = 0 ∨ (ζ + ζ₁ + ζ₂) * (ζ⁻¹ + ζ₁⁻¹ + ζ₂⁻¹) = 2 := by
  have h504 := pow_eq_one_of_forall_iterate_six_eq hζ h6
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0] at h504; norm_num at h504
  have hord : 0 < orderOf ζ :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨504, by norm_num, h504⟩)
  -- the parts of `ζ` of order dividing `8`, `9` and `7`
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = ζ ^ 441 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = ζ ^ 280 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℂ, C = ζ ^ 288 := ⟨_, rfl⟩
  have hA24 : A ^ 24 = 1 := by
    rw [hA, ← pow_mul, show 441 * 24 = 504 * 21 by norm_num, pow_mul, h504, one_pow]
  have hB9 : B ^ 9 = 1 := by
    rw [hB, ← pow_mul, show 280 * 9 = 504 * 5 by norm_num, pow_mul, h504, one_pow]
  have hC7 : C ^ 7 = 1 := by
    rw [hC, ← pow_mul, show 288 * 7 = 504 * 4 by norm_num, pow_mul, h504, one_pow]
  have hABC : ζ = A * B * C := by
    rw [hA, hB, hC, ← pow_add, ← pow_add, show 441 + 280 + 288 = 504 * 2 + 1 by norm_num,
      pow_add, pow_mul, h504, one_pow, one_mul, pow_one]
  have hA0 : A ≠ 0 := hA ▸ pow_ne_zero _ hζ0
  have hB0 : B ≠ 0 := hB ▸ pow_ne_zero _ hζ0
  have hC0 : C ≠ 0 := hC ▸ pow_ne_zero _ hζ0
  have hσA : σ (σ A) = A := apply_apply_eq_of_pow_twentyFour_eq_one hA24 σ
  -- the square of `σ` multiplies `B` by a cube root of unity `ω`
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = σ (σ B) / B := ⟨_, rfl⟩
  have hσB : σ (σ B) = ω * B := by rw [hω, div_mul_cancel₀ _ hB0]
  have hω3 : ω ^ 3 = 1 := by
    have hB3 : (B ^ 3) ^ 24 = 1 := by
      rw [← pow_mul, show 3 * 24 = 9 * 8 by norm_num, pow_mul, hB9, one_pow]
    have h3 := apply_apply_eq_of_pow_twentyFour_eq_one hB3 σ
    rw [map_pow, map_pow] at h3
    rw [hω, div_pow, h3, div_self (pow_ne_zero 3 hB0)]
  have hσω : σ (σ ω) = ω :=
    apply_apply_eq_of_pow_twentyFour_eq_one
      (by rw [show 24 = 3 * 8 by norm_num, pow_mul, hω3, one_pow]) σ
  have hζ1 : ζ₁ = A * (ω * B) * σ (σ C) := by
    rw [← h1, hABC, map_mul, map_mul, map_mul, map_mul, hσA, hσB]
  have hζ2 : ζ₂ = A * (ω * (ω * B)) * σ (σ (σ (σ C))) := by
    rw [← h2, hζ1]
    simp only [map_mul, hσA, hσB, hσω]
  -- the case in which the square of `σ` fixes `C`
  have hfix : σ (σ C) = C → ζ₁ = ζ ∨ ζ + ζ₁ + ζ₂ = 0 ∨
      (ζ + ζ₁ + ζ₂) * (ζ⁻¹ + ζ₁⁻¹ + ζ₂⁻¹) = 2 := fun hσC => by
    rw [hσC] at hζ1
    rw [hσC, hσC] at hζ2
    by_cases hω1 : ω = 1
    · left
      rw [hζ1, hω1, one_mul, ← hABC]
    · right; left
      have h0 : 1 + ω + ω ^ 2 = 0 := by
        have h3 : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
        exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hω1)
      rw [hζ1, hζ2, hABC]
      linear_combination A * B * C * h0
  by_cases hC1 : C = 1
  · exact hfix (by rw [hC1, map_one, map_one])
  have hsum : 1 + C + C ^ 2 + C ^ 3 + C ^ 4 + C ^ 5 + C ^ 6 = 0 := by
    have h3 : (C - 1) * (1 + C + C ^ 2 + C ^ 3 + C ^ 4 + C ^ 5 + C ^ 6) = 0 := by
      linear_combination hC7
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hC1)
  have hmod : ∀ k : ℕ, C ^ k = C ^ (k % 7) := fun k => pow_eq_pow_mod k hC7
  have hσC : σ (σ C) = C ∨ σ (σ C) = C ^ 2 ∨ σ (σ C) = C ^ 4 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hprim : IsPrimitiveRoot C 7 := orderOf_eq_prime hC7 hC1 ▸ IsPrimitiveRoot.orderOf C
    obtain ⟨j, hj, hjC⟩ := hprim.eq_pow_of_pow_eq_one (ξ := σ C)
      (by rw [← map_pow, hC7, map_one])
    have h2' : σ (σ C) = C ^ (j * j) := by rw [← hjC, map_pow, ← hjC, ← pow_mul]
    interval_cases j
    · exfalso
      apply hC1
      rw [pow_zero] at hjC
      exact σ.injective (by rw [← hjC, map_one])
    · left; rw [h2']; norm_num
    · right; right; rw [h2']
    · right; left; rw [h2', hmod]
    · right; left; rw [h2', hmod]
    · right; right; rw [h2', hmod]
    · left; rw [h2', hmod]; norm_num
  -- an automorphism whose square multiplies `ζ` by `C`
  obtain ⟨τ, hτζ⟩ := Complex.exists_ringEquiv_apply_eq_pow (IsPrimitiveRoot.orderOf ζ) hord
    (u := 73) (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h504) (by norm_num))
  have hτ2 : τ (τ ζ) = ζ * C := by
    rw [hτζ, map_pow, hτζ, ← pow_mul, show 73 * 73 = 504 * 10 + (1 + 288) by norm_num, pow_add,
      pow_mul, h504, one_pow, one_mul, pow_add, pow_one, hC]
  have hτ' := hτ τ
  rw [hτ2] at hτ'
  have hABC0 : A * B * C ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hB0) (pow_ne_zero 2 hC0)
  have hCinv : C⁻¹ = C ^ 6 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hC7])
  -- the sum over the orbit of a seventh root of unity
  have hseven : ω = 1 → (ζ₁ = A * B * C ^ 2 ∧ ζ₂ = A * B * C ^ 4) ∨
      (ζ₁ = A * B * C ^ 4 ∧ ζ₂ = A * B * C ^ 2) →
      (ζ + ζ₁ + ζ₂) * (ζ⁻¹ + ζ₁⁻¹ + ζ₂⁻¹) = 2 := fun _ hcase => by
    have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
    have hBi : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have i2 : (C ^ 2)⁻¹ = C ^ 5 := inv_eq_of_mul_eq_one_right (by rw [← pow_add, hC7])
    have i4 : (C ^ 4)⁻¹ = C ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_add, hC7])
    have e : (ζ + ζ₁ + ζ₂) * (ζ⁻¹ + ζ₁⁻¹ + ζ₂⁻¹)
        = (A * A⁻¹) * (B * B⁻¹) * ((C + C ^ 2 + C ^ 4) * (C ^ 6 + C ^ 5 + C ^ 3)) := by
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      · rw [e1, e2, hABC]
        simp only [mul_inv, i2, i4, hCinv]
        ring
    rw [e, hAi, hBi]
    linear_combination (C ^ 3 + C ^ 2 + C + 3) * hC7 + hsum
  rcases hσC with hσC | hσC | hσC
  · exact hfix hσC
  · -- the square of `σ` squares `C`
    have hσC4 : σ (σ (σ (σ C))) = C ^ 4 := by
      rw [hσC, map_pow, map_pow, hσC, ← pow_mul]
    rw [hσC] at hζ1
    rw [hσC4] at hζ2
    by_cases hω1 : ω = 1
    · right; right
      refine hseven hω1 (Or.inl ⟨?_, ?_⟩)
      · rw [hζ1, hω1, one_mul]
      · rw [hζ2, hω1, one_mul, one_mul]
    · exfalso
      rcases hτ' with e | e | e
      · exact hC1 (mul_left_cancel₀ hζ0 (by rw [e, mul_one]))
      · rw [hζ1, hABC] at e
        have h3 : A * B * C ^ 2 * (ω - 1) = 0 := by linear_combination -e
        exact hω1 (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hABC0))
      · rw [hζ2, hABC] at e
        have h3 : A * B * C ^ 2 * (ω ^ 2 * C ^ 2 - 1) = 0 := by linear_combination -e
        have h4 : ω ^ 2 * C ^ 2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hABC0)
        have h5 : C ^ 6 = 1 := by
          have h6 : (ω ^ 2 * C ^ 2) ^ 3 = (ω ^ 3) ^ 2 * C ^ 6 := by ring
          rw [h4, hω3] at h6
          linear_combination -h6
        exact hC1 (by linear_combination hC7 - C * h5)
  · -- the square of `σ` raises `C` to the fourth power
    have hσC4 : σ (σ (σ (σ C))) = C ^ 2 := by
      rw [hσC, map_pow, map_pow, hσC, ← pow_mul, hmod]
    rw [hσC] at hζ1
    rw [hσC4] at hζ2
    by_cases hω1 : ω = 1
    · right; right
      refine hseven hω1 (Or.inr ⟨?_, ?_⟩)
      · rw [hζ1, hω1, one_mul]
      · rw [hζ2, hω1, one_mul, one_mul]
    · exfalso
      rcases hτ' with e | e | e
      · exact hC1 (mul_left_cancel₀ hζ0 (by rw [e, mul_one]))
      · rw [hζ1, hABC] at e
        have h3 : A * B * C ^ 2 * (ω * C ^ 2 - 1) = 0 := by linear_combination -e
        have h4 : ω * C ^ 2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hABC0)
        have h5 : C ^ 6 = 1 := by
          have h6 : (ω * C ^ 2) ^ 3 = ω ^ 3 * C ^ 6 := by ring
          rw [h4, hω3] at h6
          linear_combination -h6
        exact hC1 (by linear_combination hC7 - C * h5)
      · rw [hζ2, hABC] at e
        have h3 : A * B * C ^ 2 * (ω ^ 2 - 1) = 0 := by linear_combination -e
        have h4 : ω ^ 2 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hABC0)
        exact hω1 (by linear_combination hω3 - ω * h4)

end Complex
