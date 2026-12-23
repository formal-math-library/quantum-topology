import Canon.Lemmas.Algebra.ComplexCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A character of the complex numbers that is not the exponential of an additive map

The exponential sequence `ℤ(1) → ℂ → ℂˣ` does not stay exact on the right after applying
`Hom (ℂ, -)`: there is a homomorphism from the additive group of `ℂ` to `ℂˣ` which is not of the
form `exp ∘ a` for an additive map `a : ℂ → ℂ`.  Such a character is trivial on the subgroup of
dyadic rationals and nontrivial on `1 / 3`; an additive lift `a` would take `1` to an element of
`ℤ(1)` divisible by every power of two, hence to zero, and then `1 / 3` to zero as well.

## Main results

* `Complex.exists_character_ne_exp_comp`: a character of `(ℂ, +)` that is not `exp ∘ a` for any
  additive `a : ℂ → ℂ`.
-/

namespace Complex

/-- The subgroup of the complex numbers `z` such that `z * 2 ^ j` is an integer for some `j`: the
dyadic rationals. -/
def dyadicSubgroup : AddSubgroup ℂ where
  carrier := {z | ∃ (j : ℕ) (k : ℤ), z * 2 ^ j = k}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨j, k, hx⟩ ⟨j', k', hy⟩
    refine ⟨j + j', k * 2 ^ j' + k' * 2 ^ j, ?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨j, k, hx⟩
    exact ⟨j, -k, by push_cast; rw [← hx]; ring⟩

/-- The inverse powers of two are dyadic rationals. -/
theorem inv_two_pow_mem_dyadicSubgroup (j : ℕ) : ((2 : ℂ)⁻¹) ^ j ∈ dyadicSubgroup :=
  ⟨j, 1, by rw [← mul_pow]; simp⟩

/-- One third is not a dyadic rational. -/
theorem inv_three_notMem_dyadicSubgroup : (3 : ℂ)⁻¹ ∉ dyadicSubgroup := by
  rintro ⟨j, k, h⟩
  have h1 : ((2 ^ j : ℤ) : ℂ) = ((3 * k : ℤ) : ℂ) := by
    push_cast
    rw [← h]
    field_simp
  have h2 : (2 : ℤ) ^ j = 3 * k := by exact_mod_cast h1
  have h3 : (3 : ℕ) ∣ 2 ^ j :=
    Int.natCast_dvd_natCast.1 ⟨k, by push_cast; exact h2⟩
  have h4 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

/-- There is a homomorphism from the additive group of the complex numbers to `ℂˣ` that is not
the exponential of an additive map `ℂ → ℂ`. -/
theorem exists_character_ne_exp_comp :
    ∃ χ : Multiplicative ℂ →* ℂˣ, ∀ a : ℂ →+ ℂ,
      ∃ z : ℂ, (χ (Multiplicative.ofAdd z) : ℂ) ≠ exp (a z) := by
  have hq : Multiplicative.ofAdd (QuotientAddGroup.mk' dyadicSubgroup (3 : ℂ)⁻¹) ≠ 1 := fun h =>
    inv_three_notMem_dyadicSubgroup ((QuotientAddGroup.eq_zero_iff _).1 h)
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_character_apply_ne_one hq
  refine ⟨ψ.comp (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' dyadicSubgroup)),
    fun a => ?_⟩
  by_contra hcon
  push Not at hcon
  have hχ (z : ℂ) : (ψ (Multiplicative.ofAdd (QuotientAddGroup.mk' dyadicSubgroup z)) : ℂ) =
      exp (a z) := hcon z
  -- the values of `a` on the inverse powers of two lie in `ℤ(1)`
  have h1 (j : ℕ) : ∃ n : ℤ, a (((2 : ℂ)⁻¹) ^ j) = n * (2 * Real.pi * I) := by
    rw [← exp_eq_one_iff, ← hχ]
    have h0 : QuotientAddGroup.mk' dyadicSubgroup (((2 : ℂ)⁻¹) ^ j) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (inv_two_pow_mem_dyadicSubgroup j)
    rw [h0]
    simp
  have h2 (j : ℕ) : a 1 = 2 ^ j * a (((2 : ℂ)⁻¹) ^ j) := by
    have h3 : (1 : ℂ) = (2 ^ j : ℕ) • ((2 : ℂ)⁻¹) ^ j := by
      rw [nsmul_eq_mul]
      push_cast
      rw [← mul_pow]
      simp
    conv_lhs => rw [h3]
    rw [map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  obtain ⟨n₀, hn₀⟩ := h1 0
  rw [pow_zero] at hn₀
  have h4 (j : ℕ) : (2 : ℤ) ^ j ∣ n₀ := by
    obtain ⟨n, hn⟩ := h1 j
    refine ⟨n, ?_⟩
    have h5 : (n₀ : ℂ) * (2 * Real.pi * I) = ((2 ^ j * n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [← hn₀, h2 j, hn]
      push_cast
      ring
    exact_mod_cast mul_right_cancel₀ hpi h5
  have hn₀' : n₀ = 0 := by
    have h6 : |n₀| < 2 ^ n₀.natAbs := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Nat.lt_two_pow_self
    exact Int.eq_zero_of_abs_lt_dvd (h4 n₀.natAbs) h6
  have ha1 : a 1 = 0 := by rw [hn₀, hn₀']; simp
  have ha3 : a ((3 : ℂ)⁻¹) = 0 := by
    have h7 : (1 : ℂ) = (3 : ℕ) • (3 : ℂ)⁻¹ := by
      rw [nsmul_eq_mul]
      norm_num
    rw [h7, map_nsmul, nsmul_eq_mul] at ha1
    exact (mul_eq_zero.1 ha1).resolve_left (by norm_num)
  refine hψ (Units.ext ?_)
  rw [hχ, ha3, exp_zero]
  rfl
