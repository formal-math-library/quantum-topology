/-
The canonical basis of the negative part of the quantum group in rank one.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.Crystal.Witnesses.RankOne
import Canon.Lemmas.Crystal.GlobalBasis

/-!
# Rank one: the canonical basis of `U_q^-(𝔰𝔩₂)`

Let the index set have exactly one element, so that the Cartan datum is that of `𝔰𝔩₂`.  Then
Lusztig's canonical basis of the algebra `f` is the set of the divided powers `θ^(n)`, `n ≥ 0`.

## Main results

* `QuantumGroup.LusztigAlgebraB.RankOne.canonicalBasis_eq`: the canonical basis is the set of
  the divided powers.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

namespace RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- **The canonical basis of `U_q^-(𝔰𝔩₂)`.** In rank one Lusztig's canonical basis of `f` is the
set of the divided powers `θ^(n)`. -/
theorem canonicalBasis_eq :
    canonicalBasis C = Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (theta C default) n := by
  apply Set.Subset.antisymm
  · intro b hb
    refine hb _ ⟨⟨0, dividedPower_zero _ _⟩, ?_⟩
    rintro i n b b' ⟨m, rfl⟩ hnot ⟨⟨ν, hν⟩, -⟩ ⟨y, hy⟩
    rw [Subsingleton.elim i default] at hnot hy
    -- the element `b'` is not a left multiple of `θ`, so it is `1`
    have hm : m = 0 := by
      by_contra hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      apply hnot
      refine ⟨(qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        ((m' : ℤ) + 1))⁻¹ • dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
          (theta C default) m', ?_⟩
      beta_reduce
      rw [mul_smul_comm, mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos default) (m' + 1)),
        smul_smul, inv_mul_cancel₀ (qInt_X_pow_ne_zero (C.d_pos default) m'), one_smul]
    subst hm
    beta_reduce at hy
    rw [dividedPower_zero, mul_one] at hy
    -- the coefficients of `b` of index at most `n` are those of `θ^(n)`
    have hcoef : ∀ k ≤ n, form C 1 ((kashiwaraE C default ^ k) b) = if n = k then 1 else 0 := by
      intro k hk
      have h1 := form_one_kashiwaraE_pow_theta_pow_mul C hk y
      rw [← hy, map_sub, map_sub, form_one_kashiwaraE_pow_dividedPower_eq, sub_eq_zero] at h1
      exact h1
    -- so `b` has the weight of `θ^(n)`
    have hν' : ν = Finsupp.single default n := by
      by_contra hne
      have h1 := hcoef n le_rfl
      rw [form_one_kashiwaraE_pow_eq_zero C default n hne hν, if_pos rfl] at h1
      exact zero_ne_one h1
    subst hν'
    refine ⟨n, ?_⟩
    symm
    rw [← sub_eq_zero]
    refine eq_zero_of_form_one_kashiwaraE_pow_eq_zero C fun k => ?_
    rw [map_sub, map_sub, form_one_kashiwaraE_pow_dividedPower_eq]
    by_cases hk : n = k
    · subst hk
      rw [hcoef n le_rfl, sub_self]
    · rw [if_neg hk, sub_zero]
      refine form_one_kashiwaraE_pow_eq_zero C default k ?_ hν
      intro h
      exact hk (Finsupp.single_injective default h)
  · rintro _ ⟨n, rfl⟩
    exact dividedPower_theta_mem_canonicalBasis C default n

end RankOne

end LusztigAlgebraB

end QuantumGroup
