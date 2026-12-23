import Canon.Lemmas.ComplementaryLemmas.Almost.RamifiedQuadratic
import Mathlib.NumberTheory.Padics.Complex

/-!
# Almost mathematics over the integers of `ℂ_p`

The values of the field `ℂ_p` are dense, so its ring of integers and the maximal ideal of that ring
are a base for almost mathematics: the maximal ideal is flat and equal to its square.
-/

open scoped NNReal

namespace ComplementaryLemmas.Almost

/-- A rank one valuation on an algebraically closed field that is not trivial has values arbitrarily
close to `1`. -/
theorem exists_lt_valuation_lt_one {K : Type*} [Field K] [IsAlgClosed K] (v : Valuation K ℝ≥0)
    {a : K} (ha : a ≠ 0) (ha1 : v a < 1) (r : ℝ≥0) (hr : r < 1) : ∃ x : K, r < v x ∧ v x < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (zero_lt_iff.2 ((v.ne_zero_iff).2 ha)) hr
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd (hn.trans ha1) (lt_irrefl 1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero hn0)
  rw [← hx, map_pow] at hn ha1
  exact ⟨x, lt_of_pow_lt_pow_left₀ n zero_le hn, (pow_lt_one_iff hn0).1 ha1⟩

variable (p : ℕ) [Fact p.Prime]

/-- In `ℂ_p` the value of `p` is below `1`. -/
theorem padicValuation_natCast_lt_one : (PadicComplex.valued p).v (p : ℂ_[p]) < 1 := by
  rw [PadicComplex.valuation_p, one_div]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- The values of `ℂ_p` are dense. -/
theorem exists_lt_padicValuation_lt_one (r : ℝ≥0) (hr : r < 1) :
    ∃ x : ℂ_[p], r < (PadicComplex.valued p).v x ∧ (PadicComplex.valued p).v x < 1 :=
  exists_lt_valuation_lt_one _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (padicValuation_natCast_lt_one p) r hr

/-- The number `p` lies in the maximal ideal of the integers of `ℂ_p`. -/
theorem natCast_mem_maximalIdeal :
    (p : (PadicComplex.valued p).v.integer) ∈
      IsLocalRing.maximalIdeal (PadicComplex.valued p).v.integer :=
  mem_maximalIdeal_iff.2 (padicValuation_natCast_lt_one p)

/-- In the integers of `ℂ_p` a natural number that `p` does not divide is a unit. -/
theorem isUnit_natCast_integer {n : ℕ} (hn : n.Coprime p) :
    IsUnit (n : (PadicComplex.valued p).v.integer) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro h
  have h1 := Nat.gcd_eq_gcd_ab n p
  rw [hn.gcd_eq_one] at h1
  have h2 := congrArg (Int.cast : ℤ → (PadicComplex.valued p).v.integer) h1
  push_cast at h2
  refine (IsLocalRing.maximalIdeal.isMaximal (PadicComplex.valued p).v.integer).ne_top
    ((Ideal.eq_top_iff_one _).2 ?_)
  rw [h2]
  exact add_mem (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_right _ _ (natCast_mem_maximalIdeal p))

end ComplementaryLemmas.Almost
