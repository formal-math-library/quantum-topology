import Canon.Lemmas.Cluster.FeedExamples
import Canon.Lemmas.Cluster.LocalValue
import Mathlib.RingTheory.Int.Basic

/-!
# Values of Laurent polynomials in the coordinates of a chart

A Laurent polynomial with integer coefficients in rational functions `c j` that have nonzero
values `r j` at a point has a value at the point, and this value is a Laurent polynomial with
integer coefficients in the numbers `r j`.  If the values `r j` are `1` and `2`, the value is an
integer divided by a power of `2`.  This shows that a given rational function is not a Laurent
polynomial in the coordinates of a chart of a cluster variety: in the field of rational
functions of two coordinates `A_0`, `A_1`,

* `(A_1 + 1) / A_0`, with the value `3 / 5` at the point `(5, 2)`, is not a Laurent polynomial
  in `(A_1 ^ 2 + 1) / A_0` and `A_1`, with the values `1` and `2`;
* `(A_1 ^ 2 + 1) / A_0`, with the value `5 / 3` at the point `(3, 2)`, is not a Laurent
  polynomial in `(A_1 + 1) / A_0` and `A_1`, with the values `1` and `2`.
-/

namespace Cluster

open MvPolynomial

namespace HasValue

variable {F K : Type*} [Field F] [Field K] {S : Subring F} {θ : S →+* K}

/-- The value at the opposite is the opposite of the value. -/
theorem neg {z : F} {r : K} (h : HasValue θ z r) : HasValue θ (-z) (-r) := by
  obtain ⟨hz, rfl⟩ := h
  exact ⟨S.neg_mem hz, map_neg θ ⟨z, hz⟩⟩

/-- In a local domain of definition, a Laurent polynomial with integer coefficients in elements
`c j` with nonzero values `r j` has a value, and the value is a Laurent polynomial with integer
coefficients in the `r j`. -/
theorem exists_of_mem_closure (hloc : ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹)
    {J : Type*} {c : J → F} {r : J → K} (hc : ∀ j, HasValue θ (c j) (r j)) (hr : ∀ j, r j ≠ 0)
    {z : F} (hz : z ∈ Subring.closure (Set.range c ∪ Set.range fun j => (c j)⁻¹)) :
    ∃ w ∈ Subring.closure (Set.range r ∪ Set.range fun j => (r j)⁻¹), HasValue θ z w := by
  induction hz using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨r j, Subring.subset_closure (Or.inl ⟨j, rfl⟩), hc j⟩
    · exact ⟨(r j)⁻¹, Subring.subset_closure (Or.inr ⟨j, rfl⟩), hloc _ _ (hc j) (hr j)⟩
  | zero => exact ⟨0, zero_mem _, HasValue.zero⟩
  | one => exact ⟨1, one_mem _, HasValue.one⟩
  | add y z _ _ hy hz =>
    obtain ⟨w, hw, h⟩ := hy
    obtain ⟨w', hw', h'⟩ := hz
    exact ⟨w + w', add_mem hw hw', h.add h'⟩
  | neg y _ hy =>
    obtain ⟨w, hw, h⟩ := hy
    exact ⟨-w, neg_mem hw, h.neg⟩
  | mul y z _ _ hy hz =>
    obtain ⟨w, hw, h⟩ := hy
    obtain ⟨w', hw', h'⟩ := hz
    exact ⟨w * w', mul_mem hw hw', h.mul h'⟩

end HasValue

/-- A Laurent polynomial with integer coefficients in the rational numbers `1` and `2` is an
integer divided by a power of `2`. -/
theorem exists_mul_two_pow_eq_intCast_of_mem_closure {q : ℚ}
    (hq : q ∈ Subring.closure
      (Set.range ![(1 : ℚ), 2] ∪ Set.range fun j => (![(1 : ℚ), 2] j)⁻¹)) :
    ∃ (m : ℕ) (a : ℤ), q * 2 ^ m = a := by
  induction hq using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · fin_cases j
      · exact ⟨0, 1, by simp⟩
      · exact ⟨0, 2, by simp⟩
    · fin_cases j
      · exact ⟨0, 1, by simp⟩
      · exact ⟨1, 1, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, a, ha⟩ := hy
    obtain ⟨n, b, hb⟩ := hz
    exact ⟨m + n, a * 2 ^ n + b * 2 ^ m, by push_cast; rw [← ha, ← hb]; ring⟩
  | neg y _ hy =>
    obtain ⟨m, a, ha⟩ := hy
    exact ⟨m, -a, by push_cast; rw [← ha]; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨m, a, ha⟩ := hy
    obtain ⟨n, b, hb⟩ := hz
    exact ⟨m + n, a * b, by push_cast; rw [← ha, ← hb]; ring⟩

/-- Let `c 0` and `c 1` be rational functions with the values `1` and `2` at a rational point
`v`.  A rational function with a value `w` at `v` that is not an integer divided by a power of
`2` is not a Laurent polynomial with integer coefficients in `c 0` and `c 1`. -/
theorem notMem_closure_of_hasValue {σ : Type*} (v : σ → ℚ)
    (c : Fin 2 → FractionRing (MvPolynomial σ ℤ)) (z : FractionRing (MvPolynomial σ ℤ)) (w : ℚ)
    (h : ∀ (S : Subring (FractionRing (MvPolynomial σ ℤ))) (θ : S →+* ℚ),
      (∀ i, HasValue θ (algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)) (X i))
        (v i)) →
      (∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹) →
      (∀ j, HasValue θ (c j) (![(1 : ℚ), 2] j)) ∧ HasValue θ z w)
    (hw : ∀ (m : ℕ) (a : ℤ), w * 2 ^ m ≠ a) :
    z ∉ Subring.closure (Set.range c ∪ Set.range fun j => (c j)⁻¹) := by
  intro hz
  obtain ⟨S, θ, hv, hloc⟩ := exists_hasValue_local v
  obtain ⟨hc, hzw⟩ := h S θ hv hloc
  have hr : ∀ j, ![(1 : ℚ), 2] j ≠ 0 := fun j => by fin_cases j <;> simp
  obtain ⟨w', hw', hzw'⟩ := HasValue.exists_of_mem_closure hloc hc hr hz
  obtain ⟨m, a, ha⟩ := exists_mul_two_pow_eq_intCast_of_mem_closure hw'
  rw [hzw'.unique hzw] at ha
  exact hw m a ha

/-- In the field of rational functions of two coordinates, `(A_1 + 1) / A_0` is not a Laurent
polynomial with integer coefficients in `(A_1 ^ 2 + 1) / A_0` and `A_1`: at the point `(5, 2)`
these two have the values `1` and `2`, and `(A_1 + 1) / A_0` has the value `3 / 5`. -/
theorem one_add_div_notMem_closure :
    (coordinate (1 : Fin 2) + 1) / coordinate 0 ∉ Subring.closure
      (Set.range ![(coordinate (1 : Fin 2) ^ 2 + 1) / coordinate 0, coordinate 1] ∪
        Set.range fun j =>
          (![(coordinate (1 : Fin 2) ^ 2 + 1) / coordinate 0, coordinate 1] j)⁻¹) := by
  refine notMem_closure_of_hasValue ![5, 2] _ _ (3 / 5) (fun S θ hv hloc => ⟨fun j => ?_, ?_⟩)
    fun m a h => ?_
  · fin_cases j
    · have h1 := (((hv 1).pow 2).add HasValue.one).div hloc (hv 0) (by norm_num)
      have e : ((![5, 2] : Fin 2 → ℚ) 1 ^ 2 + 1) / (![5, 2] : Fin 2 → ℚ) 0 = 1 := by
        norm_num
      rw [e] at h1
      exact h1
    · exact hv 1
  · have h1 := ((hv 1).add HasValue.one).div hloc (hv 0) (by norm_num)
    have e : ((![5, 2] : Fin 2 → ℚ) 1 + 1) / (![5, 2] : Fin 2 → ℚ) 0 = 3 / 5 := by
      norm_num
    rw [e] at h1
    exact h1
  · have h1 : ((3 * 2 ^ m : ℤ) : ℚ) = ((5 * a : ℤ) : ℚ) := by
      push_cast
      rw [← h]
      norm_num
      ring
    have h2 : (3 : ℤ) * 2 ^ m = 5 * a := by exact_mod_cast h1
    rcases Int.Prime.dvd_mul' Nat.prime_five ⟨a, h2⟩ with h3 | h3
    · norm_num at h3
    · have h4 := Int.Prime.dvd_pow' Nat.prime_five h3
      norm_num at h4

/-- In the field of rational functions of two coordinates, `(A_1 ^ 2 + 1) / A_0` is not a
Laurent polynomial with integer coefficients in `(A_1 + 1) / A_0` and `A_1`: at the point
`(3, 2)` these two have the values `1` and `2`, and `(A_1 ^ 2 + 1) / A_0` has the value
`5 / 3`. -/
theorem sq_add_one_div_notMem_closure :
    (coordinate (1 : Fin 2) ^ 2 + 1) / coordinate 0 ∉ Subring.closure
      (Set.range ![(coordinate (1 : Fin 2) + 1) / coordinate 0, coordinate 1] ∪
        Set.range fun j => (![(coordinate (1 : Fin 2) + 1) / coordinate 0, coordinate 1] j)⁻¹) := by
  refine notMem_closure_of_hasValue ![3, 2] _ _ (5 / 3) (fun S θ hv hloc => ⟨fun j => ?_, ?_⟩)
    fun m a h => ?_
  · fin_cases j
    · have h1 := ((hv 1).add HasValue.one).div hloc (hv 0) (by norm_num)
      have e : ((![3, 2] : Fin 2 → ℚ) 1 + 1) / (![3, 2] : Fin 2 → ℚ) 0 = 1 := by
        norm_num
      rw [e] at h1
      exact h1
    · exact hv 1
  · have h1 := (((hv 1).pow 2).add HasValue.one).div hloc (hv 0) (by norm_num)
    have e : ((![3, 2] : Fin 2 → ℚ) 1 ^ 2 + 1) / (![3, 2] : Fin 2 → ℚ) 0 = 5 / 3 := by
      norm_num
    rw [e] at h1
    exact h1
  · have h1 : ((5 * 2 ^ m : ℤ) : ℚ) = ((3 * a : ℤ) : ℚ) := by
      push_cast
      rw [← h]
      norm_num
      ring
    have h2 : (5 : ℤ) * 2 ^ m = 3 * a := by exact_mod_cast h1
    rcases Int.Prime.dvd_mul' Nat.prime_three ⟨a, h2⟩ with h3 | h3
    · norm_num at h3
    · have h4 := Int.Prime.dvd_pow' Nat.prime_three h3
      norm_num at h4

end Cluster
