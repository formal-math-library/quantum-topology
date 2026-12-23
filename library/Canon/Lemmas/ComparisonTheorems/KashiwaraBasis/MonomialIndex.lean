/-
The bijection between the monomial basis of `O_q(SL₂)` and the matrix coefficients of the modules
`V(n)`.
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylCoeff

/-!
# The matrix coefficient belonging to a monomial

The monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n` of `O_q(SL₂)` correspond to the
matrix coefficients of the simple modules `V(N)` of the quantum group of `sl₂`: the coefficient in
row `j` and column `k` of `V(N)` belongs to `c ^ j a ^ (N - j - k) b ^ k` when `j + k ≤ N`, and to
`c ^ (N - k) d ^ (j + k - N) b ^ (N - j)` when `N ≤ j + k`.

## Main definitions

* `ComparisonTheorems.KashiwaraBasis.weylIndex`: the index of the matrix coefficient of a monomial.

## Main results

* `weylIndex_bijective`: every matrix coefficient belongs to exactly one monomial.
* `weylIndex_inl_of_le`, `weylIndex_inr_of_lt`: the monomial of a matrix coefficient.
-/

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

/-- The index `⟨N, j, k⟩` of the matrix coefficient, in row `j` and column `k` of the module
`V(N)`, that belongs to a monomial of `O_q(SL₂)`: for `c ^ l a ^ m b ^ n` it is given by
`N = l + m + n`, `j = l`, `k = n`, and for `c ^ l d ^ (m + 1) b ^ n` by `N = l + m + n + 1`,
`j = l + m + 1`, `k = m + n + 1`. -/
def weylIndex : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → WeylIndex
  | Sum.inl (l, m, n) => ⟨l + m + n, ⟨l, by omega⟩, ⟨n, by omega⟩⟩
  | Sum.inr (l, m, n) => ⟨l + m + n + 1, ⟨l + m + 1, by omega⟩, ⟨m + n + 1, by omega⟩⟩

/-- Different monomials belong to different matrix coefficients. -/
theorem weylIndex_injective : Function.Injective weylIndex := by
  rintro (⟨l, m, n⟩ | ⟨l, m, n⟩) (⟨l', m', n'⟩ | ⟨l', m', n'⟩) h
  all_goals
    have h₁ : (weylIndex _).1 = (weylIndex _).1 := congrArg (fun t : WeylIndex => t.1) h
    have h₂ : ((weylIndex _).2.1 : ℕ) = (weylIndex _).2.1 :=
      congrArg (fun t : WeylIndex => (t.2.1 : ℕ)) h
    have h₃ : ((weylIndex _).2.2 : ℕ) = (weylIndex _).2.2 :=
      congrArg (fun t : WeylIndex => (t.2.2 : ℕ)) h
    simp only [weylIndex] at h₁ h₂ h₃
  · obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ m = m' ∧ n = n' := by omega
    rfl
  · omega
  · omega
  · obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ m = m' ∧ n = n' := by omega
    rfl

/-- The matrix coefficient in row `j` and column `k` of `V(N)` with `j + k ≤ N` belongs to the
monomial `c ^ j a ^ (N - j - k) b ^ k`. -/
theorem weylIndex_inl_of_le (t : WeylIndex) (h : (t.2.1 : ℕ) + t.2.2 ≤ t.1) :
    weylIndex (Sum.inl ((t.2.1 : ℕ), t.1 - t.2.1 - t.2.2, (t.2.2 : ℕ))) = t :=
  weylIndex_ext (by simp only [weylIndex]; omega) rfl rfl

/-- The matrix coefficient in row `j` and column `k` of `V(N)` with `N < j + k` belongs to the
monomial `c ^ (N - k) d ^ (j + k - N) b ^ (N - j)`. -/
theorem weylIndex_inr_of_lt (t : WeylIndex) (h : t.1 < (t.2.1 : ℕ) + t.2.2) :
    weylIndex (Sum.inr (t.1 - t.2.2, (t.2.1 : ℕ) + t.2.2 - t.1 - 1, t.1 - t.2.1)) = t := by
  have h₁ := t.2.1.isLt
  have h₂ := t.2.2.isLt
  exact weylIndex_ext (by simp only [weylIndex]; omega) (by simp only [weylIndex]; omega)
    (by simp only [weylIndex]; omega)

/-- Every matrix coefficient of a module `V(N)` belongs to exactly one monomial. -/
theorem weylIndex_bijective : Function.Bijective weylIndex :=
  ⟨weylIndex_injective, fun t => (le_or_gt ((t.2.1 : ℕ) + t.2.2) t.1).elim
    (fun h => ⟨_, weylIndex_inl_of_le t h⟩) fun h => ⟨_, weylIndex_inr_of_lt t h⟩⟩

end ComparisonTheorems.KashiwaraBasis
