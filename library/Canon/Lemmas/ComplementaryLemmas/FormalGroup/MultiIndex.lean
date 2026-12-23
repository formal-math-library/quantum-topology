import Mathlib.Data.Finsupp.SMul

/-!
# Quotients of multi-indices

The multi-index `n / k`, for a number `k` that divides every entry of `n`.
-/

noncomputable section

namespace ComplementaryLemmas.FunctionalEquation

variable {τ : Type*}

/-- The quotient `n / k` of a multi-index, entry by entry. -/
def quot (k : ℕ) (n : τ →₀ ℕ) : τ →₀ ℕ := n.mapRange (· / k) (Nat.zero_div k)

/-- `k (n / k) = n` if `k` divides every entry of `n`. -/
theorem smul_quot {k : ℕ} {n : τ →₀ ℕ} (h : ∀ j, k ∣ n j) : k • quot k n = n :=
  Finsupp.ext fun j ↦ by
    rw [Finsupp.smul_apply, quot, Finsupp.mapRange_apply, smul_eq_mul, Nat.mul_div_cancel' (h j)]

/-- `(k n) / k = n`. -/
theorem quot_smul {k : ℕ} (hk : k ≠ 0) (n : τ →₀ ℕ) : quot k (k • n) = n :=
  Finsupp.ext fun j ↦ by
    rw [quot, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]

/-- If `k` divides every entry of `n`, then `n = k • m` for some `m`. -/
theorem exists_smul_eq {k : ℕ} {n : τ →₀ ℕ} (h : ∀ j, k ∣ n j) : ∃ m : τ →₀ ℕ, n = k • m :=
  ⟨quot k n, (smul_quot h).symm⟩

end ComplementaryLemmas.FunctionalEquation
