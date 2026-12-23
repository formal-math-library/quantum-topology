import Canon.Algebra.BigOperators.Fin

open Finset

/-- `finSigmaFinEquiv ⟨i, l⟩ = n₀ + ⋯ + n_{i-1} + l`.
See more: none (infrastructure, big operators over `Fin`).
Catalogue: infrastructure. -/
theorem finSigmaFinEquiv_val {k : ℕ} {n : Fin k → ℕ} (i : Fin k) (l : Fin (n i)) :
    (finSigmaFinEquiv ⟨i, l⟩ : ℕ) = ∑ a ∈ range i, Fin.extendByZero n a + l := by
  rw [finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range (Fin.extendByZero n)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.extendByZero, a.2.trans i.2, ↓reduceDIte]
  rfl

/-- `Fin.extendByZero g` at the value of `finSigmaFinEquiv ⟨i, l⟩`.
See more: none (infrastructure, big operators over `Fin`).
Catalogue: infrastructure. -/
theorem Fin.extendByZero_finSigmaFinEquiv {k : ℕ} {n : Fin k → ℕ} (g : Fin (∑ i, n i) → ℕ)
    (i : Fin k) (l : Fin (n i)) :
    extendByZero g (∑ a ∈ range i, extendByZero n a + l) = g (finSigmaFinEquiv ⟨i, l⟩) := by
  rw [← finSigmaFinEquiv_val, extendByZero_val]

/-- Summing over the first `s₀ + ⋯ + s_{i-1}` numbers, block by block.
See more: none (infrastructure, big operators over `Fin`).
Catalogue: infrastructure. -/
theorem Finset.sum_range_blocks (f s : ℕ → ℕ) (i : ℕ) :
    ∑ n ∈ range (∑ a ∈ range i, s a), f n =
      ∑ a ∈ range i, ∑ b ∈ range (s a), f (∑ c ∈ range a, s c + b) := by
  induction i with
  | zero => simp only [range_zero, sum_empty]
  | succ i ih => rw [sum_range_succ, Finset.sum_range_add, ih, sum_range_succ]

/-- An equivalence `Fin a ≃ Fin b` preserving values is the cast `finCongr`.
See more: none (infrastructure, big operators over `Fin`).
Catalogue: infrastructure. -/
theorem Fin.equiv_eq_finCongr {a b : ℕ} (E : Fin a ≃ Fin b) (h : a = b)
    (hE : ∀ x, (E x : ℕ) = x) : E = finCongr h :=
  Equiv.ext fun x => Fin.ext (hE x)
