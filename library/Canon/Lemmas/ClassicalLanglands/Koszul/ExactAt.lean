import Canon.Lemmas.ClassicalLanglands.Koszul.Symbol.Deriv

/-!
# Exactness of a Koszul complex in one degree

The cochains of the Koszul complex of the operators `f i`, `i ∈ s`, are indexed by the subsets of
`s`. This file defines its exactness in a degree.
-/

namespace Koszul

variable {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The Koszul complex of the operators `f i`, `i ∈ s`, is exact in the degree `p`. -/
def IsExactAt (f : Fin n → Module.End R M) (s : Finset (Fin n)) (p : ℕ) : Prop :=
  ∀ a : Finset (Fin n) → M, (∀ t ⊆ s, t.card ≠ p → a t = 0) → (∀ t ⊆ s, deriv f a t = 0) →
    ∃ c : Finset (Fin n) → M, ∀ t ⊆ s, deriv f c t = a t

end Koszul
