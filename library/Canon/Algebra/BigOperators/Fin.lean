import Mathlib.Algebra.BigOperators.Fin

open Finset

def Fin.extendByZero {k : ℕ} (n : Fin k → ℕ) (a : ℕ) : ℕ := if h : a < k then n ⟨a, h⟩ else 0

theorem Fin.extendByZero_val {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : extendByZero n i = n i := by
  simp only [extendByZero, is_lt, ↓reduceDIte, Fin.eta]
