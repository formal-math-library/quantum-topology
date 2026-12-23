import Mathlib.Algebra.FreeAlgebra

theorem FreeAlgebra.CompletionSanity.Example.no_square_zero :
    ¬ ∃ t : FreeAlgebra ℤ Unit, t ≠ 0 ∧ t ^ 2 = 0 :=
  fun ⟨_, ht, ht2⟩ => ht (pow_eq_zero_iff two_ne_zero |>.1 ht2)
