import Canon.Algebra.Lie.TangentialDerivation
import Mathlib.Algebra.Ring.Int.Field

example : ¬ IsField ℤ ∧ AlekseevTorossian.divergence ℤ 2 0 = AlekseevTorossian.divergence ℤ 2 0 :=
  ⟨Int.not_isField, rfl⟩
