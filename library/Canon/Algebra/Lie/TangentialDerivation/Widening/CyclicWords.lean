import Canon.Algebra.Lie.TangentialDerivation
import Mathlib.Algebra.Ring.Int.Field

example : ¬ IsField ℤ ∧ (0 : AlekseevTorossian.CyclicWords ℤ 2) = 0 :=
  ⟨Int.not_isField, rfl⟩
