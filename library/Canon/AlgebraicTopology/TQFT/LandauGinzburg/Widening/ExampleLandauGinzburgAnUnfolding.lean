import Canon.AlgebraicTopology.TQFT.LandauGinzburg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace LandauGinzburgAnUnfolding

open Polynomial

/-- For `W = x³/3 + x` (parameters `a = (0, 1, 0)`) over any field of characteristic zero,
`W' = x² + 1`.
Catalogue: qt-con-unfolding-miniversal-deformation-of-an-a-n-singularity. -/
theorem derivative_anUnfolding_two_X {K : Type*} [Field K] [CharZero K] :
    derivative (anUnfolding 2 ![0, 1, 0] : K[X]) = X ^ 2 + C 1 := by
  have hW : (anUnfolding 2 ![0, 1, 0] : K[X]) = C (3 : K)⁻¹ * X ^ 3 + X := by
    simp [anUnfolding, Fin.sum_univ_succ]
    norm_num
  rw [hW, derivative_add, derivative_C_mul_X_pow, derivative_X]
  norm_num

/-- On the source's regime (over `ℂ`) the unfolding
`W = x³/3 + x` has two critical points: `W'` has two roots, counted with multiplicity.
Catalogue: qt-con-unfolding-miniversal-deformation-of-an-a-n-singularity. -/
theorem card_roots_derivative_anUnfolding_two_complex :
    (derivative (anUnfolding 2 ![0, 1, 0] : ℂ[X])).roots.card = 2 := by
  rw [derivative_anUnfolding_two_X, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_add_C]

/-- Outside the source's setting (over `ℝ`, a field of
characteristic zero that is not `ℂ`) the same unfolding `W = x³/3 + x` has no critical point:
`W' = x² + 1` has no real root.
Catalogue: qt-con-unfolding-miniversal-deformation-of-an-a-n-singularity. -/
theorem roots_derivative_anUnfolding_two_real :
    (derivative (anUnfolding 2 ![0, 1, 0] : ℝ[X])).roots = 0 := by
  rw [derivative_anUnfolding_two_X]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have h := (mem_roots'.mp hx).2
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at h
  nlinarith [sq_nonneg x]

/-- Outside the source's setting (`n = 0`): the Jacobian ideal
`(W')` of the unfolding is the unit ideal.
Catalogue: qt-con-unfolding-miniversal-deformation-of-an-a-n-singularity. -/
theorem span_derivative_anUnfolding_zero (a : Fin 1 → ℂ) :
    Ideal.span {derivative (anUnfolding 0 a)} = ⊤ := by
  have h : derivative (anUnfolding 0 a) = 1 := by
    simp [anUnfolding]
  rw [h, Ideal.span_singleton_one]

end LandauGinzburgAnUnfolding

end
