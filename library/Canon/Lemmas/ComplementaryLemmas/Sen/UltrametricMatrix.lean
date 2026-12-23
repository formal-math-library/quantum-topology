import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Matrices over an ultrametric field

With the largest norm of an entry they form an ultrametric normed algebra.
-/

namespace ComplementaryLemmas.Sen

variable {n 𝕜 C : Type*} [Fintype n] [DecidableEq n] [NormedField 𝕜] [NormedField C]
  [IsUltrametricDist C] [NormedAlgebra 𝕜 C]

section

attribute [local instance] Matrix.normedAddCommGroup

omit [DecidableEq n] in
/-- The largest norm of an entry is submultiplicative. -/
theorem norm_matrix_mul_le (M N : Matrix n n C) : ‖M * N‖ ≤ ‖M‖ * ‖N‖ := by
  have h := mul_nonneg (norm_nonneg M) (norm_nonneg N)
  refine (Matrix.norm_le_iff h).2 fun i j => ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M)
    (Matrix.norm_entry_le_entrywise_sup_norm N) (norm_nonneg _) (norm_nonneg _)

end

variable (n C) in
/-- The normed ring of matrices over an ultrametric field; the norm of a matrix is the largest norm
of an entry. -/
@[reducible] def matrixNormedRing : NormedRing (Matrix n n C) :=
  { Matrix.normedAddCommGroup, Matrix.instRing with norm_mul_le := norm_matrix_mul_le }

attribute [local instance] matrixNormedRing

variable (n 𝕜 C) in
/-- Matrices over an ultrametric field form a normed algebra. -/
@[reducible] def matrixNormedAlgebra : NormedAlgebra 𝕜 (Matrix n n C) where
  norm_smul_le r M := Matrix.normedSpace.norm_smul_le r M

/-- The norm of matrices is ultrametric. -/
theorem isUltrametricDist_matrix : IsUltrametricDist (Matrix n n C) :=
  inferInstanceAs (IsUltrametricDist (n → n → C))

/-- Matrices over a complete field form a complete space. -/
theorem completeSpace_matrix [CompleteSpace C] : CompleteSpace (Matrix n n C) :=
  inferInstanceAs (CompleteSpace (n → n → C))

end ComplementaryLemmas.Sen
