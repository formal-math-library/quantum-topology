/-
Index bookkeeping for the linearisation of a gauge theoretic equation.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation

/-!
# The dimension of the kernel of a regular linearisation

A compact perturbation of a Fredholm operator has the same index.  Where it is onto, as a regular
linearisation is, its kernel therefore has that index as dimension.

## Main results

* `ParametrisedTransversality.finrank_ker_of_add_compact`: the dimension of the kernel.
-/

open Module
open ContinuousLinearMap (IsFredholm)

namespace ParametrisedTransversality

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A compact perturbation of a Fredholm operator is Fredholm and, where it is onto, its kernel
has as dimension the index of the operator perturbed. -/
theorem finrank_ker_of_add_compact {u T : X →L[ℝ] Y} (hu : IsFredholm u)
    (hK : IsCompactOperator (T - u)) :
    IsFredholm T ∧ T.toLinearMap.index = u.toLinearMap.index ∧
      (Function.Surjective T →
        FiniteDimensional ℝ T.ker ∧ (finrank ℝ T.ker : ℤ) = u.toLinearMap.index) := by
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_add_compact hu hK
  rw [add_sub_cancel] at h1 h2
  refine ⟨h1, h2, fun hs => ⟨h1.finite_ker, ?_⟩⟩
  rw [← h2, LinearMap.index_of_surjective (f := T.toLinearMap) hs]

end ParametrisedTransversality
