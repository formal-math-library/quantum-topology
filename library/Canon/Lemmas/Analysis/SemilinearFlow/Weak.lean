/-
Solutions in coefficients as weak solutions.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Basic
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm

/-!
# Solutions in coefficients as weak solutions

The equation `v' + D v + B v = f` in the coefficients of a basis is the equation against the finite
combinations of the vectors of the basis.

## Main results

* `SemilinearFlow.isWeak_iff_isSolution`: the two forms agree.
-/

open FarTopology.InstantonClosed.Cylinder (IsSolution IsWeak)
open scoped RealInnerProductSpace

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {B : ℝ → H →L[ℝ] H} {f v : ℝ → H}

/-- **Weak solutions** against finite combinations of the basis are solutions in coefficients. -/
theorem isWeak_iff_isSolution :
    IsWeak (Finsupp.linearCombination ℝ b) (Finsupp.linearCombination ℝ fun k => lam k • b k)
      B f v ↔ IsSolution b lam (fun t => f t - B t (v t)) v := by
  refine ⟨fun h k t => ?_, fun h φ t => ?_⟩
  · have h1 := h (Finsupp.single k 1) t
    simp only [Finsupp.linearCombination_single, one_smul, real_inner_smul_right,
      real_inner_comm (b k)] at h1
    refine h1.congr_deriv ?_
    rw [inner_sub_right]
    ring
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, real_inner_smul_right,
      ← Finset.sum_sub_distrib]
    refine HasDerivAt.fun_sum fun k _ => ?_
    simp only [real_inner_comm (b k)]
    refine ((h k t).const_mul (φ k)).congr_deriv ?_
    rw [inner_sub_right]
    ring

end SemilinearFlow
