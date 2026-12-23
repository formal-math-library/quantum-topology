/-
A continuous family of bilinear forms on a finite-dimensional inner product space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous families of bilinear forms

On a finite-dimensional real inner product space `V` every bilinear form `B` is `⟪S ·, ·⟫` for a
linear operator `S`.  If the values `B x v w` of a family of bilinear forms are continuous in a
parameter `x`, the operators `S x` can be chosen continuous in `x`.

## Main result

* `InnerProductSpace.exists_continuousOn_inner_eq`: the continuous family of operators.
-/

open scoped InnerProductSpace

namespace InnerProductSpace

variable {X : Type*} [TopologicalSpace X] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A family of bilinear forms `B x` on a finite-dimensional inner product space whose values
`B x v w` are continuous in `x` is represented by a continuous family of operators `S x`:
`⟪S x v, w⟫ = B x v w`. -/
theorem exists_continuousOn_inner_eq {B : X → V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {s : Set X}
    (hB : ∀ v w, ContinuousOn (fun x ↦ B x v w) s) :
    ∃ S : X → V →L[ℝ] V, ContinuousOn S s ∧ ∀ x v w, ⟪S x v, w⟫_ℝ = B x v w := by
  let b := stdOrthonormalBasis ℝ V
  refine ⟨fun x ↦ ∑ i, (LinearMap.toContinuousLinearMap ((B x).flip (b i))).smulRight (b i),
    ?_, fun x v w ↦ ?_⟩
  · rw [continuousOn_clm_apply]
    intro v
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply]
    exact continuousOn_finsetSum _ fun i _ ↦ (hB v (b i)).smul continuousOn_const
  · simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, sum_inner, inner_smul_left,
      RCLike.conj_to_real]
    have h := congrArg (B x v) (b.sum_repr' w)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end InnerProductSpace
