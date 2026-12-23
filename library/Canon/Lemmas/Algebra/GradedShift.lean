import Canon.Algebra.GradedBimod.GradedHom
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Shifting a decomposition indexed by the integers

The pieces of a decomposition indexed by the integers, renumbered by a shift, still decompose.
-/

namespace GradedBimod

/-- If the family `ℳ` decomposes `M`, so does the shifted family, whose piece of degree `d` is
the piece of degree `d + n` of `ℳ`. -/
theorem isInternal_shift_ofClass {M σ : Type*} [AddCommGroup M] [SetLike σ M]
    [AddSubgroupClass σ M] (ℳ : ℤ → σ) [DirectSum.Decomposition ℳ] (n : ℤ) :
    DirectSum.IsInternal (shift (fun d => AddSubgroup.ofClass (ℳ d)) n) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hx
    refine DFinsupp.ext fun d => Subtype.ext ?_
    have h1 : ∑ i ∈ DFinsupp.support x, (DirectSum.decompose ℳ (x i : M) (d + n) : M) = 0 := by
      have h0 := congrArg (fun y => (DirectSum.decompose ℳ y (d + n) : M)) hx
      simpa only [DirectSum.decompose_sum, DirectSum.sum_apply,
        AddSubmonoidClass.coe_finsetSum, DirectSum.decompose_zero,
        DirectSum.zero_apply, ZeroMemClass.coe_zero] using h0
    rw [Finset.sum_eq_single d] at h1
    · rwa [DirectSum.decompose_of_mem_same ℳ (x d).2] at h1
    · intro d' _ hd'
      exact DirectSum.decompose_of_mem_ne ℳ (x d').2 (by simpa using hd')
    · intro hd
      rw [DFinsupp.notMem_support_iff] at hd
      rw [hd]
      simp
  · intro x
    rw [← AddMonoidHom.mem_range, ← DirectSum.sum_support_decompose ℳ x]
    refine sum_mem fun i _ => ?_
    exact ⟨DirectSum.of _ (i - n) ⟨_, by
      change (DirectSum.decompose ℳ x i : M) ∈ ℳ (i - n + n)
      rw [sub_add_cancel]
      exact SetLike.coe_mem _⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩

end GradedBimod
