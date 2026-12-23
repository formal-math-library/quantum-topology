/-
The space of the finitely supported real sequences is not complete.
-/
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The finitely supported sequences

The finitely supported real sequences form a dense proper subspace of the space `ℕ → ℝ` of all
real sequences, with the topology of pointwise convergence.  So this subspace is not closed,
and it is a locally convex space that is not complete.
-/

namespace Finsupp

open Filter

open scoped Topology

/-- The finitely supported real sequences are dense in the space of all real sequences. -/
theorem dense_range_lcoeFun :
    Dense ((LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ) : Submodule ℝ (ℕ → ℝ)) :
      Set (ℕ → ℝ)) := by
  intro f
  refine mem_closure_of_tendsto (f := fun n : ℕ => fun i => if i < n then f i else 0)
    (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
  · refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [hn]
  · refine ⟨Finsupp.onFinset (Finset.range n) (fun i => if i < n then f i else 0) ?_, rfl⟩
    intro i hi
    by_contra h
    exact hi (by simp [Finset.mem_range.not.mp h])

/-- The constant sequence `1` is not finitely supported. -/
theorem one_notMem_range_lcoeFun :
    (fun _ : ℕ => (1 : ℝ)) ∉ LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ) := by
  rintro ⟨g, hg⟩
  have hsupp : (g.support : Set ℕ) = Set.univ := by
    ext i
    have hi : g i = 1 := congrFun hg i
    simp [hi]
  exact Set.infinite_univ (hsupp ▸ g.support.finite_toSet)

/-- The space of the finitely supported real sequences, with the topology of pointwise
convergence, is not complete. -/
theorem not_completeSpace_range_lcoeFun :
    ¬ CompleteSpace (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ)) := by
  intro h
  have hc : IsClosed ((LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ) :
      Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ)) :=
    (completeSpace_coe_iff_isComplete.mp h).isClosed
  have hmem : (fun _ : ℕ => (1 : ℝ)) ∈ closure ((LinearMap.range
      (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ) : Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ)) :=
    dense_range_lcoeFun _
  rw [hc.closure_eq] at hmem
  exact one_notMem_range_lcoeFun hmem

end Finsupp
