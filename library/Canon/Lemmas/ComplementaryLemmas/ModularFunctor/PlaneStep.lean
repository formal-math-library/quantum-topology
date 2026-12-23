/-
Points of a plane that are not in the interior of a subset.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Steps out of a subset of a plane

* `ComplementaryLemmas.notMem_interior_of_step`: a point from which small steps in one direction lead out
  of a subset of the plane is not in the interior of the subset.
-/

open Set Topology

namespace ComplementaryLemmas

/-- A point from which small steps in a direction parallel to the plane lead out of a set is not in
the interior of the set in the plane. -/
theorem notMem_interior_of_step {S : Set {y : Fin 4 → ℝ // ∑ i, y i = 1}}
    {y : {y : Fin 4 → ℝ // ∑ i, y i = 1}} {d : Fin 4 → ℝ} (hd : ∑ i, d i = 0)
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ S, (z : Fin 4 → ℝ) ≠ y + r • d) : y ∉ interior S := by
  intro hy
  let f (r : ℝ) : {y : Fin 4 → ℝ // ∑ i, y i = 1} :=
    ⟨y + r • d, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hd, y.2]⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : f 0 = y := Subtype.ext (by simp [f])
  have : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∈ interior S :=
    (hf.tendsto 0).eventually (isOpen_interior.mem_nhds (h0 ▸ hy)) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr'⟩ := (this.and (Ioo_mem_nhdsGT one_pos)).exists
  exact h r hr' _ (interior_subset hr) rfl

end ComplementaryLemmas
