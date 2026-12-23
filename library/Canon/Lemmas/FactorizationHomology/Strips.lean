/-
The complement in the plane of the vertical lines through the integers.
-/
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The open strips of the plane

The complement in the plane of the lines `x = k`, `k` an integer, is an open subset with
infinitely many components: the integer part of the first coordinate is a continuous map from
it onto the integers.
-/

universe u

open Set Topology

namespace FactorizationHomology

namespace Surface

/-- The complement in the plane of the vertical lines `x = k`, `k` an integer: the disjoint
union of the open strips `k < x < k + 1`. -/
noncomputable def strips (s : Bool) : TopologicalSpace.Opens (Surface.plane.{u} s) :=
  ⟨{p | (planeHomeo s p).1 ∉ range ((↑) : ℤ → ℝ)},
    (Real.isClosed_range_intCast.preimage
      (continuous_fst.comp (planeHomeo s).continuous)).isOpen_compl⟩

/-- The strip of a point of the complement of the lines `x = k`: the integer part of its first
coordinate, a continuous map to the integers. -/
theorem continuous_floor_strips (s : Bool) :
    Continuous fun p : strips.{u} s => ⌊(planeHomeo s p.1).1⌋ := by
  rw [continuous_discrete_rng]
  intro k
  have h : (fun p : strips.{u} s => ⌊(planeHomeo s p.1).1⌋) ⁻¹' {k} =
      (fun p : strips.{u} s => (planeHomeo s p.1).1) ⁻¹' Ioo (k : ℝ) (k + 1) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_Ioo, Int.floor_eq_iff]
    refine ⟨fun hp => ⟨lt_of_le_of_ne hp.1 fun heq => p.2 ⟨k, heq⟩, hp.2⟩,
      fun hp => ⟨hp.1.le, hp.2⟩⟩
  rw [h]
  exact isOpen_Ioo.preimage
    (continuous_fst.comp ((planeHomeo s).continuous.comp continuous_subtype_val))

/-- Every integer is the integer part of the first coordinate of a point of the complement of
the lines `x = k`: there are infinitely many strips. -/
theorem range_floor_strips (s : Bool) :
    range (fun p : strips.{u} s => ⌊(planeHomeo s p.1).1⌋) = univ := by
  refine eq_univ_of_forall fun k => ?_
  have hk : (planeHomeo.{u} s).symm ((k : ℝ) + 1 / 2, 0) ∈ strips.{u} s := by
    rintro ⟨m, hm⟩
    rw [Homeomorph.apply_symm_apply] at hm
    have h4 : (2 * m : ℝ) = 2 * k + 1 := by
      change (m : ℝ) = k + 1 / 2 at hm
      linarith
    have h5 : 2 * m = 2 * k + 1 := by exact_mod_cast h4
    omega
  refine ⟨⟨_, hk⟩, ?_⟩
  change ⌊(planeHomeo.{u} s ((planeHomeo s).symm ((k : ℝ) + 1 / 2, 0))).1⌋ = k
  rw [Homeomorph.apply_symm_apply, Int.floor_eq_iff]
  constructor <;> norm_num

end Surface

end FactorizationHomology
