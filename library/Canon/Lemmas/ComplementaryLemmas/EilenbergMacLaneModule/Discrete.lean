import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Lifting
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Loops
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The tower of the iterated deloopings of a discrete module

A module `M` over a commutative ring `k` has the norm that is one outside zero. Its iterated
deloopings form a tower of complete normed modules with small paths, and the unions of the iterated
loop spaces of this tower are topological modules over the discrete ring `k`.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.DiscreteNorm X`: the module with the norm that is one outside zero.
* `ComplementaryLemmas.EilenbergMacLane.tower k M`: the tower of the iterated deloopings.
-/

universe u

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- A ring or a module with the norm that is one outside zero. -/
def DiscreteNorm (X : Type u) : Type u := X

variable {k M : Type u} [CommRing k] [AddCommGroup M] [Module k M]

open Classical in
instance : NormedCommRing (DiscreteNorm k) where
  __ := (1 : RingNorm k).toNormedRing
  mul_comm := mul_comm (G := k)

open Classical in
instance : NormedAddCommGroup (DiscreteNorm M) := (1 : AddGroupNorm M).toNormedAddCommGroup

instance : Module (DiscreteNorm k) (DiscreteNorm M) := ‹Module k M›

theorem norm_scalar {a : DiscreteNorm k} (h : a ≠ 0) : ‖a‖ = 1 := if_neg h

theorem norm_of_ne_zero {x : DiscreteNorm M} (h : x ≠ 0) : ‖x‖ = 1 := if_neg h

theorem norm_scalar_le (a : DiscreteNorm k) : ‖a‖ ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [norm_zero]
    exact zero_le_one
  · exact (norm_scalar h).le

theorem eq_zero_of_norm_lt {x : DiscreteNorm M} (h : ‖x‖ < 1) : x = 0 :=
  not_not.1 fun hx => h.ne (norm_of_ne_zero hx)

instance : IsBoundedSMul (DiscreteNorm k) (DiscreteNorm M) := .of_norm_smul_le fun a x => by
  rcases eq_or_ne (a • x) 0 with h | h
  · rw [h, norm_zero]
    positivity
  · rw [norm_of_ne_zero h, norm_scalar fun h' => h (by rw [h', zero_smul]),
      norm_of_ne_zero fun h' => h (by rw [h', smul_zero]), one_mul]

instance : DiscreteUniformity (DiscreteNorm M) := by
  refine discreteUniformity_iff_setRelId_mem_uniformity.2 ?_
  filter_upwards [Metric.dist_mem_uniformity one_pos] with q hq
  exact sub_eq_zero.1 (eq_zero_of_norm_lt (by rwa [← dist_eq_norm]))

theorem hasSmallPaths_discreteNorm : HasSmallPaths (DiscreteNorm M) := fun D F i hD hF hi => by
  refine ⟨1, 1, one_pos, zero_le_one, fun x _ _ hx => ⟨0, .zero, fun _ => rfl, fun t _ => ?_, ?_⟩⟩
  · exact (eq_zero_of_norm_lt ((x.norm_coe_le_norm t).trans_lt hx)).symm
  · rw [norm_zero]
    positivity

variable (k M)

/-- The iterated deloopings of a module. -/
def levels : ℕ → NMod (DiscreteNorm k)
  | 0 => ⟨DiscreteNorm M⟩
  | m + 1 => ⟨Delooping (DiscreteNorm k) (levels m).carrier⟩

/-- The tower of the iterated deloopings of a module. -/
def tower : LoopTower (DiscreteNorm k) where
  level := levels k M
  loop m := loop (DiscreteNorm k) (levels k M m).carrier
  loop_zero _ := loop_zero
  loop_one _ := loop_one
  norm_loop_le _ := norm_loop_apply_le
  norm_loop_mid _ := norm_loop_mid

theorem hasSmallPaths_level (m : ℕ) : HasSmallPaths (levels k M m).carrier := by
  induction m with
  | zero => exact hasSmallPaths_discreteNorm (M := M)
  | succ m ih => exact HasSmallPaths.delooping (k := DiscreteNorm k) ih

instance (n : ℤ) : ContinuousConstSMul (DiscreteNorm k) ((tower k M).Space n) :=
  ⟨fun a => LoopTower.continuous_const_smul_of_norm_le (norm_scalar_le a)⟩

end ComplementaryLemmas.EilenbergMacLane
