/-
Bounding by pairing with cocycles mod 2.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cocycle

/-!
# Bounding by pairings

An edge function mod 2 whose pairing with every cocycle vanishes is the boundary of a sum of
triangles: the step in `Canon.TriangleSurface.isAcyclic_of_cocycles`, for a single edge function.

## Main results

* `LowDimensionalTopology.Tower.exists_coboundary_of_pairing`.

This file contains auxiliary lemmas only.
-/

open Finset Canon.TriangleSurface

namespace LowDimensionalTopology.Tower

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- An edge function with zero pairing with every cocycle is the boundary of a sum of
triangles. -/
theorem exists_coboundary_of_pairing {z : Finset α → ZMod 2}
    (hz : ∀ c : Finset α → ZMod 2, (∀ t ∈ T, ∑ e ∈ t.powersetCard 2, c e = 0) →
      ∑ e ∈ edges T, z e * c e = 0) :
    ∃ R : Finset α → ZMod 2, ∀ e ∈ edges T, coboundary T R e = z e := by
  classical
  let L : (Finset α → ZMod 2) →ₗ[ZMod 2] (edges T → ZMod 2) :=
    { toFun := fun R e => coboundary T R e.1
      map_add' := fun R S => funext fun e => by simp [coboundary, sum_add_distrib]
      map_smul' := fun r R => funext fun e => by simp [coboundary, mul_sum] }
  suffices h : (fun e : edges T => z e.1) ∈ LinearMap.range L by
    obtain ⟨R, hR⟩ := h
    exact ⟨R, fun e he => congrFun hR ⟨e, he⟩⟩
  by_contra hnot
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let c : Finset α → ZMod 2 := fun e =>
    if he : e ∈ edges T then f (Pi.single ⟨e, he⟩ 1) else 0
  have hfc : ∀ y : edges T → ZMod 2, f y = ∑ e : edges T, y e * c e.1 := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [show (Pi.single e (y e) : edges T → ZMod 2) = y e • Pi.single e 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    simp [c, e.2]
  have hcoc : ∀ t ∈ T, ∑ e ∈ t.powersetCard 2, c e = 0 := by
    intro t ht
    have h0 : f (L (Pi.single t 1)) = 0 := by
      have := Submodule.mem_map_of_mem (f := f) (LinearMap.mem_range_self L (Pi.single t 1))
      rwa [hf, Submodule.mem_bot] at this
    rw [hfc] at h0
    rw [powersetCard_two_eq_filter ht, sum_filter, ← sum_coe_sort (edges T)]
    refine Eq.trans (sum_congr rfl fun e _ => ?_) h0
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, coboundary, Pi.single_apply, sum_ite_eq',
      mem_filter, ht, true_and, ite_mul, one_mul, zero_mul]
  refine hfz ?_
  rw [hfc, sum_coe_sort (edges T) fun e => z e * c e]
  exact hz c hcoc

end LowDimensionalTopology.Tower
