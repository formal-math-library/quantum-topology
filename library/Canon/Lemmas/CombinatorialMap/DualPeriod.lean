import Canon.CombinatorialMap.Basic

/-!
# The dual of a combinatorial map, four times

The dual of the dual of a combinatorial map is the map with every dart renamed to the other end
of its edge. So taking the dual four times gives the map back, and every combinatorial map is
the dual of a combinatorial map.

## Main results

* `CombinatorialMapB.dual_dual_dual_dual`: the fourth dual of a map is the map.
* `CombinatorialMapB.exists_dual_eq`: every combinatorial map is a dual map.
* `CombinatorialMapB.HasGenus.dual`: the dual of a map of genus `g` has genus `g`.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D]

/-- The dual of the dual of the dual of the dual of a combinatorial map is the map itself. -/
theorem dual_dual_dual_dual (M : CombinatorialMapB D V E F) : M.dual.dual.dual.dual = M := by
  have hflip : M.flip * M.flip = 1 := Equiv.ext fun d => M.flip_flip d
  have hinv : M.flip⁻¹ = M.flip := inv_eq_of_mul_eq_one_left hflip
  have hrot : (((M.rot⁻¹ * M.flip)⁻¹ * M.flip)⁻¹ * M.flip)⁻¹ * M.flip = M.rot := by
    simp only [mul_inv_rev, inv_inv, hinv, mul_assoc, hflip, mul_one]
  have hvert : (fun d => M.vert (M.flip (M.flip d))) = M.vert :=
    funext fun d => congrArg M.vert (M.flip_flip d)
  have hface : (fun d => M.face (M.flip (M.flip d))) = M.face :=
    funext fun d => congrArg M.face (M.flip_flip d)
  cases M
  simp only [dual, mk.injEq] at hrot hvert hface ⊢
  exact ⟨hrot, trivial, hvert, trivial, hface⟩

/-- Every combinatorial map is the dual of a combinatorial map. -/
theorem exists_dual_eq (M : CombinatorialMapB D V E F) :
    ∃ Δ : CombinatorialMapB D F E V, Δ.dual = M :=
  ⟨M.dual.dual.dual, M.dual_dual_dual_dual⟩

/-- The dual of a map of genus `g` has genus `g`: it is drawn on the same surface. -/
theorem HasGenus.dual {M : CombinatorialMapB D V E F} {g : ℕ} (h : M.HasGenus g) :
    M.dual.HasGenus g := by
  obtain ⟨hne, hconn, heuler⟩ := h
  refine ⟨hne, fun d d' => ?_, by omega⟩
  obtain ⟨s, hs, hsd⟩ := hconn d d'
  refine ⟨s, ?_, hsd⟩
  refine (Subgroup.closure_le _).2 ?_ hs
  have hflip : M.flip ∈ Subgroup.closure {M.dual.rot, M.dual.flip} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  rintro x (rfl | rfl)
  · have hrot : M.rot⁻¹ * M.flip ∈ Subgroup.closure {M.dual.rot, M.dual.flip} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have := Subgroup.mul_mem _ hrot (Subgroup.inv_mem _ hflip)
    rw [mul_inv_cancel_right] at this
    exact (Subgroup.inv_mem_iff _).1 this
  · exact hflip

end CombinatorialMapB
