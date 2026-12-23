/-
The abstract cobordism of a connected surface.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Independence
import Canon.Lemmas.BarNatan.Reading.Basic

/-!
# Connected surfaces

The abstract cobordism that underlies a connected surface with boundary has all its boundary circles
on one component, whose genus the Euler characteristic gives.

## Main results

* `BarNatan.Reading.IsSurface.isUnderlying_gather`
-/

open Set Metric FurtherNotions AlgebraicTopology Finset

noncomputable section

namespace BarNatan.Reading

open Underlying (component closedPieces)

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ}

/-- **A connected surface with boundary** is described by the cobordism in which all circles bound
one component. -/
theorem IsSurface.isUnderlying_gather (hC : IsSurface b S S' C) (hS : IsReading b S O l)
    (hS' : IsReading b S' O' l') (hc : IsConnected C) (x : Port O O') {n : ℕ}
    (hn : eulerCharacteristic C = 2 - 2 * n - circleCount O O' Finset.univ) :
    IsUnderlying b l l' C (Cobordism.gather Finset.univ n) := by
  have hp : ∀ y : Port O O', component C (edge b l l' y) = C := fun y => by
    have h := component_edge_mem_pieces hS hS' hC y
    rwa [pieces_of_isConnected hc] at h
  refine ⟨fun y z => ?_, fun y => ?_, fun g => ?_⟩
  · rw [hp, hp, Cobordism.gather_rel]
    simp
  · have h : (Cobordism.gather Finset.univ n).cls y = (Finset.univ : Finset (Port O O')) :=
      Finset.eq_univ_iff_forall.2 fun z => (Cobordism.mem_cls _).2
        ((Cobordism.gather_rel _ _ _ _).2 (Or.inr ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
    rw [hp, hn, h, Cobordism.gather_genus, if_pos (Finset.mem_univ _)]
  · have h : closedPieces C = ∅ := eq_empty_of_forall_notMem fun P ⟨hP, hP'⟩ => by
      rw [pieces_of_isConnected hc, mem_singleton_iff] at hP
      exact not_component_edge_subset hS hS' hC x ((hp x).trans_subset (hP ▸ hP'))
    rw [h, sep_empty, ncard_empty]
    exact Multiset.count_zero g

end BarNatan.Reading
