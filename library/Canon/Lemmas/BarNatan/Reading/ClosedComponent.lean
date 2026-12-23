/-
Surfaces in the cylinder with one more closed component.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.Reading.Basic

/-!
# Surfaces with one more closed component

## Main results

* `BarNatan.Reading.IsUnderlying.addClosed`: a surface with one more closed component of genus `g`
  is described by the cobordism with one more closed component of genus `g`.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

namespace BarNatan.Reading

open Underlying (component component_eq closedPieces)

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C C' : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ} {X : Cobordism O O'}

/-- **A surface with one more closed component**. -/
theorem IsUnderlying.addClosed (hX : IsUnderlying b l l' C' X) (hS : IsReading b S O l)
    (hS' : IsReading b S' O' l') (hC : IsSurface b S S' C) (hC' : IsSurface b S S' C')
    (h : C' ⊆ C) (hK : IsConnected (C \ C')) (hKc : IsClosed (C \ C')) {g : ℕ}
    (hg : eulerCharacteristic ↥(C \ C') = 2 - 2 * (g : ℤ)) :
    IsUnderlying b l l' C (X.addClosed g) := by
  have hd : Disjoint C' (C \ C') := disjoint_sdiff_right
  have hU : C' ∪ C \ C' = C := union_sdiff_cancel h
  have hcomp : ∀ x, component C (edge b l l' x) = component C' (edge b l l' x) := fun x => by
    obtain ⟨p, hp⟩ := (isConnected_edge hS hS' x).nonempty
    have hsub := edge_subset hS hS' hC' x
    rw [component_eq (isConnected_edge hS hS' x).isPreconnected (hsub.trans h) hp,
      component_eq (isConnected_edge hS hS' x).isPreconnected hsub hp]
    exact (congrArg (connectedComponentIn · p) hU).symm.trans
      (connectedComponentIn_union_left hC'.isCompact.isClosed hKc hd (hsub hp))
  have hin : C \ C' ⊆ ball 0 1 ×ˢ Ioo 0 1 := by
    rintro ⟨z, t⟩ ⟨hp, hp'⟩
    obtain ⟨hz, ht⟩ := hC.subset hp
    refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 =>
      hp' ((hC'.wall z t h1).2 ((hC.wall z t h1).1 hp))), ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
    · rintro rfl
      exact hp' ((hC'.bottom z).2 ((hC.bottom z).1 hp))
    · rintro rfl
      exact hp' ((hC'.top z).2 ((hC.top z).1 hp))
  have hcl : closedPieces C = insert (C \ C') (closedPieces C') := by
    have h1 := pieces_union hC'.isCompact.isClosed hKc hd
    rw [hU, pieces_of_isConnected hK] at h1
    ext P
    constructor
    · rintro ⟨hP, hP'⟩
      rcases h1.subset hP with hP | rfl
      exacts [Or.inr ⟨hP, hP'⟩, Or.inl rfl]
    · rintro (rfl | ⟨hP, hP'⟩)
      exacts [⟨h1.symm.subset (Or.inr rfl), hin⟩, ⟨h1.symm.subset (Or.inl hP), hP'⟩]
  refine ⟨fun x y => ?_, fun x => ?_, fun n => ?_⟩
  · rw [hcomp, hcomp]
    exact hX.rel_iff x y
  · rw [hcomp]
    exact hX.euler_eq x
  · have := hC'.locallyConnectedSpace
    have hfin : {P ∈ closedPieces C' | eulerCharacteristic P = 2 - 2 * (n : ℤ)}.Finite :=
      (finite_pieces hC'.isCompact).subset fun P hP => hP.1.1
    have hnot : C \ C' ∉ closedPieces C' := fun hP => by
      obtain ⟨p, hp⟩ := hK.nonempty
      exact hp.2 (subset_of_mem_pieces hP.1 hp)
    change (g ::ₘ X.closed).count n = _
    rw [hcl, Multiset.count_cons, hX.count_closed]
    by_cases hn : n = g
    · subst hn
      rw [if_pos rfl]
      have h1 : {P ∈ insert (C \ C') (closedPieces C') | eulerCharacteristic P = 2 - 2 * (n : ℤ)} =
          insert (C \ C') {P ∈ closedPieces C' | eulerCharacteristic P = 2 - 2 * (n : ℤ)} := by
        ext P
        constructor
        · rintro ⟨rfl | hP, h⟩
          exacts [Or.inl rfl, Or.inr ⟨hP, h⟩]
        · rintro (rfl | hP)
          exacts [⟨Or.inl rfl, hg⟩, ⟨Or.inr hP.1, hP.2⟩]
      rw [h1, ncard_insert_of_notMem (fun h => hnot h.1) hfin]
    · rw [if_neg hn, add_zero]
      congr 1
      ext P
      constructor
      · exact fun hP => ⟨Or.inr hP.1, hP.2⟩
      · rintro ⟨rfl | hP, h⟩
        · omega
        · exact ⟨hP, h⟩

end BarNatan.Reading
