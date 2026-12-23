import Canon.Lemmas.ChordDiagram.Splice

/-!
# One-term relations for chords that join adjacent points

The one-term relations set to zero the chord diagrams with an isolated chord, a chord one of whose
arcs is closed under chords. Some authors only set to zero the diagrams with a chord that joins two
adjacent points of one circle. Modulo the four-term relations this is the same: a foot of an
isolated chord may be moved over the closed arc until it is next to the other foot.

* `ChordDiagram.fourTerm_sup_oneTerm_eq_sup_span_adjacent`: the two subspaces are equal.
-/

open Finsupp

namespace ChordDiagram

variable {k : ℕ}

/-- **One-term relations.** Modulo the four-term relations the diagrams with an isolated chord span
the same subspace as the diagrams with a chord `a` that joins two adjacent points of a circle, that
is, with a Gauss code one of whose words reads `a a v` from a suitable starting point. -/
theorem fourTerm_sup_oneTerm_eq_sup_span_adjacent (R : Type*) [CommRing R] (k : ℕ) :
    fourTerm R k ⊔ oneTerm R k = fourTerm R k ⊔ Submodule.span R
      {x | ∃ (w : Fin k → List ℕ) (hw : IsCode w) (c : Fin k) (a : ℕ) (v : List ℕ),
        w c = a :: a :: v ∧ x = single (OnCircles.mk w hw) 1} := by
  refine le_antisymm (sup_le le_sup_left (Submodule.span_le.2 ?_))
    (sup_le le_sup_left (Submodule.span_le.2 ?_))
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨w, hwD, c, a, s, v, hwc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.1 hD
    obtain ⟨hw, rfl⟩ := OnCircles.exists_mk_of_mem hwD
    -- the code without the first foot of the chord
    have hW : IsCodeMissing (Function.update w c (s ++ a :: v)) a := by
      refine IsCodeMissing.of_isCode_insertAt (c := c) (p := 0) (Nat.zero_le _) ?_
      rw [insertAt, Function.update_self, List.insertIdx_zero, Function.update_idem, ← hwc,
        Function.update_eq_self]
      exact hw
    have h := Space.ofWords_update_slide R hW c s (a :: v) (Function.update_self ..)
      fun z hz _ => hs z hz
    rw [Function.update_idem, Function.update_idem, ← hwc, Function.update_eq_self] at h
    -- the code with the two feet next to each other, begun at the chord
    have hrot : ∀ c', Function.update w c (s ++ a :: a :: v) c' ~r
        Function.update w c (a :: a :: (v ++ s)) c' := fun c' => by
      by_cases hc : c' = c
      · subst hc
        rw [Function.update_self, Function.update_self]
        exact List.isRotated_append
      · rw [Function.update_of_ne hc, Function.update_of_ne hc]
    have hcode : IsCode (Function.update w c (a :: a :: (v ++ s))) := by
      rw [isCode_iff_count] at hw ⊢
      intro x
      convert hw x using 2 <;>
      · rw [count_flat, count_flat]
        refine Finset.sum_congr rfl fun c' _ => ?_
        by_cases hc : c' = c
        · subst hc
          rw [Function.update_self, hwc]
          exact ((List.perm_middle.trans (List.perm_append_comm.cons a)).cons a).symm.count_eq x
        · rw [Function.update_of_ne hc]
    have h1 := (Space.ofWords_of_isRotated R hrot).trans h
    rw [Space.ofWords_of_isCode R hw, Space.ofWords_of_isCode R hcode] at h1
    have h2 := (Submodule.Quotient.eq (fourTerm R k)).1 h1.symm
    rw [SetLike.mem_coe, ← sub_add_cancel (single (OnCircles.mk w hw) (1 : R))
      (single (OnCircles.mk _ hcode) 1)]
    exact add_mem (Submodule.mem_sup_left h2) (Submodule.mem_sup_right (Submodule.subset_span
      ⟨_, hcode, c, a, v ++ s, Function.update_self .., rfl⟩))
  · rintro _ ⟨w, hw, c, a, v, hwc, rfl⟩
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨_, OnCircles.hasIsolatedChord_mk hw (s := []) hwc (by simp), rfl⟩)

end ChordDiagram
