/-
Small parts of the diagram of a knot with at most six ends arise from one crossing.
-/
import Canon.JonesUnknot.Proofs.Halves.PeeledDiscs
import Canon.Lemmas.Diagram.TenCrossings

/-!
# The table of discs with six ends is complete up to ten crossings

Let a disc cut out a part of a prime diagram of a knot.  If the part has at most six ends and at
most ten crossings, then its code arises from one crossing by adding crossings and clasps, with at
most eight ends, and with at most six from ten crossings on.
-/

open Diagram

namespace RefinedNotions.JonesUnknot.Disc

/-- **Parts of the diagram of a knot with at most six ends and at most ten crossings** grow from one
crossing. -/
theorem growsOver_of_ncard_le_ten {m : ℕ → ℕ} {P : PD} {X : Set P.Crossing} (hP : P.IsPrime)
    (hk : P.numComponentsB = 1) (hX : P.IsDiscPart X) (hX' : Xᶜ.Nonempty) (h6 : P.numOut X ≤ 6)
    (h10 : X.ncard ≤ 10) (hm : ∀ k ≤ 9, 8 ≤ m k) (hm' : 6 ≤ m 10) :
    (single true).GrowsOver m P X := by
  refine hP.induction_of_numOut_le_six hk (p := fun Y => Y.ncard ≤ 10 →
    (single true).GrowsOver m P Y) (fun c _ => growsOver_singleton hP c ?_) ?_ hX.nonempty hX' h6
      (Or.inl h10) h10
  · obtain ⟨x, hx⟩ := hX.nonempty
    obtain ⟨y, hy⟩ := hX'
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff, Set.eq_univ_iff_forall] at h
    exact hy ((h y).trans (h x).symm ▸ hx)
  · intro Y U hY hY' h8 h9 hU hne hU2 hU4 hYU hYU8 h h1
    refine (h ((Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans h1)).of_sdiff
      (IsGrown.single (m := 4) true) hP hY hY' h8 hU hne hU2 hU4 hYU hYU8 ?_
      fun _ => hm _ (by omega)
    rcases h1.lt_or_eq with h2 | h2
    · exact h8.trans (hm _ (by omega))
    · rw [h2]
      exact (h9 (by omega)).1.trans hm'

end RefinedNotions.JonesUnknot.Disc
