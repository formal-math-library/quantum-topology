/-
The essential circles of a state of an annular diagram separate the two ends of the annulus.
-/
import Canon.Lemmas.Diagram.AnnularWeight

/-!
# Essential circles

A circle in a surface is trivial if it bounds a disc there.  In the annulus, the sphere without the
points `X` and `O`, this is the case when `X` and `O` lie on the same side of the circle.  The
library calls a circle essential if a path from `X` to `O` meets it an odd number of times.

* `Checks.EssentialCircles.exists_isSideFunction`: every circle of a state has two sides.
* `Checks.EssentialCircles.isEssential_iff_side_ne`: the two agree.
-/

open Diagram

namespace Checks.EssentialCircles

variable {A : AnnularPD} {s : A.toPD.State} {C : A.toPD.Circle s}

/-- The sides of a circle `C` of a state: a function on the sides of the arcs that is constant along
the faces and changes exactly across the arcs of `C`. -/
structure IsSideFunction (C : A.toPD.Circle s) (g : A.toPD.Side → ZMod 2) : Prop where
  /-- The function is constant along every face. -/
  eq_of_sameFace : ∀ a b, A.toPD.SameFace a b → g a = g b
  /-- The function changes across an arc when the arc belongs to the circle. -/
  otherSide : ∀ a, g (A.toPD.otherSide a) =
    g a + if A.toPD.circleOf s (A.toPD.sideEdge a) = C then 1 else 0

/-- Every circle has two sides. -/
theorem exists_isSideFunction (C : A.toPD.Circle s) : ∃ g, IsSideFunction C g := by
  obtain ⟨g, h1, h2, -⟩ := A.exists_side s C
  exact ⟨g, h1, h2⟩

/-- **A circle is essential exactly when `X` and `O` lie on different sides of it.**  The path from
`X` to `O` meets the piece of the diagram to which the circle `C` belongs first at `i` and last at
`j`, so that `X` lies in the face of this piece from which the path comes at `i`, and `O` in the
face into which it passes at `j`. -/
theorem isEssential_iff_side_ne {g : A.toPD.Side → ZMod 2} (hg : IsSideFunction C g)
    {a : A.toPD.Side} (ha : A.toPD.circleOf s (A.toPD.sideEdge a) = C) {i j : Fin A.gamma.length}
    (hi : A.toPD.SamePiece a (A.gamma.get i)) (hj : A.toPD.SamePiece a (A.gamma.get j))
    (hij : ∀ t, A.toPD.SamePiece a (A.gamma.get t) → i ≤ t ∧ t ≤ j) :
    A.IsEssential s C ↔ g (A.gamma.get i) ≠ g (A.toPD.otherSide (A.gamma.get j)) := by
  classical
  set W := A.faceWalk s (A.gamma.get i) with hW
  have hget (t : Fin A.gamma.length) : W.h t = A.gamma.get t :=
    List.getD_eq_getElem _ _ t.isLt
  -- all meetings with the circle are meetings with its piece
  have hpa (t : ℕ) (ht : W.circ (W.h t) = C) : W.piece a = W.piece (W.h t) :=
    W.piece_of_circ _ _ (ha.trans ht.symm)
  have hpi : W.piece a = W.piece (W.h i) := by
    rw [hget]; exact (A.samePiece_iff _ _).1 hi
  have hother (t : ℕ) : g (W.other (W.h t)) = g (W.h t) + W.hit C t := hg.otherSide _
  -- the side function along the path
  have key (m : ℕ) (him : (i : ℕ) ≤ m) (hm : m < W.n) (hp : W.piece (W.h m) = W.piece a) :
      g (W.h m) = g (W.h i) + ∑ t ∈ Finset.Ico (i : ℕ) m, W.hit C t := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases him.eq_or_lt with rfl | hlt
      · simp
      have hne : ((Finset.Ico (i : ℕ) m).filter fun t => W.piece (W.h t) = W.piece a).Nonempty :=
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hlt⟩, hpi.symm⟩⟩
      obtain ⟨p, hpm, hpmax⟩ := Finset.exists_max_image _ id hne
      rw [Finset.mem_filter, Finset.mem_Ico] at hpm
      obtain ⟨⟨hip, hpm⟩, hpp⟩ := hpm
      have hlast (t : ℕ) (h1 : p < t) (h2 : t < m) : W.piece (W.h t) ≠ W.piece a := fun h =>
        h1.not_ge (hpmax t (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hip.trans h1.le, h2⟩, h⟩))
      have hsame := W.successive p m hpm hm (hpp.trans hp.symm) fun t h1 h2 h =>
        hlast t h1 h2 (h.trans hpp)
      have hzero : ∑ t ∈ Finset.Ico (p + 1) m, W.hit C t = 0 :=
        Finset.sum_eq_zero fun t ht => if_neg fun h =>
          hlast t (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2 (hpa t h).symm
      rw [← hg.eq_of_sameFace _ _ hsame, hother, ih p hpm hip (hpm.trans hm) hpp,
        ← Finset.sum_Ico_consecutive _ hip hpm.le, Finset.sum_eq_sum_Ico_succ_bot hpm, hzero,
        add_zero, add_assoc]
  have hij' : (i : ℕ) ≤ j := (hij i hi).2
  have hcount : (W.count C W.n : ZMod 2) = ∑ t ∈ Finset.Ico (i : ℕ) (j + 1), W.hit C t := by
    rw [W.natCast_count]
    refine (Finset.sum_subset (fun t ht => ?_) fun t ht ht' => if_neg fun h => ht' ?_).symm
    · exact Finset.mem_range.2 ((Nat.lt_succ_iff.1 (Finset.mem_Ico.1 ht).2).trans_lt j.isLt)
    · have htn : t < A.gamma.length := Finset.mem_range.1 ht
      have := hij ⟨t, htn⟩ ((A.samePiece_iff _ _).2 ((hpa t h).trans (by rw [← hget]; rfl)))
      exact Finset.mem_Ico.2 ⟨this.1, Nat.lt_succ_iff.2 this.2⟩
  have hess : A.IsEssential s C ↔ (W.count C W.n : ZMod 2) ≠ 0 := by
    rw [ZMod.natCast_ne_zero_iff_odd, hW, A.count_faceWalk]
    rfl
  rw [hess, hcount, Finset.sum_Ico_succ_top hij', ← hget, ← hget]
  have hj' : g (A.toPD.otherSide (W.h j)) =
      g (W.h i) + (∑ t ∈ Finset.Ico (i : ℕ) j, W.hit C t + W.hit C j) := by
    rw [← add_assoc, ← key j hij' j.isLt (by rw [hget]; exact ((A.samePiece_iff _ _).1 hj).symm)]
    exact hother j
  rw [hj', ne_eq, ne_eq, left_eq_add]

end Checks.EssentialCircles
