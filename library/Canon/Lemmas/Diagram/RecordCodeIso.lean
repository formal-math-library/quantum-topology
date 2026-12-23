import Canon.Diagram.RecordCode
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Complexity.NatListCode
import Mathlib.Tactic

/-!
# The record word determines an oriented diagram up to relabelling

The record word `Diagram.PD.recordCode` of an oriented diagram lists, crossing by crossing, the
labels of the four edges counterclockwise from the end at which the under strand enters, and the
sign.  It does not hold the place from which the four ends of a crossing are numbered, nor the
directions of the components without crossings.  This file shows that it holds everything else:
two oriented diagrams with one word differ by a renumbering of the ends at each crossing that
carries edges to edges, over strands to over strands and directions to directions.

## Main results

* `Diagram.PD.fst_underIn`, `Diagram.PD.isOver_underIn_eq_false`,
  `Diagram.PD.out_underIn_eq_false`, `Diagram.PD.out_rot_underIn_iff`: a record begins at the
  end of its crossing at which the under strand enters, and its sign is `+1` exactly when the
  over strand leaves at the next end;
* `Diagram.PD.IsoCarrying.of_recordCode_eq`: equal words give a relabelling carrying the
  directions.
-/

/-- Two lists of blocks of one length that agree as lists agree block by block. -/
theorem List.eq_of_flatMap_eq_of_length {α β : Type*} {k : ℕ} {f g : α → List β}
    (hf : ∀ a, (f a).length = k) (hg : ∀ a, (g a).length = k) :
    ∀ {l : List α}, l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hf, hg])
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact List.eq_of_flatMap_eq_of_length hf hg h2 b hb

namespace Diagram

namespace PD

open Computability Complexity

variable (D : PD) (o : D.Orientation)

/-- The record of a crossing begins at a dart of that crossing. -/
theorem fst_underIn (c : D.Crossing) : (D.underIn o c).1 = c := by
  unfold underIn
  split_ifs <;> rfl

/-- The record of a crossing begins on the under strand. -/
theorem isOver_underIn_eq_false (c : D.Crossing) : D.isOver (D.underIn o c) = false := by
  have key : ∀ b : Bool, ((decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b) = !b) ∧
      ((decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == b) = !b) ∧
      ((decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == b) = b) := by decide
  have h0 : D.isOver (c, 0) = !D.oddOver c := (D.isOver_eq c 0).trans (key _).1
  have h1 : D.isOver (c, 1) = D.oddOver c := rfl
  have h2 : D.isOver (c, 2) = !D.oddOver c := (D.isOver_eq c 2).trans (key _).2.1
  have h3 : D.isOver (c, 3) = D.oddOver c := (D.isOver_eq c 3).trans (key _).2.2
  unfold underIn
  cases h : D.oddOver c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
    simp_all

/-- The record of a crossing begins where the under strand enters. -/
theorem out_underIn_eq_false (c : D.Crossing) : o.out (D.underIn o c) = false := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  unfold underIn
  cases h : D.oddOver c <;> split_ifs with h' <;> simp_all

/-- At a crossing, a strand leaves at one end only: two darts of one crossing that lie both on
the over strand or both on the under strand, and at which the strands leave, are equal. -/
theorem eq_of_isOver_eq_of_out {d d' : D.Dart} (hc : d.1 = d'.1)
    (hov : D.isOver d = D.isOver d') (hd : o.out d = true) (hd' : o.out d' = true) : d = d' := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := hc
  rw [D.isOver_eq, D.isOver_eq] at hov
  have key : ∀ (b : Bool) (i j : ZMod 4),
      (decide (i = 1 ∨ i = 3) == b) = (decide (j = 1 ∨ j = 3) == b) → j = i ∨ j = i + 2 := by
    decide
  rcases key _ i j hov with rfl | rfl
  · rfl
  · have h := o.out_opp (c, i)
    rw [hd] at h
    exact absurd (hd'.symm.trans h) (by decide)

/-- The over strand leaves a crossing at the end after the one at which its record begins
exactly when the sign of the crossing is `+1`. -/
theorem out_rot_underIn_iff (c : D.Crossing) :
    o.out (D.rot (D.underIn o c)) = true ↔ D.sign o c = 1 := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have e1 : ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧ ((2 : ZMod 4) + 1 = 3) ∧
      ((3 : ZMod 4) + 1 = 0) := by decide
  unfold sign underIn rot
  cases hb : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;>
    simp_all

/-- Two oriented diagrams on the same crossings with the same records differ by a renumbering of
the four ends at each crossing: the turn `r c` that takes the end at which the under strand enters
the crossing `c` of the first to that end of the second carries edges to edges, over strands to
over strands and directions to directions. -/
theorem exists_turn_of_recordList_eq (edge' : D.Dart → D.Dart)
    (e1' : ∀ d, edge' (edge' d) = d) (e2' : ∀ d, edge' d ≠ d) (ov' : D.Dart → Bool)
    (hr' : ∀ c i, ov' (c, i + 1) = !ov' (c, i)) (l' : ℕ) [Fact (IsPlanarPairing edge')] :
    let D₂ : PD := ⟨D.numCrossings, edge', e1', e2', ov', hr', l'⟩
    ∀ o' : D₂.Orientation, (∀ c, D.recordList o c = D₂.recordList o' c) →
      ∃ r : D.Crossing → ZMod 4,
        (∀ c i, edge' (c, i + r c) =
          ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1)) ∧
        (∀ c i, ov' (c, i + r c) = D.isOver (c, i)) ∧
        ∀ c i, o'.out (c, i + r c) = o.out (c, i) := by
  intro D₂ o' hrec
  let r : D.Crossing → ZMod 4 := fun c => (D₂.underIn o' c).2 - (D.underIn o c).2
  have frame : ∀ c, ∃ s s' : ZMod 4, D.underIn o c = (c, s) ∧ D₂.underIn o' c = (c, s') ∧
      ∀ i, i + r c = s' + (i - s) := by
    intro c
    refine ⟨(D.underIn o c).2, (D₂.underIn o' c).2, Prod.ext (fst_underIn D o c) rfl,
      Prod.ext (fst_underIn D₂ o' c) rfl, fun i => ?_⟩
    change i + ((D₂.underIn o' c).2 - (D.underIn o c).2) = _
    ring
  have key : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 2 + 1 := by decide
  -- the labels
  have hlab : ∀ c i, D₂.edgeLabel o' (c, i + r c) = D.edgeLabel o (c, i) := by
    intro c i
    obtain ⟨s, s', hs, hs', hi⟩ := frame c
    have h := hrec c
    simp only [recordList, List.cons.injEq] at h
    rw [hs, hs'] at h
    rw [hi i]
    obtain ⟨k, rfl⟩ : ∃ k, i = s + k := ⟨i - s, by ring⟩
    rw [add_sub_cancel_left]
    rcases key k with rfl | rfl | rfl | rfl
    · rw [add_zero, add_zero]; exact h.1.symm
    · exact h.2.1.symm
    · exact h.2.2.1.symm
    · rw [← add_assoc, ← add_assoc]; exact h.2.2.2.1.symm
  -- the over and under strands
  have hov : ∀ c i, D₂.isOver (c, i + r c) = D.isOver (c, i) := by
    intro c i
    obtain ⟨s, s', hs, hs', hi⟩ := frame c
    have h1 := isOver_underIn_eq_false D o c
    have h2 := isOver_underIn_eq_false D₂ o' c
    rw [hs] at h1
    rw [hs'] at h2
    have alt : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
        ∀ s k, f (s + k) = (f s != decide (k = 1 ∨ k = 3)) := by decide
    rw [hi i]
    have e1 := alt (fun j => D₂.isOver (c, j)) (D₂.isOver_rot c) s' (i - s)
    have e2 := alt (fun j => D.isOver (c, j)) (D.isOver_rot c) s (i - s)
    rw [add_sub_cancel] at e2
    exact e1.trans (by rw [h2, e2, h1])
  -- the directions
  have hout : ∀ c i, o'.out (c, i + r c) = o.out (c, i) := by
    intro c i
    obtain ⟨s, s', hs, hs', hi⟩ := frame c
    have h0 : o.out (c, s) = false := by have h := out_underIn_eq_false D o c; rwa [hs] at h
    have h0' : o'.out (c, s') = false := by
      have h := out_underIn_eq_false D₂ o' c
      rwa [hs'] at h
    have h1 : o'.out (c, s' + 1) = o.out (c, s + 1) := by
      have h := hrec c
      simp only [recordList, List.cons.injEq] at h
      have h5 := h.2.2.2.2.1
      have e1 := out_rot_underIn_iff D o c
      have e2 := out_rot_underIn_iff D₂ o' c
      rw [hs] at e1
      rw [hs'] at e2
      have e3 : D.sign o c = 1 ↔ D₂.sign o' c = 1 := by
        by_cases hp : D.sign o c = 1 <;> by_cases hq : D₂.sign o' c = 1 <;> simp_all
      exact Bool.eq_iff_iff.2 (e2.trans (e3.symm.trans e1.symm))
    rw [hi i]
    obtain ⟨k, rfl⟩ : ∃ k, i = s + k := ⟨i - s, by ring⟩
    rw [add_sub_cancel_left]
    rcases key k with rfl | rfl | rfl | rfl
    · rw [add_zero, add_zero, h0, h0']
    · exact h1
    · exact (o'.out_opp (c, s')).trans (by rw [h0', ← h0]; exact (o.out_opp (c, s)).symm)
    · rw [← add_assoc, ← add_assoc, show s' + 2 + 1 = s' + 1 + 2 by ring,
        show s + 2 + 1 = s + 1 + 2 by ring]
      exact (o'.out_opp (c, s' + 1)).trans (by rw [h1]; exact (o.out_opp (c, s + 1)).symm)
  -- the edges
  have hedge_in : ∀ c i, o.out (c, i) = false →
      edge' (c, i + r c) = ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) := by
    intro c i hd
    have hd' : o'.out (c, i + r c) = false := (hout c i).trans hd
    have h := hlab c i
    have e1 : D.leavingEnd o (c, i) = D.edge (c, i) := by simp [leavingEnd, hd]
    have e2 : D₂.leavingEnd o' (c, i + r c) = edge' (c, i + r c) := by
      simp [leavingEnd, hd']; rfl
    have ho1 : o.out (D.edge (c, i)) = true := by rw [o.out_edge, hd]; rfl
    have ho2 : o'.out (edge' (c, i + r c)) = true := by
      have := o'.out_edge (c, i + r c)
      rw [hd'] at this
      exact this
    have ho3 : o'.out ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) = true :=
      (hout _ _).trans ho1
    have hv3 : D₂.isOver ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) =
        D.isOver (D.edge (c, i)) := hov _ _
    unfold edgeLabel at h
    rw [e1, e2] at h
    refine eq_of_isOver_eq_of_out D₂ o' ?_ ?_ ho2 ho3
    · apply Fin.ext
      change ((edge' (c, i + r c)).1 : ℕ) = ((D.edge (c, i)).1 : ℕ)
      have h6 : ((edge' (c, i + r c)).1 : ℕ) =
        (Prod.fst (α := Fin D.numCrossings) (edge' (c, i + r c))).val := rfl
      split_ifs at h <;> omega
    · rw [hv3]
      cases h1 : D₂.isOver (edge' (c, i + r c)) <;> cases h2 : D.isOver (D.edge (c, i)) <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
  have hedge : ∀ c i,
      edge' (c, i + r c) = ((D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) := by
    intro c i
    cases hd : o.out (c, i)
    · exact hedge_in c i hd
    · have he : o.out (D.edge (c, i)) = false := by rw [o.out_edge, hd]; rfl
      have h1 := hedge_in (D.edge (c, i)).1 (D.edge (c, i)).2 he
      rw [show ((D.edge (c, i)).1, (D.edge (c, i)).2) = D.edge (c, i) from rfl, D.edge_edge] at h1
      have h2 := congrArg edge' h1
      rw [e1'] at h2
      exact h2.symm
  exact ⟨r, hedge, hov, hout⟩

/-- The word determines the oriented diagram up to the numbering of the four ends at each
crossing and the directions of the components without crossings: two oriented diagrams with one
word differ by a renumbering of the ends at each crossing, which carries edges to edges, over
strands to over strands and directions to directions. -/
theorem IsoCarrying.of_recordCode_eq {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : D.recordCode o = D'.recordCode o') : IsoCarrying D D' o.out o'.out := by
  have h1 := natListCode_inj.1 h
  obtain ⟨n', edge', e1', e2', ov', hr', l'⟩ := D'
  obtain ⟨hn, h2⟩ := List.cons.inj h1
  change D.numCrossings = n' at hn
  subst hn
  obtain ⟨hA, hB⟩ := List.append_inj h2 (by
    rw [List.length_flatMap, List.length_flatMap]
    simp [recordList])
  have hl : D.loops = l' := by simpa using congrArg List.length hB
  obtain ⟨r, hE, hV, hO⟩ := exists_turn_of_recordList_eq D o edge' e1' e2' ov' hr' l' o'
    (fun c => List.eq_of_flatMap_eq_of_length (k := 5) (fun _ => rfl) (fun _ => rfl) hA c
      (List.mem_finRange c))
  exact ⟨hl, Equiv.refl _, r, hE, hV, hO⟩

end PD

end Diagram
