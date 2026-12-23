/-
The darts of a cable with any numbers of copies, through the copies of the two strands at them.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.TurnSmoothing

/-!
# Darts of a cable and the copies of the two strands through them

A dart `x` of the cable of an oriented code, with any numbers of copies of the components, runs
beside the dart `(P.cableCoord m x).1` of the code on one of the copies of the strand through it.
This file numbers the copy from a fixed side of the directed strand and describes the darts and
the arcs of the cable through these numbers, as is done for the cable with equally many copies of
every component in `Canon.Lemmas.Diagram.CableDarts`.

## Main definitions and results

* `Diagram.PD.cableIdx`: the number of the copy.
* `Diagram.PD.cableIdx_rot`, `Diagram.PD.cableIdx_opp`, `Diagram.PD.cableIdx_edge`: the copy of
  the other strand, and that the copy is constant along a strand of the cable.
* `Diagram.PD.exists_orientation_cable`: every cable is directed along the diagram.
-/

namespace Diagram

namespace PD

variable (P : PD) (m : P.Component → ℕ) (o : P.Orientation)

/-- The number of the copy on which a dart of the cable lies, counted from a fixed side of the
directed strand beside which it runs. -/
def cableIdx (x : (P.cable m).Dart) : ℕ :=
  if o.out (P.cableCoord m x).1 = P.isOver (P.cableCoord m x).1 then (P.cableCoord m x).2.1
  else P.strandMult m (P.cableCoord m x).1 - 1 - (P.cableCoord m x).2.1

/-- The number of the copy is smaller than the number of copies. -/
theorem cableIdx_lt (x : (P.cable m).Dart) :
    P.cableIdx m o x < P.strandMult m (P.cableCoord m x).1 := by
  have h := (P.cableCoord_lt m x).1
  unfold cableIdx
  split_ifs <;> omega

/-- The next dart counterclockwise at a crossing of the cable, in coordinates. -/
theorem cableCoord_rot (x : (P.cable m).Dart) :
    P.cableCoord m ((P.cable m).rot x) =
      if P.isOver (P.cableCoord m x).1 then
        (P.rot (P.cableCoord m x).1,
          P.strandMult m (P.rot (P.cableCoord m x).1) - 1 - (P.cableCoord m x).2.2,
          P.strandMult m (P.cableCoord m x).1 - 1 - (P.cableCoord m x).2.1)
      else (P.rot (P.cableCoord m x).1, (P.cableCoord m x).2.2, (P.cableCoord m x).2.1) := by
  rw [(P.cable m).rot_eq_ite_smooth, cable_isOver_eq, P.rot_eq_ite_smooth (P.cableCoord m x).1]
  cases P.isOver (P.cableCoord m x).1
  · simp only [Bool.false_eq_true, if_false]
    exact P.cableCoord_smooth_false m x
  · simp only [if_true]
    rw [P.cableCoord_smooth_true m x, P.strandMult_smooth m (fun _ => false),
      P.strandMult_smooth m (fun _ => true)]

/-- **The copy of the transverse strand.**  The copy of the strand through the next dart
counterclockwise is given by the number of crossings of the grid between the dart and the side. -/
theorem cableIdx_rot (x : (P.cable m).Dart) :
    P.cableIdx m o ((P.cable m).rot x) =
      if o.out (P.rot (P.cableCoord m x).1) then (P.cableCoord m x).2.2
      else P.strandMult m (P.rot (P.cableCoord m x).1) - 1 - (P.cableCoord m x).2.2 := by
  have hrot : P.isOver (P.rot (P.cableCoord m x).1) = !P.isOver (P.cableCoord m x).1 :=
    P.isOver_rot _ _
  have hlt := (P.cableCoord_lt m x).2
  unfold cableIdx
  rw [cableCoord_rot]
  cases h : P.isOver (P.cableCoord m x).1 <;> rw [h] at hrot <;>
    cases ho : o.out (P.rot (P.cableCoord m x).1) <;>
    simp only [Bool.false_eq_true, if_false, if_true, hrot, ho, Bool.not_true, Bool.not_false,
      Bool.true_eq_false] <;> omega

/-- The number of the copy does not change across a crossing of the cable. -/
theorem cableIdx_opp (x : (P.cable m).Dart) :
    P.cableIdx m o ((P.cable m).opp x) = P.cableIdx m o x := by
  have hov : P.isOver (P.opp (P.cableCoord m x).1) = P.isOver (P.cableCoord m x).1 := by
    show P.isOver (_, _ + 2) = _
    rw [← one_add_one_eq_two, ← add_assoc, P.isOver_rot, P.isOver_rot, Bool.not_not]
  have hlt := (P.cableCoord_lt m x).1
  unfold cableIdx
  rw [cableCoord_opp, o.out_opp, hov, P.strandMult_opp]
  cases o.out (P.cableCoord m x).1 <;> cases P.isOver (P.cableCoord m x).1 <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, if_false,
      if_true] <;> omega

/-- The first coordinate of the far end of an arc of the cable is directed against the near
end. -/
theorem out_cableCoord_edge (x : (P.cable m).Dart) :
    o.out (P.cableCoord m ((P.cable m).edge x)).1 = !o.out (P.cableCoord m x).1 := by
  by_cases hs : (P.cableCoord m x).2.2 = 0
  · rw [P.cableCoord_edge_of_eq_zero m x hs]
    obtain ⟨t, -, -, -, e⟩ :=
      P.nextInCable_spec m (P.cableCoord m x).1 (P.cableTriple_valid m x.1).inCable
    rw [e, o.out_edge, out_iterate_strandStep]
  · rw [P.cableCoord_edge_of_ne_zero m x hs, o.out_opp]

/-- The number of the copy does not change along an arc of the cable. -/
theorem cableIdx_edge (x : (P.cable m).Dart) :
    P.cableIdx m o ((P.cable m).edge x) = P.cableIdx m o x := by
  have hlt := (P.cableCoord_lt m x).1
  have hout := P.out_cableCoord_edge m o x
  unfold cableIdx
  by_cases hs : (P.cableCoord m x).2.2 = 0
  · rw [P.cableCoord_edge_of_eq_zero m x hs] at hout ⊢
    rw [hout, P.strandMult_nextInCable]
    cases o.out (P.cableCoord m x).1 <;> cases P.isOver (P.cableCoord m x).1 <;>
      cases P.isOver (P.nextInCable m (P.cableCoord m x).1) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, if_false,
        if_true] <;> omega
  · rw [P.cableCoord_edge_of_ne_zero m x hs] at hout ⊢
    have hov : P.isOver (P.opp (P.cableCoord m x).1) = P.isOver (P.cableCoord m x).1 := by
      show P.isOver (_, _ + 2) = _
      rw [← one_add_one_eq_two, ← add_assoc, P.isOver_rot, P.isOver_rot, Bool.not_not]
    rw [hout, P.strandMult_opp, hov]
    cases o.out (P.cableCoord m x).1 <;> cases P.isOver (P.cableCoord m x).1 <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, if_false,
        if_true] <;> omega

/-- Every cable of an oriented code is directed along the code. -/
theorem exists_orientation_cable :
    ∃ oE : (P.cable m).Orientation, ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2) :=
  ⟨{ out := fun x => o.out (P.cableCoord m x).1
     out_edge := P.out_cableCoord_edge m o
     out_opp := fun x => o.out_opp ((P.cableTriple m x.1).1, x.2)
     loopDir := fun _ => true }, fun _ => rfl⟩

/-- For every dart `d` of the code and every two numbers of copies of the two strands through it
there is a dart of the cable beside `d` on these copies. -/
theorem exists_cableIdx_eq (d : P.Dart) {i j : ℕ} (hi : i < P.strandMult m d)
    (hj : j < P.strandMult m (P.rot d)) :
    ∃ x : (P.cable m).Dart, (P.cableCoord m x).1 = d ∧ P.cableIdx m o x = i ∧
      P.cableIdx m o ((P.cable m).rot x) = j := by
  obtain ⟨x, hx⟩ := (P.mem_range_cableCoord m
    (d, (if o.out d = P.isOver d then i else P.strandMult m d - 1 - i),
      if o.out (P.rot d) then j else P.strandMult m (P.rot d) - 1 - j)).2
    ⟨by dsimp only; split_ifs <;> omega, by
      rw [P.strandMult_smooth]
      dsimp only
      split_ifs <;> omega⟩
  refine ⟨x, by rw [hx], ?_, ?_⟩
  · unfold cableIdx
    rw [hx]
    dsimp only
    split_ifs <;> omega
  · rw [cableIdx_rot, hx]
    dsimp only
    split_ifs <;> omega

variable {P m}

/-- A dart of the cable is determined by the dart of the code beside which it runs and the copies
of the two strands through its crossing. -/
theorem cableIdx_ext {x y : (P.cable m).Dart}
    (h1 : (P.cableCoord m x).1 = (P.cableCoord m y).1)
    (h2 : P.cableIdx m o x = P.cableIdx m o y)
    (h3 : P.cableIdx m o ((P.cable m).rot x) = P.cableIdx m o ((P.cable m).rot y)) : x = y := by
  have hx := P.cableCoord_lt m x
  have hy := P.cableCoord_lt m y
  rw [cableIdx_rot, cableIdx_rot, ← h1] at h3
  unfold cableIdx at h2
  rw [← h1] at h2 hy
  refine P.cableCoord_injective m (Prod.ext h1 (Prod.ext ?_ ?_))
  · revert h2
    split_ifs <;> omega
  · revert h3
    split_ifs <;> omega

/-- Inside a grid the arc at a dart of the cable leads to the next crossing of the grid on the
same copy, one crossing closer to the side. -/
theorem cableCoord_opp_edge_of_ne_zero {x : (P.cable m).Dart}
    (hs : (P.cableCoord m x).2.2 ≠ 0) :
    (P.cableCoord m ((P.cable m).opp ((P.cable m).edge x))).1 = (P.cableCoord m x).1 ∧
      (P.cableCoord m ((P.cable m).opp ((P.cable m).edge x))).2.2 + 1 =
        (P.cableCoord m x).2.2 := by
  have h2 : P.strandMult m (P.rot (P.opp (P.cableCoord m x).1)) =
      P.strandMult m (P.rot (P.cableCoord m x).1) := by
    rw [show P.rot (P.opp (P.cableCoord m x).1) = P.opp (P.rot (P.cableCoord m x).1) from
      Prod.ext rfl (add_right_comm (P.cableCoord m x).1.2 2 1), P.strandMult_opp]
  have hlt := (P.cableCoord_lt m x).2
  rw [cableCoord_opp, P.cableCoord_edge_of_ne_zero m x hs, P.opp_opp, P.strandMult_smooth]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [h2]
  omega

end PD

end Diagram
