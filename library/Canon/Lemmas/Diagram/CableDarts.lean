/-
The darts of the cable with `k` copies of every component: the copy of the transverse strand and
the arcs, in the coordinates of the cable.
-/
import Canon.Lemmas.Diagram.CableLinking
import Canon.Lemmas.Diagram.TurnSmoothing

/-!
# Darts of a cable and the copies of the two strands through them

A dart `x` of the cable with `k` copies of every component of an oriented code lies in the grid of
a crossing of the code and points to one side of the grid: it runs beside a dart `d` of the code
(the first coordinate of `Diagram.PD.cableEquiv`), on a copy of the strand through `d`
(`Diagram.PD.cableCopy`), and the third coordinate of `Diagram.PD.cableEquiv` counts the crossings
of the grid between `x` and the side.  This file expresses the third coordinate through the copy
of the transverse strand, the one through the next dart counterclockwise, and describes the arcs
of the cable in these terms.

## Main results

* `Diagram.PD.cableCopy_rot`: the copy of the transverse strand at a dart of the cable.
* `Diagram.PD.exists_cableDart`, `Diagram.PD.cableDart_ext`: a dart of the cable is given by the
  dart of the code beside which it runs and the copies of the two strands through its crossing.
* `Diagram.PD.cableEquiv_opp_edge_of_ne_zero`, `Diagram.PD.cableEquiv_edge_of_eq_zero`: the arc at
  a dart of the cable leads to the next crossing of the grid, or from the side of the grid to the
  side of the grid at the other end of the arc of the code.
-/

namespace Diagram

namespace PD

open StateCircles

variable (P : PD) (o : P.Orientation) (k : ℕ)

/-- The next dart counterclockwise at a crossing of the cable, in coordinates: beside the next
dart counterclockwise of the code, with the two other coordinates exchanged, and reversed at the
ends of the over strand. -/
private theorem cableEquiv_rot (x : (P.cable fun _ => k).Dart) :
    P.cableEquiv k ((P.cable fun _ => k).rot x) =
      if P.isOver (P.cableEquiv k x).1 then
        (P.rot (P.cableEquiv k x).1, (P.cableEquiv k x).2.2.rev, (P.cableEquiv k x).2.1.rev)
      else (P.rot (P.cableEquiv k x).1, (P.cableEquiv k x).2.2, (P.cableEquiv k x).2.1) := by
  rw [rot_eq_ite_smooth, rot_eq_ite_smooth, cableEquiv_isOver]
  cases P.isOver (P.cableEquiv k x).1
  · simp only [Bool.false_eq_true, if_false]
    exact P.cableEquiv_smooth_false k x
  · simp only [if_true]
    exact P.cableEquiv_smooth_true k x

/-- The next dart counterclockwise at a crossing of the cable runs beside the next dart
counterclockwise of the code. -/
theorem cableEquiv_rot_fst (x : (P.cable fun _ => k).Dart) :
    (P.cableEquiv k ((P.cable fun _ => k).rot x)).1 = P.rot (P.cableEquiv k x).1 := by
  rw [cableEquiv_rot]
  split_ifs <;> rfl

/-- The dart across a crossing of the cable runs beside the dart across the crossing of the
code. -/
theorem cableEquiv_opp_fst (x : (P.cable fun _ => k).Dart) :
    (P.cableEquiv k ((P.cable fun _ => k).opp x)).1 = P.opp (P.cableEquiv k x).1 := by
  rw [cableEquiv_opp]

/-- **The copy of the transverse strand.**  At a dart `x` of the cable that runs beside the dart
`d` of the code, the strand through the next dart counterclockwise is a copy of the strand of the
code through the next dart `d'` counterclockwise of `d`; its number is the number of crossings of
the grid between `x` and the side of the grid, when the strand of the code leaves the crossing
along `d'`, and the reversed number otherwise. -/
theorem cableCopy_rot (x : (P.cable fun _ => k).Dart) :
    P.cableCopy o k ((P.cable fun _ => k).rot x) =
      if o.out (P.rot (P.cableEquiv k x).1) then (P.cableEquiv k x).2.2
      else (P.cableEquiv k x).2.2.rev := by
  have hrot : P.isOver (P.rot (P.cableEquiv k x).1) = !P.isOver (P.cableEquiv k x).1 :=
    P.isOver_rot _ _
  unfold cableCopy Cable.strandIdx
  rw [cableEquiv_rot]
  cases h : P.isOver (P.cableEquiv k x).1 <;> rw [h] at hrot <;>
    cases ho : o.out (P.rot (P.cableEquiv k x).1) <;> simp [hrot, ho]

/-- For every dart `d` of the code and every two numbers `i`, `j` of copies there is a dart of
the cable that runs beside `d` on the `i`-th copy of its strand and whose crossing lies on the
`j`-th copy of the transverse strand. -/
theorem exists_cableDart (d : P.Dart) (i j : Fin k) :
    ∃ x : (P.cable fun _ => k).Dart, (P.cableEquiv k x).1 = d ∧ P.cableCopy o k x = i ∧
      P.cableCopy o k ((P.cable fun _ => k).rot x) = j := by
  refine ⟨(P.cableEquiv k).symm (d, Cable.strandIdx (fun d => !P.isOver d) o.out k d i,
    if o.out (P.rot d) then j else j.rev), ?_, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
  · unfold cableCopy
    rw [Equiv.apply_symm_apply]
    exact Cable.strandIdx_strandIdx _ _ _ _ _
  · rw [cableCopy_rot, Equiv.apply_symm_apply]
    cases o.out (P.rot d) <;> simp

variable {P k}

/-- A dart of the cable is determined by the dart of the code beside which it runs and the
copies of the two strands through its crossing. -/
theorem cableDart_ext {x y : (P.cable fun _ => k).Dart}
    (h1 : (P.cableEquiv k x).1 = (P.cableEquiv k y).1)
    (h2 : P.cableCopy o k x = P.cableCopy o k y)
    (h3 : P.cableCopy o k ((P.cable fun _ => k).rot x) =
      P.cableCopy o k ((P.cable fun _ => k).rot y)) : x = y := by
  apply (P.cableEquiv k).injective
  refine Prod.ext h1 (Prod.ext ?_ ?_)
  · unfold cableCopy at h2
    rw [← h1] at h2
    have h := congrArg (Cable.strandIdx (fun d => !P.isOver d) o.out k (P.cableEquiv k x).1) h2
    rwa [Cable.strandIdx_strandIdx, Cable.strandIdx_strandIdx] at h
  · rw [cableCopy_rot, cableCopy_rot, ← h1] at h3
    revert h3
    cases o.out (P.rot (P.cableEquiv k x).1) <;> simp

/-- Inside a grid the arc at a dart of the cable leads to the next crossing of the grid on the
same copy: the dart across that crossing runs beside the same dart of the code, one crossing
closer to the side of the grid. -/
theorem cableEquiv_opp_edge_of_ne_zero {x : (P.cable fun _ => k).Dart}
    (hs : ((P.cableEquiv k x).2.2 : ℕ) ≠ 0) :
    (P.cableEquiv k ((P.cable fun _ => k).opp ((P.cable fun _ => k).edge x))).1 =
        (P.cableEquiv k x).1 ∧
      ((P.cableEquiv k ((P.cable fun _ => k).opp ((P.cable fun _ => k).edge x))).2.2 : ℕ) + 1 =
        (P.cableEquiv k x).2.2 := by
  have e : Cable.edge P.edge (P.smooth fun _ => false) (P.smooth fun _ => true)
      (fun d => !P.isOver d) k (P.cableEquiv k x) =
      (P.smooth (fun _ => false) (P.smooth (fun _ => true) (P.cableEquiv k x).1),
        (P.cableEquiv k x).2.1.rev,
        ⟨k - (P.cableEquiv k x).2.2,
          Nat.sub_lt (P.cableEquiv k x).2.2.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
  rw [cableEquiv_opp, cableEquiv_edge, e, smooth_false_smooth_true]
  refine ⟨P.opp_opp _, ?_⟩
  have hlt := (P.cableEquiv k x).2.2.isLt
  simp only [Fin.val_rev]
  omega

/-- On the side of a grid the arc at a dart of the cable leads to the side of the grid at the
other end of the arc of the code. -/
theorem cableEquiv_edge_of_eq_zero {x : (P.cable fun _ => k).Dart}
    (hs : ((P.cableEquiv k x).2.2 : ℕ) = 0) :
    (P.cableEquiv k ((P.cable fun _ => k).edge x)).1 = P.edge (P.cableEquiv k x).1 ∧
      ((P.cableEquiv k ((P.cable fun _ => k).edge x)).2.2 : ℕ) = 0 := by
  have e : Cable.edge P.edge (P.smooth fun _ => false) (P.smooth fun _ => true)
      (fun d => !P.isOver d) k (P.cableEquiv k x) =
      (P.edge (P.cableEquiv k x).1,
        Cable.flip P.edge (fun d => !P.isOver d) k (P.cableEquiv k x).1
          (P.cableEquiv k x).2.1, (P.cableEquiv k x).2.2) := dif_pos hs
  rw [cableEquiv_edge, e]
  exact ⟨rfl, hs⟩

end PD

end Diagram
