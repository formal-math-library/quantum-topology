import Canon.Lemmas.Diagram.CableArc

/-!
# Directions of a link diagram with at most two components

All directions of the strands of a link diagram with at most two components come from the
directions at two of its darts, one on each component.  So the writhes of all orientations can be
computed.

## Main results

* `ComplementaryLemmas.out_eq_strandDirection`: the direction at a dart.
* `ComplementaryLemmas.sign_eq_strandSign`: the sign of a crossing.
-/

open Diagram

namespace ComplementaryLemmas

/-- The direction at the dart `d` when the strands through the darts `a` and `b` have the directions
`x` and `y` there. -/
def strandDirection (D : PD) (a b : D.Dart) (x y : Bool) (d : D.Dart) : Bool :=
  if ∃ k < 2 * D.numCrossings, D.strandStep^[k] a = d then x
  else if ∃ k < 2 * D.numCrossings, D.strandStep^[k] (D.opp a) = d then !x
  else if ∃ k < 2 * D.numCrossings, D.strandStep^[k] b = d then y else !y

/-- The sign of the crossing `c` when the strands through the darts `a` and `b` have the directions
`x` and `y` there. -/
def strandSign (D : PD) (a b : D.Dart) (x y : Bool) (c : D.Crossing) : ℤ :=
  if (strandDirection D a b x y (c, 0) == strandDirection D a b x y (c, 1)) != D.oddOver c then 1
  else -1

variable {D : PD} {a b : D.Dart}

/-- If the strands through the darts `a` and `b` pass through all darts, the directions there
determine all directions. -/
theorem out_eq_strandDirection (O : D.Orientation)
    (h : ∀ d, ∃ k < 2 * D.numCrossings, D.strandStep^[k] a = d ∨ D.strandStep^[k] (D.opp a) = d ∨
      D.strandStep^[k] b = d ∨ D.strandStep^[k] (D.opp b) = d) (d : D.Dart) :
    O.out d = strandDirection D a b (O.out a) (O.out b) d := by
  rw [strandDirection]
  split_ifs with h₁ h₂ h₃
  · obtain ⟨k, -, rfl⟩ := h₁
    exact PD.out_iterate_strandStep O a k
  · obtain ⟨k, -, rfl⟩ := h₂
    rw [PD.out_iterate_strandStep, O.out_opp]
  · obtain ⟨k, -, rfl⟩ := h₃
    exact PD.out_iterate_strandStep O b k
  · obtain ⟨k, hk, h⟩ := h d
    rcases h with h | h | h | h
    · exact absurd ⟨k, hk, h⟩ h₁
    · exact absurd ⟨k, hk, h⟩ h₂
    · exact absurd ⟨k, hk, h⟩ h₃
    · rw [← h, PD.out_iterate_strandStep, O.out_opp]

/-- The directions at the darts `a` and `b` determine the signs of the crossings. -/
theorem sign_eq_strandSign (O : D.Orientation)
    (h : ∀ d, ∃ k < 2 * D.numCrossings, D.strandStep^[k] a = d ∨ D.strandStep^[k] (D.opp a) = d ∨
      D.strandStep^[k] b = d ∨ D.strandStep^[k] (D.opp b) = d) (c : D.Crossing) :
    D.sign O c = strandSign D a b (O.out a) (O.out b) c := by
  rw [PD.sign, strandSign, ← out_eq_strandDirection O h, ← out_eq_strandDirection O h]

end ComplementaryLemmas
