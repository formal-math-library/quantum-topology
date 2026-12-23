import Canon.Bridge.Proofs.ShadowStateSum.RowBlocks
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Bar
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.Shapes

/-!
# The words of the shapes

Where the arcs of a pattern are planar the word of its staples is a row of minima, and turning
arcs only turns their ends. So the word of a theta is nested minima and that of a letter H is the
five minima of a letter H, whatever the directions of their arcs.

## Main definitions

* `Canon.ShadowRow.thetaMidSlices`, `circleSlices`, `crossLowSlices`, `crossHighSlices`: the words
  of the shapes that are not nested minima or a letter H.

## Main results

* `Canon.ShadowRow.slices_stapleWord_cons`: one more arc with nothing between its ends.
* `Canon.ShadowRow.stapleEnds_turn`: the ends after turning.
* `Canon.ShadowRow.slices_stapleWord_theta` and its companions: the words of the shapes.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern thetaPattern barPattern circlePattern
  thetaMidPattern crossPattern)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
variable (P : BlockPattern) (colour : Fin 10 → κ)

/-- An arc with no end between its own is put in by a minimum. -/
theorem slices_stapleWord_cons {j : Fin 10} {js : List (Fin 10)}
    (h : endsBetween P j (stapleEnds P js) = []) :
    (stapleWord P colour (j :: js) : SlicedTangle κ Coupon _ _).slices =
      (stapleWord P colour js : SlicedTangle κ Coupon _ _).slices ++
        [⟨(endsBefore P j (stapleEnds P js)).map (arcEndOf colour),
          .cup (arcEndOf colour (leftEnd P j)),
          (endsAfter P j (stapleEnds P js)).map (arcEndOf colour)⟩] := by
  have hc : ∀ (x : TangleEnd κ) (mid : List (TangleEnd κ × Bool)), mid = [] →
      (carryWord x mid : SlicedTangle κ Coupon _ _).slices = [] := by
    rintro x _ rfl
    rfl
  simp [stapleWord, insertWord, h, hc, SlicedTangle.comp, SlicedTangle.copy,
    SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, SlicedTangle.ofGenerator, Slice.whisker]

/-- The minima of a theta with a bundle of two on an outer arc. -/
def thetaMidSlices (x y z t : TangleEnd κ) : List (Slice κ Coupon) :=
  [⟨[], .cup x, []⟩, ⟨[x], .cup y, [x.flip]⟩, ⟨[x, y], .cup t, [y.flip, x.flip]⟩,
    ⟨[x, y], .cup z, [t, t.flip, y.flip, x.flip]⟩]

/-- The minima of a circle through three bundles of two. -/
def circleSlices (x y z : TangleEnd κ) : List (Slice κ Coupon) :=
  [⟨[], .cup x, []⟩, ⟨[x], .cup z, [x.flip]⟩, ⟨[x], .cup y, [z, z.flip, x.flip]⟩]

/-- Three nested minima, the two innermost crossed at the right. -/
def crossLowSlices (x y z : TangleEnd κ) : List (Slice κ Coupon) :=
  [⟨[], .cup x, []⟩, ⟨[x], .cup y, [x.flip]⟩, ⟨[x, y], .cup z, [y.flip, x.flip]⟩,
    ⟨[x, y, z], .crossing z.flip y.flip true, [x.flip]⟩]

/-- Three nested minima, the two outermost crossed at the right. -/
def crossHighSlices (x y z : TangleEnd κ) : List (Slice κ Coupon) :=
  [⟨[], .cup x, []⟩, ⟨[x], .cup y, [x.flip]⟩, ⟨[x, y], .crossing y.flip x.flip true, []⟩,
    ⟨[x, y], .cup z, [x.flip, y.flip]⟩]

/-- An end of an arc with some arcs turned. -/
def turnEnd (b : Fin 10 → Bool) (q : Fin 10 × Bool) : Fin 10 × Bool := (q.1, xor q.2 (b q.1))

theorem endRank_turn (b : Fin 10 → Bool) (q : Fin 10 × Bool) :
    endRank (P.turn b) (turnEnd b q) = endRank P q := by
  simp [endRank, turnEnd, BlockPattern.turn]

theorem leftEnd_turn (b : Fin 10 → Bool) (j : Fin 10) :
    leftEnd (P.turn b) j = turnEnd b (leftEnd P j) := by
  have hne : endRank P (j, true) ≠ endRank P (j, false) := fun h => by
    simpa using endRank_injective P h
  have e : ∀ x, endRank (P.turn b) (j, x) = endRank P (j, xor x (b j)) := fun _ => rfl
  simp only [leftEnd, turnEnd, e, Prod.mk.injEq, true_and]
  cases b j
  · simp
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
    rw [← decide_not]
    exact decide_eq_decide.2 (by omega)

theorem rightEnd_turn (b : Fin 10 → Bool) (j : Fin 10) :
    rightEnd (P.turn b) j = turnEnd b (rightEnd P j) := by
  simp only [rightEnd, leftEnd_turn]
  simp [turnEnd, leftEnd]

theorem endsBefore_turn (b : Fin 10 → Bool) (j : Fin 10) (S : List (Fin 10 × Bool)) :
    endsBefore (P.turn b) j (S.map (turnEnd b)) = (endsBefore P j S).map (turnEnd b) := by
  simp [endsBefore, List.takeWhile_map, leftEnd_turn, endRank_turn, Function.comp_def]

theorem endsBetween_turn (b : Fin 10 → Bool) (j : Fin 10) (S : List (Fin 10 × Bool)) :
    endsBetween (P.turn b) j (S.map (turnEnd b)) = (endsBetween P j S).map (turnEnd b) := by
  simp [endsBetween, List.takeWhile_map, List.dropWhile_map, leftEnd_turn, rightEnd_turn,
    endRank_turn, Function.comp_def]

theorem endsAfter_turn (b : Fin 10 → Bool) (j : Fin 10) (S : List (Fin 10 × Bool)) :
    endsAfter (P.turn b) j (S.map (turnEnd b)) = (endsAfter P j S).map (turnEnd b) := by
  simp [endsAfter, List.dropWhile_map, leftEnd_turn, rightEnd_turn,
    endRank_turn, Function.comp_def]

/-- Turning arcs turns the ends. -/
theorem stapleEnds_turn (b : Fin 10 → Bool) :
    ∀ js, stapleEnds (P.turn b) js = (stapleEnds P js).map (turnEnd b)
  | [] => rfl
  | j :: js => by
    simp [stapleEnds, insertArc, stapleEnds_turn b js, endsBefore_turn, endsBetween_turn,
      endsAfter_turn, leftEnd_turn, rightEnd_turn]

variable (b : Fin 10 → Bool)

/-- One more arc with nothing between its ends, some arcs turned. -/
theorem slices_stapleWord_turn_cons {j : Fin 10} {js : List (Fin 10)}
    {l r : List (Fin 10 × Bool)} (hl : endsBefore P j (stapleEnds P js) = l)
    (hm : endsBetween P j (stapleEnds P js) = []) (hr : endsAfter P j (stapleEnds P js) = r) :
    (stapleWord (P.turn b) colour (j :: js) : SlicedTangle κ Coupon _ _).slices =
      (stapleWord (P.turn b) colour js : SlicedTangle κ Coupon _ _).slices ++
        [⟨l.map fun q => arcEndOf colour (turnEnd b q),
          .cup (arcEndOf colour (turnEnd b (leftEnd P j))),
          r.map fun q => arcEndOf colour (turnEnd b q)⟩] := by
  rw [slices_stapleWord_cons _ _ (by rw [stapleEnds_turn, endsBetween_turn, hm]; rfl)]
  simp [stapleEnds_turn, endsBefore_turn, endsAfter_turn, leftEnd_turn, hl, hr, Function.comp_def]

/-- An arc with one end between its own is put in by a minimum and a crossing. -/
theorem slices_stapleWord_turn_cons_one {j : Fin 10} {js : List (Fin 10)}
    {l r : List (Fin 10 × Bool)} {q : Fin 10 × Bool}
    (hl : endsBefore P j (stapleEnds P js) = l)
    (hm : endsBetween P j (stapleEnds P js) = [q]) (hr : endsAfter P j (stapleEnds P js) = r)
    (ho : P.layer q.1 < P.layer j) :
    (stapleWord (P.turn b) colour (j :: js) : SlicedTangle κ Coupon _ _).slices =
      (stapleWord (P.turn b) colour js : SlicedTangle κ Coupon _ _).slices ++
        [⟨l.map fun q => arcEndOf colour (turnEnd b q),
          .cup (arcEndOf colour (turnEnd b (leftEnd P j))),
          (q :: r).map fun q => arcEndOf colour (turnEnd b q)⟩,
         ⟨(l ++ [leftEnd P j]).map fun q => arcEndOf colour (turnEnd b q),
          .crossing (arcEndOf colour (turnEnd b (leftEnd P j))).flip
            (arcEndOf colour (turnEnd b q)) true,
          r.map fun q => arcEndOf colour (turnEnd b q)⟩] := by
  have hc : ∀ (x y : TangleEnd κ) (o : Bool) (mid : List (TangleEnd κ × Bool)), mid = [(y, o)] →
      (carryWord x mid : SlicedTangle κ Coupon _ _).slices = [⟨[], .crossing x y o, []⟩] := by
    rintro x y o _ rfl
    rfl
  have hm' : endsBetween (P.turn b) j (stapleEnds (P.turn b) js) = [turnEnd b q] := by
    rw [stapleEnds_turn, endsBetween_turn, hm]; rfl
  have hd : decide ((P.turn b).layer (turnEnd b q).1 < (P.turn b).layer j) = true :=
    decide_eq_true ho
  simp only [stapleWord, insertWord, SlicedTangle.comp, SlicedTangle.copy,
    SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, SlicedTangle.ofGenerator, Slice.whisker]
  rw [hc _ (arcEndOf colour (turnEnd b q)) true _ (by rw [hm']; simp [hd])]
  simp [stapleEnds_turn, endsBefore_turn, endsAfter_turn, endsBetween_turn, leftEnd_turn, hl, hm,
    hr, Function.comp_def]

theorem slices_stapleWord_nil :
    (stapleWord P colour [] : SlicedTangle κ Coupon _ _).slices = [] := rfl

/-- The end at which a turned arc starts. -/
abbrev turnedStart (j : Fin 10) : TangleEnd κ := (colour j, b j)

theorem arcEndOf_turnEnd_false (j : Fin 10) :
    arcEndOf colour (turnEnd b (j, false)) = turnedStart colour b j := by
  simp [arcEndOf, turnEnd, turnedStart]

theorem arcEndOf_turnEnd_true (j : Fin 10) :
    arcEndOf colour (turnEnd b (j, true)) = (turnedStart colour b j).flip := by
  simp [arcEndOf, turnEnd, TangleEnd.flip]

/-- The word of a theta is nested minima. -/
theorem slices_stapleWord_theta (a c : Bool) :
    (stapleWord ((thetaPattern a c).turn b) colour [0, 1, 2] :
        SlicedTangle κ Coupon _ _).slices =
      cupsWord [turnedStart colour b 2, turnedStart colour b 1, turnedStart colour b 0] := by
  have f2 : endsBefore (thetaPattern a c) 2 (stapleEnds (thetaPattern a c) []) = [] ∧
      endsBetween (thetaPattern a c) 2 (stapleEnds (thetaPattern a c) []) = [] ∧
      endsAfter (thetaPattern a c) 2 (stapleEnds (thetaPattern a c) []) = [] ∧
      leftEnd (thetaPattern a c) 2 = (2, false) := by revert a c; decide
  have f1 : endsBefore (thetaPattern a c) 1 (stapleEnds (thetaPattern a c) [2]) = [(2, false)] ∧
      endsBetween (thetaPattern a c) 1 (stapleEnds (thetaPattern a c) [2]) = [] ∧
      endsAfter (thetaPattern a c) 1 (stapleEnds (thetaPattern a c) [2]) = [(2, true)] ∧
      leftEnd (thetaPattern a c) 1 = (1, false) := by revert a c; decide
  have f0 : endsBefore (thetaPattern a c) 0 (stapleEnds (thetaPattern a c) [1, 2]) =
        [(2, false), (1, false)] ∧
      endsBetween (thetaPattern a c) 0 (stapleEnds (thetaPattern a c) [1, 2]) = [] ∧
      endsAfter (thetaPattern a c) 0 (stapleEnds (thetaPattern a c) [1, 2]) =
        [(1, true), (2, true)] ∧
      leftEnd (thetaPattern a c) 0 = (0, false) := by revert a c; decide
  rw [slices_stapleWord_turn_cons _ _ _ f0.1 f0.2.1 f0.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f1.1 f1.2.1 f1.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f2.1 f2.2.1 f2.2.2.1, slices_stapleWord_nil]
  simp [f0.2.2.2, f1.2.2.2, f2.2.2.2, arcEndOf_turnEnd_false, arcEndOf_turnEnd_true, cupsWord,
    Slice.whisker]

/-- The word of a letter H is the five minima of a letter H. -/
theorem slices_stapleWord_bar :
    (stapleWord (barPattern.turn b) colour [0, 2, 1, 3, 4] : SlicedTangle κ Coupon _ _).slices =
      barSlices (turnedStart colour b 4) (turnedStart colour b 1) (turnedStart colour b 0)
        (turnedStart colour b 3) (turnedStart colour b 2) := by
  have f0 : endsBefore barPattern 0 (stapleEnds barPattern [2, 1, 3, 4]) =
        [(4, false), (1, false)] ∧
      endsBetween barPattern 0 (stapleEnds barPattern [2, 1, 3, 4]) = [] ∧
      endsAfter barPattern 0 (stapleEnds barPattern [2, 1, 3, 4]) =
        [(1, true), (3, false), (2, false), (2, true), (3, true), (4, true)] ∧
      leftEnd barPattern 0 = (0, false) := by decide
  have f2 : endsBefore barPattern 2 (stapleEnds barPattern [1, 3, 4]) =
        [(4, false), (1, false), (1, true), (3, false)] ∧
      endsBetween barPattern 2 (stapleEnds barPattern [1, 3, 4]) = [] ∧
      endsAfter barPattern 2 (stapleEnds barPattern [1, 3, 4]) =
        [(3, true), (4, true)] ∧
      leftEnd barPattern 2 = (2, false) := by decide
  have f1 : endsBefore barPattern 1 (stapleEnds barPattern [3, 4]) =
        [(4, false)] ∧
      endsBetween barPattern 1 (stapleEnds barPattern [3, 4]) = [] ∧
      endsAfter barPattern 1 (stapleEnds barPattern [3, 4]) =
        [(3, false), (3, true), (4, true)] ∧
      leftEnd barPattern 1 = (1, false) := by decide
  have f3 : endsBefore barPattern 3 (stapleEnds barPattern [4]) =
        [(4, false)] ∧
      endsBetween barPattern 3 (stapleEnds barPattern [4]) = [] ∧
      endsAfter barPattern 3 (stapleEnds barPattern [4]) =
        [(4, true)] ∧
      leftEnd barPattern 3 = (3, false) := by decide
  have f4 : endsBefore barPattern 4 (stapleEnds barPattern []) =
        [] ∧
      endsBetween barPattern 4 (stapleEnds barPattern []) = [] ∧
      endsAfter barPattern 4 (stapleEnds barPattern []) =
        [] ∧
      leftEnd barPattern 4 = (4, false) := by decide
  rw [slices_stapleWord_turn_cons _ _ _ f0.1 f0.2.1 f0.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f2.1 f2.2.1 f2.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f1.1 f1.2.1 f1.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f3.1 f3.2.1 f3.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f4.1 f4.2.1 f4.2.2.1,
    slices_stapleWord_nil]
  simp [f0.2.2.2, f1.2.2.2, f2.2.2.2, f3.2.2.2, f4.2.2.2, arcEndOf_turnEnd_false,
    arcEndOf_turnEnd_true, barSlices]

/-- The word of a theta with a bundle of two on an outer arc. -/
theorem slices_stapleWord_thetaMid :
    (stapleWord (thetaMidPattern.turn b) colour [0, 1, 2, 3] : SlicedTangle κ Coupon _ _).slices =
      thetaMidSlices (turnedStart colour b 3) (turnedStart colour b 2) (turnedStart colour b 0)
        (turnedStart colour b 1) := by
  have f0 : endsBefore thetaMidPattern 0 (stapleEnds thetaMidPattern [1, 2, 3]) =
        [(3, false), (2, false)] ∧
      endsBetween thetaMidPattern 0 (stapleEnds thetaMidPattern [1, 2, 3]) = [] ∧
      endsAfter thetaMidPattern 0 (stapleEnds thetaMidPattern [1, 2, 3]) =
        [(1, false), (1, true), (2, true), (3, true)] ∧
      leftEnd thetaMidPattern 0 = (0, false) := by decide
  have f1 : endsBefore thetaMidPattern 1 (stapleEnds thetaMidPattern [2, 3]) =
        [(3, false), (2, false)] ∧
      endsBetween thetaMidPattern 1 (stapleEnds thetaMidPattern [2, 3]) = [] ∧
      endsAfter thetaMidPattern 1 (stapleEnds thetaMidPattern [2, 3]) =
        [(2, true), (3, true)] ∧
      leftEnd thetaMidPattern 1 = (1, false) := by decide
  have f2 : endsBefore thetaMidPattern 2 (stapleEnds thetaMidPattern [3]) =
        [(3, false)] ∧
      endsBetween thetaMidPattern 2 (stapleEnds thetaMidPattern [3]) = [] ∧
      endsAfter thetaMidPattern 2 (stapleEnds thetaMidPattern [3]) =
        [(3, true)] ∧
      leftEnd thetaMidPattern 2 = (2, false) := by decide
  have f3 : endsBefore thetaMidPattern 3 (stapleEnds thetaMidPattern []) =
        [] ∧
      endsBetween thetaMidPattern 3 (stapleEnds thetaMidPattern []) = [] ∧
      endsAfter thetaMidPattern 3 (stapleEnds thetaMidPattern []) =
        [] ∧
      leftEnd thetaMidPattern 3 = (3, false) := by decide
  rw [slices_stapleWord_turn_cons _ _ _ f0.1 f0.2.1 f0.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f1.1 f1.2.1 f1.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f2.1 f2.2.1 f2.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f3.1 f3.2.1 f3.2.2.1,
    slices_stapleWord_nil]
  simp [f0.2.2.2, f1.2.2.2, f2.2.2.2, f3.2.2.2, arcEndOf_turnEnd_false,
    arcEndOf_turnEnd_true, thetaMidSlices]

/-- The word of a circle through three bundles of two. -/
theorem slices_stapleWord_circle :
    (stapleWord (circlePattern.turn b) colour [0, 1, 2] : SlicedTangle κ Coupon _ _).slices =
      circleSlices (turnedStart colour b 2) (turnedStart colour b 0) (turnedStart colour b 1) := by
  have f0 : endsBefore circlePattern 0 (stapleEnds circlePattern [1, 2]) =
        [(2, false)] ∧
      endsBetween circlePattern 0 (stapleEnds circlePattern [1, 2]) = [] ∧
      endsAfter circlePattern 0 (stapleEnds circlePattern [1, 2]) =
        [(1, false), (1, true), (2, true)] ∧
      leftEnd circlePattern 0 = (0, false) := by decide
  have f1 : endsBefore circlePattern 1 (stapleEnds circlePattern [2]) =
        [(2, false)] ∧
      endsBetween circlePattern 1 (stapleEnds circlePattern [2]) = [] ∧
      endsAfter circlePattern 1 (stapleEnds circlePattern [2]) =
        [(2, true)] ∧
      leftEnd circlePattern 1 = (1, false) := by decide
  have f2 : endsBefore circlePattern 2 (stapleEnds circlePattern []) =
        [] ∧
      endsBetween circlePattern 2 (stapleEnds circlePattern []) = [] ∧
      endsAfter circlePattern 2 (stapleEnds circlePattern []) =
        [] ∧
      leftEnd circlePattern 2 = (2, false) := by decide
  rw [slices_stapleWord_turn_cons _ _ _ f0.1 f0.2.1 f0.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f1.1 f1.2.1 f1.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f2.1 f2.2.1 f2.2.2.1,
    slices_stapleWord_nil]
  simp [f0.2.2.2, f1.2.2.2, f2.2.2.2, arcEndOf_turnEnd_false, arcEndOf_turnEnd_true, circleSlices]

/-- The word of a cross of the arcs `0 1`: nested minima and a crossing. -/
theorem slices_stapleWord_crossLow (a c : Bool) :
    (stapleWord ((crossPattern false a c).turn b) colour [0, 1, 2] :
        SlicedTangle κ Coupon _ _).slices =
      crossLowSlices (turnedStart colour b 2) (turnedStart colour b 1)
        (turnedStart colour b 0) := by
  have f0 : endsBefore (crossPattern false a c) 0 (stapleEnds (crossPattern false a c) [1, 2]) =
        [(2, false), (1, false)] ∧
      endsBetween (crossPattern false a c) 0 (stapleEnds (crossPattern false a c) [1, 2]) =
        [(1, true)] ∧
      endsAfter (crossPattern false a c) 0 (stapleEnds (crossPattern false a c) [1, 2]) =
        [(2, true)] ∧
      leftEnd (crossPattern false a c) 0 = (0, false) := by revert a c; decide
  have f1 : endsBefore (crossPattern false a c) 1 (stapleEnds (crossPattern false a c) [2]) =
        [(2, false)] ∧
      endsBetween (crossPattern false a c) 1 (stapleEnds (crossPattern false a c) [2]) = [] ∧
      endsAfter (crossPattern false a c) 1 (stapleEnds (crossPattern false a c) [2]) =
        [(2, true)] ∧
      leftEnd (crossPattern false a c) 1 = (1, false) := by revert a c; decide
  have f2 : endsBefore (crossPattern false a c) 2 (stapleEnds (crossPattern false a c) []) =
        [] ∧
      endsBetween (crossPattern false a c) 2 (stapleEnds (crossPattern false a c) []) = [] ∧
      endsAfter (crossPattern false a c) 2 (stapleEnds (crossPattern false a c) []) =
        [] ∧
      leftEnd (crossPattern false a c) 2 = (2, false) := by revert a c; decide
  rw [slices_stapleWord_turn_cons_one _ _ _ f0.1 f0.2.1 f0.2.2.1 (by revert a c; decide),
    slices_stapleWord_turn_cons _ _ _ f1.1 f1.2.1 f1.2.2.1,
    slices_stapleWord_turn_cons _ _ _ f2.1 f2.2.1 f2.2.2.1,
    slices_stapleWord_nil]
  simp [f0.2.2.2, f1.2.2.2, f2.2.2.2, arcEndOf_turnEnd_false, arcEndOf_turnEnd_true,
    crossLowSlices]

/-- The word of a cross of the arcs `1 2`: nested minima and a crossing. -/
theorem slices_stapleWord_crossHigh (a c : Bool) :
    (stapleWord ((crossPattern true a c).turn b) colour [0, 1, 2] :
        SlicedTangle κ Coupon _ _).slices =
      crossHighSlices (turnedStart colour b 2) (turnedStart colour b 1)
        (turnedStart colour b 0) := by
  have f0 : endsBefore (crossPattern true a c) 0 (stapleEnds (crossPattern true a c) [1, 2]) =
        [(2, false), (1, false)] ∧
      endsBetween (crossPattern true a c) 0 (stapleEnds (crossPattern true a c) [1, 2]) = [] ∧
      endsAfter (crossPattern true a c) 0 (stapleEnds (crossPattern true a c) [1, 2]) =
        [(2, true), (1, true)] ∧
      leftEnd (crossPattern true a c) 0 = (0, false) := by revert a c; decide
  have f1 : endsBefore (crossPattern true a c) 1 (stapleEnds (crossPattern true a c) [2]) =
        [(2, false)] ∧
      endsBetween (crossPattern true a c) 1 (stapleEnds (crossPattern true a c) [2]) = [(2, true)] ∧
      endsAfter (crossPattern true a c) 1 (stapleEnds (crossPattern true a c) [2]) =
        [] ∧
      leftEnd (crossPattern true a c) 1 = (1, false) := by revert a c; decide
  have f2 : endsBefore (crossPattern true a c) 2 (stapleEnds (crossPattern true a c) []) =
        [] ∧
      endsBetween (crossPattern true a c) 2 (stapleEnds (crossPattern true a c) []) = [] ∧
      endsAfter (crossPattern true a c) 2 (stapleEnds (crossPattern true a c) []) =
        [] ∧
      leftEnd (crossPattern true a c) 2 = (2, false) := by revert a c; decide
  rw [slices_stapleWord_turn_cons _ _ _ f0.1 f0.2.1 f0.2.2.1,
    slices_stapleWord_turn_cons_one _ _ _ f1.1 f1.2.1 f1.2.2.1 (by revert a c; decide),
    slices_stapleWord_turn_cons _ _ _ f2.1 f2.2.1 f2.2.2.1,
    slices_stapleWord_nil]
  simp [f0.2.2.2, f1.2.2.2, f2.2.2.2, arcEndOf_turnEnd_false, arcEndOf_turnEnd_true,
    crossHighSlices]

end Canon.ShadowRow
