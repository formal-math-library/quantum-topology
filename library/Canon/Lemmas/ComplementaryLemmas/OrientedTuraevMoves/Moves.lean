/-
The moves of diagrams of oriented tangles follow from those with crossings of upward strands.
-/
import Canon.Lemmas.ComplementaryLemmas.OrientedTuraevMoves.Rewriting
import Canon.Published2.LayeredTangle.Isotopy

/-!
# Moves of oriented tangles from moves of upward crossings

Turaev's list of moves for oriented tangles mentions only crossings of upward strands: a crossing
with a downward strand is a crossing of upward strands that is turned, with a maximum and a minimum.
A congruence that contains the moves of this list contains the moves of isotopy for strands in all
directions.

## Main definitions

* `ComplementaryLemmas.OrientedTuraevMoves.IsUpward`: a congruence contains the moves of upward crossings.

## Main results

* `ComplementaryLemmas.OrientedTuraevMoves.IsUpward.holds_of_move`,
  `ComplementaryLemmas.OrientedTuraevMoves.IsUpward.holds_of_kinkMove`: it contains all moves of isotopy.
-/

namespace ComplementaryLemmas.OrientedTuraevMoves

open Diagram.Layered Diagram.Layered.Piece

attribute [local instance] decidableEqOPiece decidableIsDiagram

/-- A cup and a cap on its second leg, and the straight strand `x`. -/
def zig (x : Bool) : List OLayer × List OLayer :=
  ([([], cup x, [x]), ([x], cap x, [])], [])

/-- A cup and a cap on its first leg, and the straight strand `!x`. -/
def zag (x : Bool) : List OLayer × List OLayer :=
  ([([!x], cup x, []), ([], cap x, [!x])], [])

/-- The strand `z` crosses one leg of a cap, or the other leg. -/
def slideCap (z x o : Bool) : List OLayer × List OLayer :=
  ([([!x], cross z x o, []), ([], cap x, [z])], [([], cross (!x) z (!o), [x]), ([z], cap x, [])])

/-- The strand `z` crosses one leg of a cup, or the other leg. -/
def slideCup (z x o : Bool) : List OLayer × List OLayer :=
  ([([z], cup x, []), ([], cross z x o, [!x])], [([], cup x, [z]), ([x], cross (!x) z (!o), [])])

/-- The second Reidemeister move. -/
def second (x y o : Bool) : List OLayer × List OLayer :=
  ([([], cross x y o, []), ([], cross y x (!o), [])], [])

/-- The third Reidemeister move, with a truth value for each of the three crossings. -/
def third (x y z o₁ o₂ o₃ : Bool) : List OLayer × List OLayer :=
  ([([], cross x y o₁, [z]), ([y], cross x z o₂, []), ([], cross y z o₃, [x])],
    [([x], cross y z o₃, []), ([], cross x z o₂, [y]), ([z], cross x y o₁, [])])

/-- The first Reidemeister move. -/
def kink (x o : Bool) : List OLayer × List OLayer :=
  ([([x], cup x, []), ([], cross x x o, [!x]), ([x], cap (!x), [])], [])

/-- A crossing, and another crossing that is turned to the left. -/
def turnLeft (z x o : Bool) : List OLayer × List OLayer :=
  ([([], cross (!x) z (!o), [])],
    [([!x, z], cup x, []), ([!x], cross z x o, [!x]), ([], cap x, [z, !x])])

/-- A crossing, and another crossing that is turned to the right. -/
def turnRight (z x o : Bool) : List OLayer × List OLayer :=
  ([([], cross z x o, [])],
    [([], cup x, [z, x]), ([x], cross (!x) z (!o), [x]), ([x, z], cap x, [])])

namespace IsCongruence

variable {E : List Bool → List Bool → List OLayer → List OLayer → Prop} (hE : IsCongruence E)
include hE

theorem swap {r : List OLayer × List OLayer} (h : Holds E r) : Holds E r.swap :=
  let ⟨u, v, h⟩ := h
  ⟨u, v, hE.symm h⟩

/-- A strand crosses one leg of a cap or of a cup as it crosses the other leg, when the second
crossing is the first one turned to the left. -/
theorem slides_of_turnLeft {z x o : Bool} (h : Holds E (turnLeft z x o)) (h' : Holds E (zig x)) :
    Holds E (slideCap z x o) ∧ Holds E (slideCup z x o) := by
  have hr : ∀ r ∈ [turnLeft z x o, zig x], Holds E r := by simp [h, h']
  constructor
  · refine hE.holds_of_run hr [([], cross (!x) z (!o), [x]), ([z], cap x, [])] [!x, z, x] [z]
      [(2, 0), (0, 2), (0, 1), (3, 0)] [] ?_
    clear h h' hr
    revert z x o
    decide
  · refine hE.holds_of_run hr [([], cup x, [z]), ([x], cross (!x) z (!o), [])] [z] [x, z, !x]
      [(2, 1), (0, 0), (0, 1), (3, 2)] [] ?_
    clear h h' hr
    revert z x o
    decide

/-- A strand crosses one leg of a cap or of a cup as it crosses the other leg, when the first
crossing is the second one turned to the right. -/
theorem slides_of_turnRight {z x o : Bool} (h : Holds E (turnRight z x o)) (h' : Holds E (zag x)) :
    Holds E (slideCap z x o) ∧ Holds E (slideCup z x o) := by
  have hr : ∀ r ∈ [turnRight z x o, zag x], Holds E r := by simp [h, h']
  constructor
  · refine hE.holds_of_run hr [([!x], cross z x o, []), ([], cap x, [z])] [!x, z, x] [z]
      [] [(2, 0), (1, 2), (1, 1), (3, 0)] ?_
    clear h h' hr
    revert z x o
    decide
  · refine hE.holds_of_run hr [([z], cup x, []), ([], cross z x o, [!x])] [z] [x, z, !x]
      [] [(2, 1), (1, 0), (1, 1), (3, 2)] ?_
    clear h h' hr
    revert z x o
    decide

/-- A crossing is turned to the left and to the right when strands may cross either leg of a cap. -/
theorem turns_of_slideCap {z x o : Bool} (h : Holds E (slideCap z x o)) (h' : Holds E (zig x))
    (h'' : Holds E (zag x)) : Holds E (turnLeft z x o) ∧ Holds E (turnRight z x o) := by
  constructor
  · have hr : ∀ r ∈ [slideCap z x o, zag x], Holds E r := by simp [h, h'']
    refine hE.holds_of_run hr
      [([!x, z], cup x, []), ([!x], cross z x o, [!x]), ([], cap x, [z, !x])] [!x, z] [z, !x]
      [(2, 1), (1, 0), (3, 1)] [] ?_
    clear h h' h'' hr
    revert z x o
    decide
  · have hr : ∀ r ∈ [zig x, (slideCap z x o).swap], Holds E r := by simp [h', hE.swap h]
    refine hE.holds_of_run hr
      [([], cup x, [z, x]), ([x], cross (!x) z (!o), [x]), ([x, z], cap x, [])] [z, x] [x, z]
      [(3, 1), (0, 0), (2, 1)] [] ?_
    clear h h' h'' hr
    revert z x o
    decide

end IsCongruence

/-- A congruence contains the moves of Turaev's list for oriented tangles, in which all crossings
are crossings of upward strands and turned crossings of upward strands. -/
structure IsUpward (E : List Bool → List Bool → List OLayer → List OLayer → Prop) : Prop extends
    IsCongruence E where
  holds_zig (x : Bool) : Holds E (zig x)
  holds_zag (x : Bool) : Holds E (zag x)
  holds_turnLeft (z o : Bool) : Holds E (turnLeft z true o)
  holds_turnRight (z o : Bool) : Holds E (turnRight z false o)
  holds_kink_up (o : Bool) : Holds E (kink true o)
  holds_second_up (o : Bool) : Holds E (second true true o)
  holds_second_left : Holds E (second true false false)
  holds_second_right : Holds E (second false true true)
  holds_third_up : Holds E (third true true true true true true)

namespace IsUpward

variable {E : List Bool → List Bool → List OLayer → List OLayer → Prop} (hE : IsUpward E)
include hE

theorem slides (z x o : Bool) : Holds E (slideCap z x o) ∧ Holds E (slideCup z x o) := by
  cases x
  · exact hE.slides_of_turnRight (hE.holds_turnRight z o) (hE.holds_zag false)
  · exact hE.slides_of_turnLeft (hE.holds_turnLeft z o) (hE.holds_zig true)

/-- The second Reidemeister move for two strands gives the move for the same strands with the other
directions. -/
theorem second_flip {x y o : Bool} (h : Holds E (second x y o)) :
    Holds E (second (!y) (!x) (!o)) := by
  have hr : ∀ r ∈ [second x y o, zag x,
      zag y, (slideCup x y o).swap, (slideCup (!y) x (!o)).swap,
      (slideCap y x (!o)).swap, (slideCap (!x) y o).swap], Holds E r := by
    simp [h, hE.holds_zag, hE.swap (hE.slides _ _ _).1, hE.swap (hE.slides _ _ _).2]
  refine hE.holds_of_run hr
    [([], cross (!y) (!x) (!o), []), ([!x], cup x, [!y]), ([], cap x, [!x, !y]),
      ([!x, !y], cup y, []), ([!x], cap y, [!y]), ([], cross (!x) (!y) o, [])] [!y, !x] [!y, !x]
    [(3, 1), (4, 1)] [(0, 2), (0, 1), (0, 0), (0, 3), (0, 2), (8, 1), (0, 2), (0, 1), (0, 3),
      (7, 2), (0, 4), (0, 3), (0, 2), (6, 1), (0, 0), (5, 1), (2, 2), (1, 1), (3, 0), (4, 0)] ?_
  clear h hr
  revert x y o
  decide

theorem holds_second (x y o : Bool) : Holds E (second x y o) := by
  rcases x with _ | _ <;> rcases y with _ | _
  · simpa using hE.second_flip (hE.holds_second_up !o)
  · cases o
    · exact hE.second_flip hE.holds_second_right
    · exact hE.holds_second_right
  · cases o
    · exact hE.holds_second_left
    · exact hE.second_flip hE.holds_second_left
  · exact hE.holds_second_up o

theorem holds_kink (x o : Bool) : Holds E (kink x o) := by
  cases x
  swap
  · exact hE.holds_kink_up o
  have hr : ∀ r ∈ [slideCap false true (!o), kink true (!o),
      (slideCup true false o).swap, second true false o,
      zig false, zag true], Holds E r := by
    simp [hE.holds_zig, hE.holds_zag, hE.holds_kink_up, hE.holds_second, (hE.slides _ _ _).1,
      hE.swap (hE.slides _ _ _).2]
  refine hE.holds_of_run hr
    [([false], cup true, []), ([false], cup false, [true, false]),
      ([false, false], cross true true (!o), [false]),
      ([false], cross false true (!o), [true, false]), ([], cap true, [false, true, false]),
      ([false], cap false, [])] [false] [false]
    [(2, 3), (1, 0), (0, 4), (0, 3), (3, 1)] [(4, 1), (5, 2), (1, 1), (6, 2), (7, 0)] ?_
  clear hr
  revert o
  decide

/-- The third Reidemeister move for three strands gives the move for the same strands after a turn
of the picture, in which the last strand becomes the first one and changes its direction. -/
theorem third_turn {x y z o₁ o₂ o₃ : Bool} (h : Holds E (third x y z o₁ o₂ o₃)) :
    Holds E (third (!z) x y (!o₂) (!o₃) o₁) := by
  have hr : ∀ r ∈ [(slideCup x z o₂).swap, (slideCup y z o₃).swap,
      (third x y z o₁ o₂ o₃).swap, slideCap y z o₃, slideCap x z o₂,
      zag z], Holds E r := by
    simp [hE.swap h, hE.holds_zag, (hE.slides _ _ _).1, hE.swap (hE.slides _ _ _).2]
  refine hE.holds_of_run hr
    [([!z], cup z, [x, y]), ([], cap z, [!z, x, y]), ([], cross (!z) x (!o₂), [y]),
      ([x], cross (!z) y (!o₃), []), ([], cross x y o₁, [!z])] [!z, x, y] [y, x, !z]
    [(7, 0)] [(0, 1), (2, 0), (0, 2), (0, 1), (3, 0), (0, 3), (4, 1), (5, 3), (1, 2), (6, 3),
      (1, 0), (1, 1), (1, 2), (7, 3)] ?_
  clear h hr
  revert x y z o₁ o₂ o₃
  decide

/-- The third Reidemeister move for three strands gives the move for the same strands after an
exchange of the last two. -/
theorem third_last {x y z o₁ o₂ o₃ : Bool} (h : Holds E (third x y z o₁ o₂ o₃)) :
    Holds E (third x z y o₂ o₁ (!o₃)) := by
  have hr : ∀ r ∈ [third x y z o₁ o₂ o₃, second y z o₃,
      second z y (!o₃)], Holds E r := by
    simp [h, hE.holds_second]
  refine hE.holds_of_run hr
    [([x], cross z y (!o₃), []), ([], cross x y o₁, [z]), ([y], cross x z o₂, []),
      ([], cross y z o₃, [x]), ([], cross z y (!o₃), [x])] [x, z, y] [y, z, x]
    [(2, 1), (4, 0)] [(3, 3)] ?_
  clear h hr
  revert x y z o₁ o₂ o₃
  decide

/-- The third Reidemeister move for three strands gives the move for the same strands after an
exchange of the first two. -/
theorem third_first {x y z o₁ o₂ o₃ : Bool}
    (h : Holds E (third x y z o₁ o₂ o₃)) :
    Holds E (third y x z (!o₁) o₃ o₂) := by
  have hr : ∀ r ∈ [third x y z o₁ o₂ o₃, second x y o₁,
      second y x (!o₁)], Holds E r := by
    simp [h, hE.holds_second]
  refine hE.holds_of_run hr
    [([], cross y x (!o₁), [z]), ([], cross x y o₁, [z]), ([y], cross x z o₂, []),
      ([], cross y z o₃, [x]), ([z], cross y x (!o₁), [])] [y, x, z] [z, x, y]
    [(2, 1), (3, 3)] [(4, 0)] ?_
  clear h hr
  revert x y z o₁ o₂ o₃
  decide

/-- In the third Reidemeister move the last strand may change its direction. -/
theorem third_flip {x y z o₁ o₂ o₃ : Bool} (h : Holds E (third x y z o₁ o₂ o₃)) :
    Holds E (third x y (!z) o₁ o₂ o₃) := by
  simpa using hE.third_last (hE.third_first (hE.third_turn h))

theorem holds_third (x y z o : Bool) : Holds E (third x y z o o o) := by
  have last {x y o₁ o₂ o₃ : Bool} (h : Holds E (third x y true o₁ o₂ o₃))
      (z : Bool) : Holds E (third x y z o₁ o₂ o₃) := by
    cases z
    · exact hE.third_flip h
    · exact h
  have middle {x z o₁ o₂ o₃ : Bool} (h : Holds E (third x true z o₁ o₂ o₃))
      (y : Bool) : Holds E (third x y z o₁ o₂ o₃) := by
    simpa using hE.third_last (last (hE.third_last h) y)
  have first {y z o₁ o₂ o₃ : Bool} (h : Holds E (third true y z o₁ o₂ o₃))
      (x : Bool) : Holds E (third x y z o₁ o₂ o₃) := by
    simpa using hE.third_first (middle (hE.third_first h) x)
  have up : Holds E (third true true true o o o) := by
    cases o
    · exact hE.third_first (hE.third_last (hE.third_first hE.holds_third_up))
    · exact hE.holds_third_up
  exact last (middle (first up x) y) z

/-- A congruence with the moves of upward crossings contains the moves of regular isotopy. -/
theorem holds_of_move {M N : List OLayer} (h : Move not PEmpty.elim PEmpty.elim M N) :
    Holds E (M, N) := by
  rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, f, -⟩
  · exact ⟨_, _, hE.heights g h m⟩
  · exact hE.holds_zig x
  · exact hE.holds_zag x
  · exact (hE.slides z x o).1
  · exact (hE.slides z x o).2
  · exact hE.holds_second x y o
  · exact hE.holds_third x y z o
  · exact f.elim

/-- A congruence with the moves of upward crossings contains the first Reidemeister move. -/
theorem holds_of_kinkMove {M N : List OLayer} (h : Published2.LayeredTangle.KinkMove not M N) :
    Holds E (M, N) := by
  obtain ⟨x, o, rfl, rfl⟩ := h
  exact hE.holds_kink x o

end IsUpward

end ComplementaryLemmas.OrientedTuraevMoves
