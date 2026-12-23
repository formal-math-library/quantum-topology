/-
Crossings with one strand doubled.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Values

/-!
# Crossings with one strand doubled

A strand that crosses two parallel ones has, by the hexagon relations, the value of one crossing
with the second strand cabled.

## Main definitions and results

* `FiniteTypeFoundations.oneCrossing`, `crossPairRight`, `crossPairLeft`: the diagrams.
* `FiniteTypeFoundations.compositeValue_oneCrossing` and its relatives: their values.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix)
open Relations

/-- A crossing of two strands, `x y` on top and `y x` below. -/
def oneCrossing (p x y : Bool) : QTangleDecomposition (Fin 2) where
  levels := [⟨.crossing p (.of ()) 0 (hi := by decide), .of x * .of y, .of y * .of x, rfl, rfl,
    by cases p <;> cases x <;> cases y <;> decide⟩]
  top := .of x * .of y
  bottom := .of y * .of x
  joins := rfl
  closed := fun _ => false
  walk := ![along x [(0, 0), (1, 1)], along y [(0, 1), (1, 0)]]
  walk_nodup := by cases p <;> cases x <;> cases y <;> decide
  covers := by cases p <;> cases x <;> cases y <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases x <;> cases y <;> decide
  walk_arc := by cases p <;> cases x <;> cases y <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand crosses two parallel ones, from the top left to the bottom right. -/
def crossPairRight (p c a : Bool) : QTangleDecomposition (Fin 3) where
  levels := [moveDown c a a, crossLeft p c a a, moveUp a c a, crossRight p a c a, moveDown a a c]
  top := rightTriple c a a
  bottom := leftTriple a a c
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 0), (1, 0), (2, 1), (3, 1), (4, 2), (5, 2)],
    along a [(0, 1), (1, 1), (2, 0), (3, 0), (4, 0), (5, 0)],
    along a [(0, 2), (1, 2), (2, 2), (3, 2), (4, 1), (5, 1)]]
  walk_nodup := by cases p <;> cases a <;> cases c <;> decide
  covers := by cases p <;> cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases p <;> cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A strand crosses two parallel ones, from the top right to the bottom left. -/
def crossPairLeft (p c a : Bool) : QTangleDecomposition (Fin 3) where
  levels := [moveUp a a c, crossRight p a a c, moveDown a c a, crossLeft p a c a, moveUp c a a]
  top := leftTriple a a c
  bottom := rightTriple c a a
  joins := rfl
  closed := fun _ => false
  walk := ![along c [(0, 2), (1, 2), (2, 1), (3, 1), (4, 0), (5, 0)],
    along a [(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (5, 1)],
    along a [(0, 1), (1, 1), (2, 2), (3, 2), (4, 2), (5, 2)]]
  walk_nodup := by cases p <;> cases a <;> cases c <;> decide
  covers := by cases p <;> cases a <;> cases c <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by cases a <;> cases c <;> decide
  walk_arc := by cases p <;> cases a <;> cases c <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The levels of the strand `0` that crosses the pair of the strands `1` and `2` to the right. -/
theorem slide_right (h : IsAssociator R Φ) (p : Bool) :
    Φ * ((if p then rMatrix R (0 : Fin 3) 1 else (rMatrix R (0 : Fin 3) 1)⁻¹).val *
        (pull R ![some 1, some 0, some 2] (Ring.inverse Φ) *
          ((if p then rMatrix R (0 : Fin 3) 2 else (rMatrix R (0 : Fin 3) 2)⁻¹).val *
            pull R ![some 2, some 0, some 1] Φ))) = pairTwist R p := by
  cases p
  · have e : h.unit * ((rMatrix R (0 : Fin 3) 1)⁻¹ *
        (pullU R ![some 1, some 0, some 2] h.unit⁻¹ * ((rMatrix R (0 : Fin 3) 2)⁻¹ *
          pullU R ![some 2, some 0, some 1] h.unit))) =
        pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1)⁻¹ := by
      rw [map_inv, map_inv]
      calc _ = h.unit * (rMatrix R (0 : Fin 3) 2 * pullU R ![some 1, some 0, some 2] h.unit *
            rMatrix R (0 : Fin 3) 1)⁻¹ * pullU R ![some 2, some 0, some 1] h.unit := by group
        _ = _ := by rw [← (hexagons h).1]; group
    rw [inverse_eq_unit h]
    exact congrArg Units.val e
  · exact slide_under h

/-- The levels of the strand `0` that crosses the pair of the strands `1` and `2` to the left. -/
theorem slide_left (h : IsAssociator R Φ) (p : Bool) :
    pull R ![some 2, some 0, some 1] (Ring.inverse Φ) *
        ((if p then rMatrix R (0 : Fin 3) 2 else (rMatrix R (0 : Fin 3) 2)⁻¹).val *
          (pull R ![some 1, some 0, some 2] Φ *
            ((if p then rMatrix R (0 : Fin 3) 1 else (rMatrix R (0 : Fin 3) 1)⁻¹).val *
              Ring.inverse Φ))) = pairTwist R p := by
  cases p
  · have e : pullU R ![some 2, some 0, some 1] h.unit⁻¹ * ((rMatrix R (0 : Fin 3) 2)⁻¹ *
        (pullU R ![some 1, some 0, some 2] h.unit * ((rMatrix R (0 : Fin 3) 1)⁻¹ * h.unit⁻¹))) =
        pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1)⁻¹ := by
      rw [map_inv, map_inv, ← (hexagons h).2]
      group
    rw [inverse_eq_unit h]
    exact congrArg Units.val e
  · exact slide_over h

/-- The value of a crossing. -/
theorem compositeValue_oneCrossing (p x y : Bool) : (oneCrossing p x y).compositeValue Φ =
    glue R (fun i => (i, 0)) ![!x, !y]
      (if p then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[0, 1], [1, 0]] : List (List (Fin 2))) := ⟨_, rfl⟩
  have ht : (oneCrossing p x y).IsThreading t (fun i => (i, 0)) ![!x, !y] := by
    subst ht0
    cases p <;> cases x <;> cases y <;> exact ⟨by decide, by decide, by decide, by decide⟩
  rw [ht.compositeValue_eq (fun i j h => (Prod.mk.inj h).1) Φ]
  refine congrArg _ ?_
  subst ht0
  refine (show _ = pull R _ _ * 1 from rfl).trans ?_
  rw [mul_one]
  refine pull_value_crossing Φ (pos := p) (show 0 + 1 < 2 by decide) _ ?_ ?_
  all_goals cases p <;> cases x <;> cases y <;> decide

/-- The value of a strand that crosses two parallel ones to the right. -/
theorem compositeValue_crossPairRight (h : IsAssociator R Φ) (p c a : Bool) :
    (crossPairRight p c a).compositeValue Φ =
      glue R (fun i => (i, 0)) ![!c, !a, !a] (pairTwist R p) := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[0, 1, 2], [0, 1, 2], [1, 0, 2], [1, 0, 2], [1, 2, 0],
    [1, 2, 0]] : List (List (Fin 3))) := ⟨_, rfl⟩
  have ht : (crossPairRight p c a).IsThreading t (fun i => (i, 0)) ![!c, !a, !a] := by
    subst ht0
    cases p <;> cases a <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  rw [ht.compositeValue_eq (fun i j h => (Prod.mk.inj h).1) Φ]
  refine congrArg _ ?_
  subst ht0
  refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * 1))))
    from rfl).trans ?_
  rw [mul_one, ← slide_right h]
  refine congrArg₂ (· * ·) ((pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans
      (pull_three ?_))
    (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := p) (show 0 + 1 < 3 by decide) _ ?_ ?_)
    (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 0, some 2] ?_)
    (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := p) (show 1 + 1 < 3 by decide) _ ?_ ?_)
    (pull_value_move Φ _ ![some 2, some 0, some 1] ?_))))
  all_goals cases p <;> cases a <;> cases c <;> decide

/-- The value of a strand that crosses two parallel ones to the left. -/
theorem compositeValue_crossPairLeft (h : IsAssociator R Φ) (p c a : Bool) :
    (crossPairLeft p c a).compositeValue Φ =
      glue R (fun i => (i, 0)) ![!c, !a, !a] (pairTwist R p) := by
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[1, 2, 0], [1, 2, 0], [1, 0, 2], [1, 0, 2], [0, 1, 2],
    [0, 1, 2]] : List (List (Fin 3))) := ⟨_, rfl⟩
  have ht : (crossPairLeft p c a).IsThreading t (fun i => (i, 0)) ![!c, !a, !a] := by
    subst ht0
    cases p <;> cases a <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  rw [ht.compositeValue_eq (fun i j h => (Prod.mk.inj h).1) Φ]
  refine congrArg _ ?_
  subst ht0
  refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * 1))))
    from rfl).trans ?_
  rw [mul_one, ← slide_left h, rMatrix_comm R (i := (0 : Fin 3)) (j := 2) (by decide),
    rMatrix_comm R (i := (0 : Fin 3)) (j := 1) (by decide)]
  refine congrArg₂ (· * ·) (pull_value_move Φ _ ![some 2, some 0, some 1] ?_)
    (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := p) (show 1 + 1 < 3 by decide) _ ?_ ?_)
    (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 0, some 2] ?_)
    (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := p) (show 0 + 1 < 3 by decide) _ ?_ ?_)
    ((pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans (pull_three ?_)))))
  all_goals cases p <;> cases a <;> cases c <;> decide

/-- The crossing of the pair of strands does not depend on the order of its two strands. -/
theorem pull_crossing_pair (p : Bool) : pull R ![some 1, some 0, some 0]
    (if p then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val = pairTwist R p := by
  have e : pullU R ![some 1, some 0] (rMatrix R (0 : Fin 2) 1) = rMatrix R (0 : Fin 2) 1 := by
    rw [pullU_rMatrix_of_filter R _ (a := 1) (b := 0) (by decide) (by decide) (by decide),
      rMatrix_comm R (by decide)]
  have e' : pullU R ![some 1, some 0, some 0] (rMatrix R (0 : Fin 2) 1) =
      pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) := by
    conv_lhs => rw [← e]
    exact pullU_pullU_eq R _ _ _ (by decide) _
  cases p
  · refine congrArg Units.val (?_ : pullU R _ _⁻¹ = pullU R _ _⁻¹)
    rw [map_inv, map_inv, e']
  · exact congrArg Units.val e'

end FiniteTypeFoundations

end
