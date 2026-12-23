/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.StripTangle.PictureMotion
import Canon.Lemmas.Tangle.BraidMotion
import Canon.Lemmas.Tangle.ElementaryProducts

/-!
# The second and third Reidemeister moves as motions

Two opposite crossings of two strands, and the two sides of the braid relation, are pictures of
strands in layers, which move to each other.

## Main results

* `Diagram.StripTangle.picturesMove_second`, `Diagram.StripTangle.picturesMove_third`: the moves.
-/

open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions.UndirectedTangle
open Set TangleB

namespace Diagram.StripTangle

/-- The picture of a crossing. -/
theorem shows_crossing (p s t : Bool) : Shows 2 2 [(0, .inl p, 0)] (crossing p s t) := by
  have h := isMorseWord_crossing p (!s) (!t)
  rw [Bool.not_not, Bool.not_not] at h
  exact ⟨by simp [crossing_botWord, crossing_topWord], _, h, rfl⟩

/-- The picture of a cap. -/
theorem shows_cap (s : Bool) : Shows 2 0 [(0, .inr false, 0)] (cap s) :=
  ⟨by simp [cap_botWord, cap_topWord], _, isMorseWord_cap s, rfl⟩

/-- The picture of a cup. -/
theorem shows_cup (s : Bool) : Shows 0 2 [(0, .inr true, 0)] (cup s) :=
  ⟨by simp [cup_botWord, cup_topWord], _, isMorseWord_cup s, rfl⟩

/-- Vertical strands have no pictures. -/
theorem shows_strands (v : List Bool) : Shows v.length v.length [] (strands v) :=
  ⟨by simp [strands_botWord, strands_topWord], _, isMorseWord_strands v, rfl⟩

/-- The oriented image of two sideways strands. -/
theorem orientedCarrier_stairs_two {w : ℝ} {a : Fin 2 → ℝ} {m : Fin 2 → ℝ × ℝ}
    (h : IsStairs 1 w a fun i => [m i]) : (stairs h).orientedCarrier =
      curveRays (Curve.crossArc (a 0) (m 0).1 (m 0).2) (Icc 0 1) ∪
        curveRays (Curve.crossArc (a 1) (m 1).1 (m 1).2) (Icc 0 1) := by
  have e : ∀ i, curveRays (Curve.stairArc (a i) [m i]) (Icc 0 ((1 : ℕ) : ℝ)) =
      curveRays (Curve.crossArc (a i) (m i).1 (m i).2) (Icc 0 1) := fun i => by
    rw [Nat.cast_one, curveRays_stairArc_singleton]
  rw [orientedCarrier_stairs, iUnion_congr e]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]

/-- **The second Reidemeister move** is a motion. -/
theorem picturesMove_second (p : Bool) :
    PicturesMove 2 2 [(0, .inl (!p), 0), (0, .inl p, 0)] [] := by
  let a : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  let e : Fin 2 → ℝ := ![-crossSign p, crossSign p]
  let m : Fin 2 → ℝ × ℝ := ![(1, -crossSign p), (-1, crossSign p)]
  let m' : Fin 2 → ℝ × ℝ := ![(-1, -crossSign p), (1, crossSign p)]
  have hlay (i j : Fin 2) (hij : i ≠ j) :
      Curve.StairLayered (e i - e j) (a i) [m i, m' i] (a j) [m j, m' j] := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (cases p <;> norm_num [Curve.StairLayered, a, e, m, m', crossSign])
  have hlay' (i j : Fin 2) (hij : i ≠ j) :
      Curve.StairLayered (e i - e j) (a i) [(0, 0), (0, 0)] (a j) [(0, 0), (0, 0)] := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | norm_num [Curve.StairLayered, a]
  have h : IsStairs (1 + 1) 2 a fun i => m i :: [m' i] :=
    isStairs_of_layered (by norm_num) two_pos (fun _ => rfl)
      (fun i => by fin_cases i <;> norm_num [Curve.StairIn, a, m, m'])
      (fun i x hx => by
        fin_cases i <;> cases p <;> simp [m, m', crossSign] at hx <;> rcases hx with rfl | rfl <;>
          norm_num) e hlay
  have h' : IsStairs (1 + 1) 2 a fun _ => (0, 0) :: [(0, 0)] :=
    isStairs_of_layered (by norm_num) two_pos (fun _ => rfl)
      (fun i => by fin_cases i <;> norm_num [Curve.StairIn, a]) (fun i x hx => by simp_all) e hlay'
  have hP : IsProduct (crossing p true true) (crossing (!p) true true) (stairs h) := by
    refine (isProduct_iff_of_eq (T₁ := crossing p true true) (T₂ := crossing (!p) true true)
      (T₁' := stairs (h.tail one_pos)) (T₂' := stairs h.head) rfl Nat.cast_one.symm ?_ rfl
      Nat.cast_one.symm ?_ rfl rfl rfl).2 (isProduct_stairs h one_pos)
    · rw [orientedCarrier_of_two_arcs, orientedCarrier_stairs_two, union_comm]
      show curveRays (Curve.crossArc (3 / 2) (-1) (-crossSign p)) _ ∪
        curveRays (Curve.crossArc (1 / 2) 1 (crossSign p)) _ =
          curveRays (Curve.crossArc (1 / 2 + 1) (-1) (-crossSign p)) _ ∪
            curveRays (Curve.crossArc (3 / 2 + -1) 1 (crossSign p)) _
      norm_num
    · rw [orientedCarrier_of_two_arcs, orientedCarrier_stairs_two]
      show curveRays (Curve.crossArc (1 / 2) 1 (crossSign !p)) _ ∪
        curveRays (Curve.crossArc (3 / 2) (-1) (-crossSign !p)) _ =
          curveRays (Curve.crossArc (1 / 2) 1 (-crossSign p)) _ ∪
            curveRays (Curve.crossArc (3 / 2) (-1) (crossSign p)) _
      rw [crossSign_not, neg_neg]
  have hP' : IsProduct (strands [false, false]) (strands [false, false]) (stairs h') := by
    refine (isProduct_iff_of_eq (T₁ := strands [false, false]) (T₂ := strands [false, false])
      (T₁' := stairs (h'.tail one_pos)) (T₂' := stairs h'.head) ?_ Nat.cast_one.symm ?_ ?_
      Nat.cast_one.symm ?_ rfl rfl rfl).2 (isProduct_stairs h' one_pos)
    · show max 1 (((2 : ℕ)) : ℝ) = 2
      norm_num
    · rw [orientedCarrier_of_two_arcs, orientedCarrier_stairs_two]
      show curveRays (Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false) _ ∪
        curveRays (Curve.strand (1 / 2 + ((1 : ℕ) : ℝ)) 1 false) _ =
          curveRays (Curve.crossArc (1 / 2 + 0) 0 0) _ ∪
            curveRays (Curve.crossArc (3 / 2 + 0) 0 0) _
      rw [Curve.strand_eq_crossArc, Curve.strand_eq_crossArc]
      norm_num
    · show max 1 (((2 : ℕ)) : ℝ) = 2
      norm_num
    · rw [orientedCarrier_of_two_arcs, orientedCarrier_stairs_two]
      show curveRays (Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false) _ ∪
        curveRays (Curve.strand (1 / 2 + ((1 : ℕ) : ℝ)) 1 false) _ =
          curveRays (Curve.crossArc (1 / 2) 0 0) _ ∪ curveRays (Curve.crossArc (3 / 2) 0 0) _
      rw [Curve.strand_eq_crossArc, Curve.strand_eq_crossArc]
      norm_num
  refine ⟨_, _, stairs h, stairs h', stairs_hasVerticalEnds _, rfl, rfl,
    movesIn_stairs h h' (fun i => ?_) (e := e) (fun i => ?_) (fun i j hij => ?_) hlay hlay',
    (shows_crossing p true true).isProduct hP (shows_crossing (!p) true true),
    (shows_strands [false, false]).isProduct hP' (shows_strands [false, false])⟩
  · fin_cases i <;> norm_num [m, m']
  · fin_cases i <;> cases p <;> norm_num [e, crossSign]
  · fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; cases p <;> norm_num [e, crossSign] at hij)

/-- **The third Reidemeister move** is a motion. -/
theorem picturesMove_third : PicturesMove 3 3
    [(0, .inl true, 1), (1, .inl true, 0), (0, .inl true, 1)]
    [(1, .inl true, 0), (0, .inl true, 1), (1, .inl true, 0)] := by
  have hA := isTensor_tensor (crossing true true true) (strands [false]) rfl
  have hB := isTensor_tensor (strands [false]) (crossing true true true) rfl
  have sA := (shows_crossing true true true).isTensor_left hA (shows_strands [false])
  have sB := (shows_strands [false]).isTensor_right hB (shows_crossing true true true)
  obtain ⟨P, h₁, h₂⟩ := exists_isProduct_braidLeft true hA hB
  obtain ⟨P', h₁', h₂'⟩ := exists_isProduct_braidRight true hA hB
  refine ⟨_, _, braidLeft true, braidRight true, stairs_hasVerticalEnds _, rfl, rfl,
    movesIn_stairs _ _ (fun i => ?_) (e := braidLevel (crossSign true)) (fun i => ?_)
      (fun i j hij => ?_) (stairLayered_braidLeft true) (stairLayered_braidRight true),
    (sA.isProduct h₁ sB).isProduct h₂ sA, (sB.isProduct h₁' sA).isProduct h₂' sB⟩
  · fin_cases i <;> norm_num (config := { decide := true }) [braidMoves]
  · fin_cases i <;> norm_num [braidLevel, crossSign]
  · fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; norm_num [braidLevel, crossSign] at hij)

end Diagram.StripTangle
