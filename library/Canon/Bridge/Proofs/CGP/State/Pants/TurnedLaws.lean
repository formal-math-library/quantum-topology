/-
The turned diagrams of the laws of pants, in degrees.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.TurnedEvaluation
import Canon.Bridge.Proofs.CGP.State.Reflect.Turn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Evaluation

/-!
# The turned diagrams of the laws of pants in degrees

The turned forms of the two nested pictures, of the picture of the unit and of the snake, with
the lines given by degrees, and their values.

## Main results

* `Canon.UnrolledWeightModule.eval_eq_of_turnedNest`
* `Canon.UnrolledWeightModule.exists_eval_turnedSnake`
* `Canon.UnrolledWeightModule.eval_turned_nestDiagram`,
  `Canon.UnrolledWeightModule.eval_turned_unitDiagram`,
  `Canon.PantsShell.exists_eval_turned_snake`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

omit [r.AtLeastTwo] in
/-- The indices of the lines of the degrees read from the right. -/
theorem degreeIndices_reverse (ks : List ℤ) :
    (degreeIndices r ks).reverse = degreeIndices r ks.reverse := by
  simp [degreeIndices, List.filter_reverse, List.map_reverse]

/-- The line of the degrees read from the right. -/
theorem lineEnds_degreeIndices_reverse (ks : List ℤ) :
    (lineEnds r (degreeIndices r ks)).reverse = lineEnds r (degreeIndices r ks.reverse) := by
  rw [← degreeIndices_reverse]
  exact List.map_reverse.symm

omit [r.AtLeastTwo] in
/-- Two degrees have the indices of their sum. -/
theorem sum_degreeIndices_merge (j j' : ℤ) :
    (degreeIndices r [j, j']).sum = (degreeIndices r [j + j']).sum := by
  rw [sum_degreeIndices, sum_degreeIndices]
  simp

variable (A B : List (TangleEnd (UnrolledWeightModule r)))
  (a b : TangleEnd (UnrolledWeightModule r)) (k l p : ℤ)

/-- **The two turned nests have one value.** -/
theorem eval_eq_of_turnedNest {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d d' : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) s t)
    (hd : d.slices =
      [⟨A ++ lineEnds r (degreeIndices r [k]), .cap a,
          lineEnds r (degreeIndices r [l]) ++ [b, b.flip] ++ lineEnds r (degreeIndices r [p]) ++ B⟩,
        ⟨A, fusionGenerator (degreeIndices r [k, l]) (degreeIndices r [k + l])
            (sum_degreeIndices_merge k l),
          [b, b.flip] ++ lineEnds r (degreeIndices r [p]) ++ B⟩,
        ⟨A ++ lineEnds r (degreeIndices r [k + l]), .cap b,
          lineEnds r (degreeIndices r [p]) ++ B⟩,
        ⟨A, fusionGenerator (degreeIndices r [k + l, p]) (degreeIndices r [k + l + p])
            (sum_degreeIndices_merge (k + l) p), B⟩])
    (hd' : d'.slices =
      [⟨A ++ lineEnds r (degreeIndices r [k]) ++ [a, a.flip] ++ lineEnds r (degreeIndices r [l]),
          .cap b, lineEnds r (degreeIndices r [p]) ++ B⟩,
        ⟨A ++ lineEnds r (degreeIndices r [k]) ++ [a, a.flip],
          fusionGenerator (degreeIndices r [l, p]) (degreeIndices r [l + p])
            (sum_degreeIndices_merge l p), B⟩,
        ⟨A ++ lineEnds r (degreeIndices r [k]), .cap a,
          lineEnds r (degreeIndices r [l + p]) ++ B⟩,
        ⟨A, fusionGenerator (degreeIndices r [k, l + p]) (degreeIndices r [k + l + p])
            (by rw [add_assoc]; exact sum_degreeIndices_merge k (l + p)), B⟩]) :
    d.eval id (fun _ _ f => f) = d'.eval id (fun _ _ f => f) := by
  refine eval_eq_of_mergings A B a b
    (p := degreeIndices r [k]) (q := degreeIndices r [l]) (k := degreeIndices r [p])
    (m := degreeIndices r [k + l]) (m' := degreeIndices r [l + p])
    (n := degreeIndices r [k + l + p]) ?_ ?_ ?_ ?_ d d' (hd.trans ?_) (hd'.trans ?_)
  · rw [← degreeIndices_pair]; exact sum_degreeIndices_merge k l
  · rw [← degreeIndices_pair]; exact sum_degreeIndices_merge (k + l) p
  · rw [← degreeIndices_pair]; exact sum_degreeIndices_merge l p
  · rw [← degreeIndices_pair, add_assoc]; exact sum_degreeIndices_merge k (l + p)
  · simp only [fusionGenerator_congr (degreeIndices_pair _ _) rfl]
  · simp only [fusionGenerator_congr (degreeIndices_pair _ _) rfl]

omit [r.AtLeastTwo] in
private theorem sum_opposite (j : ℤ) :
    ([] : List ℤ).sum =
      [if Even r then j else 2 * j, if Even r then -j else 2 * -j].sum := by
  simp only [List.sum_cons, List.sum_nil]
  split <;> ring

/-- **The turned snake of a degree is a non-zero multiple of vertical strands.** -/
theorem exists_eval_turnedSnake (V : UnrolledWeightModule r) {j : ℤ} (hj : j ≠ 0)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    (hs : s = [(V, true), (lineModule r (if Even r then j else 2 * j), false), (V, false)])
    (ht : t = s)
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t)
    (hd : d.slices =
      [⟨[(V, true), (lineModule r (if Even r then j else 2 * j), false)],
          fusionGenerator (degreeIndices r [j + -j]) (degreeIndices r [j, -j])
            (sum_degreeIndices_merge j (-j)).symm, [(V, false)]⟩,
        ⟨[(V, true)], .cap (lineModule r (if Even r then j else 2 * j), false),
          [(lineModule r (if Even r then -j else 2 * -j), true), (V, false)]⟩,
        ⟨[(V, true)], .cup (lineModule r (if Even r then j else 2 * j), false),
          [(lineModule r (if Even r then -j else 2 * -j), true), (V, false)]⟩,
        ⟨[(V, true), (lineModule r (if Even r then j else 2 * j), false)],
          fusionGenerator (degreeIndices r [j, -j]) (degreeIndices r [j + -j])
            (sum_degreeIndices_merge j (-j)), [(V, false)]⟩]) :
    ∃ a : ℂ, a ≠ 0 ∧
      d.eval id (fun _ _ f => f) = a • eqToHom (congrArg (endsObject id) ht.symm) := by
  subst ht
  subst hs
  have hB : degreeIndices r [j + -j] = [] := by simp [degreeIndices]
  have hT : degreeIndices r [j, -j] =
      [if Even r then j else 2 * j, if Even r then -j else 2 * -j] := by
    simp [degreeIndices, hj]
  simp only [fusionGenerator_congr hB hT, fusionGenerator_congr hT hB] at hd
  obtain ⟨c, hc, e⟩ := exists_eval_turnedPair (V, true) (V, false)
    (if Even r then -j else 2 * -j) (if Even r then j else 2 * j) (sum_opposite j) d hd
  exact ⟨c, hc, e.trans (by rw [eqToHom_refl])⟩

/-- A coupon of lines turned over is the coupon of the lines read from the right. -/
theorem turned_fusionGenerator (s t : List ℤ) (h : s.sum = t.sum) :
    (fusionGenerator (r := r) s t h).turnedOver = fusionGenerator t.reverse s.reverse
      (by rw [List.sum_reverse, List.sum_reverse]; exact h.symm) :=
  congrArg (fun L : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) ↦
    Generator.coupon L.box) (turnedLabel_lineFusionLabel s t h)

/-- A coupon of lines of degrees turned over. -/
theorem turned_fusionGenerator_degreeIndices (js ks : List ℤ)
    (h : (degreeIndices r js).sum = (degreeIndices r ks).sum) :
    (fusionGenerator (r := r) (degreeIndices r js) (degreeIndices r ks) h).turnedOver =
      fusionGenerator (degreeIndices r ks.reverse) (degreeIndices r js.reverse)
        (by simp only [← degreeIndices_reverse, List.sum_reverse]; exact h.symm) :=
  (turned_fusionGenerator ..).trans
    (fusionGenerator_congr (degreeIndices_reverse ks) (degreeIndices_reverse js) _)

/-- **The two nested pictures turned over have one value.** -/
theorem eval_turned_nestDiagram :
    (nestLeftDiagram r A B a b k l p).turned.eval id (fun _ _ f => f) =
      (nestRightDiagram r A B a b k l p).turned.eval id (fun _ _ f => f) := by
  refine eval_eq_of_turnedNest B.reverse A.reverse b.flip a.flip k l p _ _ ?_ ?_
  · simp [nestLeftDiagram, nestLeftSlices, Slice.turnedOver, Generator.turnedOver,
      lineEnds_degreeIndices_reverse]
    exact ⟨turned_fusionGenerator_degreeIndices .., turned_fusionGenerator_degreeIndices ..⟩
  · simp [nestRightDiagram, nestRightSlices, Slice.turnedOver, Generator.turnedOver,
      lineEnds_degreeIndices_reverse]
    exact ⟨turned_fusionGenerator_degreeIndices .., turned_fusionGenerator_degreeIndices ..⟩

/-- **The picture of the pants with the unit turned over has the value of the vertical strands.** -/
theorem eval_turned_unitDiagram :
    (unitDiagram r l).turned.eval id (fun _ _ f => f) =
      (unitPlainDiagram r l).turned.eval id (fun _ _ f => f) := by
  refine eval_eq_of_turnedUnit (highestWeightModule r 0) (degreeIndices r [l]) _ _ ?_ rfl
  simp [unitDiagram, unitSlices, unitEnds, Slice.turnedOver, Generator.turnedOver, TangleEnd.flip,
    lineEnds_degreeIndices_reverse]
  exact turned_fusionGenerator_degreeIndices [l] [l] _

end Canon.UnrolledWeightModule

namespace Canon.PantsShell

open RoundPants (colour)
open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

/-- **The snake turned over is a non-zero multiple of the strands turned over.** -/
theorem exists_eval_turned_snake (hl : l ≠ 0)
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (snakeEnds l r) (snakeEnds l r))
    (hd : d.slices = snakeSlices l r) :
    ∃ a : ℂ, a ≠ 0 ∧ d.turned.eval id (fun _ _ f => f) =
      a • (SlicedTangle.id (snakeEnds l r) : SlicedTangle (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) _ _).turned.eval id (fun _ _ f => f) := by
  rw [SlicedTangle.turned_id, SlicedTangle.eval_id]
  obtain ⟨a, ha, e⟩ := exists_eval_turnedSnake (highestWeightModule r 0) hl
    (s := (snakeEnds l r).reverse) rfl rfl d.turned (by
      rw [SlicedTangle.slices_turned, hd]
      simp only [snakeSlices, SlicedTangle.Slice.turnedOver, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil]
      congr 2
      · exact turned_fusionGenerator_degreeIndices [-l, l] [l + -l] _
      · congr 2
        congr 2
        exact turned_fusionGenerator_degreeIndices [l + -l] [-l, l] _)
  exact ⟨a, ha, e.trans (by rw [eqToHom_refl])⟩

end Canon.PantsShell

end
