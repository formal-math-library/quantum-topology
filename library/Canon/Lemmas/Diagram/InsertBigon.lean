/-
A strand pushed across another strand inside a face: the second Reidemeister move on codes.
-/
import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Diagram.MoveForms

/-!
# Pushing one strand across another inside a face

Let `x` and `y` be darts of a diagram `D` such that the arc leaving `x` and the arc arriving at
`y` run along one face.  Putting a crossing between the two arcs, and then a second one between
the two arcs that join `x` and `y` to the first, gives the diagram
`Diagram.PD.insertBigon D x y ov` in which the strand of `x` has been pushed across the strand
of `y`: the two new crossings are joined by two arcs that bound a face with two sides.

## Main results

* `Diagram.PD.insertBigon_edge_last_zero`, …, `Diagram.PD.insertBigon_edge_liftDart`: the arcs
  of the new diagram.
* `Diagram.PD.insertBigon_erasesVia`: erasing the two new crossings, in either order, gives
  back the diagram.
* `Diagram.PD.insertBigonOrientation`: an orientation of the diagram extends to the new diagram.
* `Diagram.PD.exists_addsOrientedBigon_insertBigon`: the new diagram, so oriented, is the
  diagram with a bigon added in the sense of the second Reidemeister move.
-/

namespace Diagram

namespace PD

variable (D : PD) (x y : D.Dart) (ov : Bool) (hxy : x ≠ y)
  (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y))

/-- In the diagram with a crossing put between the arcs at `x` and `y`, the arc leaving `x` and
the arc arriving at `y` end at the new crossing and run along one face. -/
theorem insertCrossing_face (g : (D.insertCrossing x y ov hxy hface).Dart → ℚ)
    (hg : ∀ d, g ((D.insertCrossing x y ov hxy hface).rot
      ((D.insertCrossing x y ov hxy hface).edge d)) = g d) :
    g (liftDart x) = g ((D.insertCrossing x y ov hxy hface).edge (liftDart y)) := by
  have h := hg (liftDart x)
  rw [insertCrossing_edge_left] at h
  rw [insertCrossing_edge_right, ← h]
  exact congrArg g (Prod.ext rfl (show (1 : ZMod 4) = 0 + 1 by decide))

/-- The diagram `D` with the strand of the dart `x` pushed across the strand of the dart `y`
inside a face along which the arc leaving `x` and the arc arriving at `y` run.  There are two new
crossings: the last but one lies on the arc of `y` next to `y`'s partner and the last one next to
`x` and `y`; the strand of `x` passes under at the last crossing and over at the other one
exactly if `ov` is true. -/
abbrev insertBigon : PD :=
  (D.insertCrossing x y ov hxy hface).insertCrossing (liftDart x) (liftDart y) (!ov)
    (fun h => hxy (liftDart_injective h)) (D.insertCrossing_face x y ov hxy hface)

/-! ### The arcs -/

/-- The dart `0` of the last crossing is joined to `x`. -/
theorem insertBigon_edge_last_zero :
    (D.insertBigon x y ov hxy hface).edge (Fin.last (D.numCrossings + 1), 0) =
      liftDart (liftDart x) :=
  insertCrossing_edge_last_zero _ _ _ _ _ _

/-- The dart `1` of the last crossing is joined to `y`. -/
theorem insertBigon_edge_last_one :
    (D.insertBigon x y ov hxy hface).edge (Fin.last (D.numCrossings + 1), 1) =
      liftDart (liftDart y) :=
  insertCrossing_edge_last_one _ _ _ _ _ _

/-- The dart `x` is joined to the dart `0` of the last crossing. -/
theorem insertBigon_edge_left :
    (D.insertBigon x y ov hxy hface).edge (liftDart (liftDart x)) =
      (Fin.last (D.numCrossings + 1), 0) :=
  insertCrossing_edge_left _ _ _ _ _ _

/-- The dart `y` is joined to the dart `1` of the last crossing. -/
theorem insertBigon_edge_right :
    (D.insertBigon x y ov hxy hface).edge (liftDart (liftDart y)) =
      (Fin.last (D.numCrossings + 1), 1) :=
  insertCrossing_edge_right _ _ _ _ _ _

/-- The dart `3` of the last crossing is joined to the dart `0` of the other new crossing: one
side of the face with two sides. -/
theorem insertBigon_edge_last_three :
    (D.insertBigon x y ov hxy hface).edge (Fin.last (D.numCrossings + 1), 3) =
      liftDart (Fin.last D.numCrossings, 0) := by
  refine (insertCrossing_edge_last_three _ _ _ _ _ _).trans ?_
  rw [insertCrossing_edge_left, if_neg (last_ne_liftDart y 0)]

/-- The dart `2` of the last crossing is joined to the dart `1` of the other new crossing: the
other side of the face with two sides. -/
theorem insertBigon_edge_last_two :
    (D.insertBigon x y ov hxy hface).edge (Fin.last (D.numCrossings + 1), 2) =
      liftDart (Fin.last D.numCrossings, 1) := by
  refine (insertCrossing_edge_last_two _ _ _ _ _ _).trans ?_
  rw [insertCrossing_edge_right, if_neg (last_ne_liftDart x 1)]

/-- The dart `0` of the last crossing but one is joined to the dart `3` of the last crossing. -/
theorem insertBigon_edge_inner_zero :
    (D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 0)) =
      (Fin.last (D.numCrossings + 1), 3) := by
  refine (insertCrossing_edge_liftDart _ _ _ _ _ _ (last_ne_liftDart x 0)
    (last_ne_liftDart y 0)).trans ?_
  rw [insertCrossing_edge_last_zero, if_pos rfl]

/-- The dart `1` of the last crossing but one is joined to the dart `2` of the last crossing. -/
theorem insertBigon_edge_inner_one :
    (D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 1)) =
      (Fin.last (D.numCrossings + 1), 2) := by
  refine (insertCrossing_edge_liftDart _ _ _ _ _ _ (last_ne_liftDart x 1)
    (last_ne_liftDart y 1)).trans ?_
  rw [insertCrossing_edge_last_one, if_neg fun h => hxy (liftDart_injective h).symm, if_pos rfl]

/-- The dart `3` of the last crossing but one is joined to the former partner of `x`, or to the
dart `2` of the same crossing if `x` and `y` were partners. -/
theorem insertBigon_edge_inner_three :
    (D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 3)) =
      if D.edge x = y then liftDart (Fin.last D.numCrossings, 2)
        else liftDart (liftDart (D.edge x)) := by
  refine (insertCrossing_edge_liftDart _ _ _ _ _ _ (last_ne_liftDart x 3)
    (last_ne_liftDart y 3)).trans ?_
  rw [insertCrossing_edge_last_three]
  by_cases h : D.edge x = y
  · rw [if_pos h, if_pos h, if_neg (last_ne_liftDart x 2), if_neg (last_ne_liftDart y 2)]
  · rw [if_neg h, if_neg h, if_neg fun h' => D.edge_ne x (liftDart_injective h'),
      if_neg fun h' => h (liftDart_injective h')]

/-- The dart `2` of the last crossing but one is joined to the former partner of `y`, or to the
dart `3` of the same crossing if `x` and `y` were partners. -/
theorem insertBigon_edge_inner_two :
    (D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 2)) =
      if D.edge y = x then liftDart (Fin.last D.numCrossings, 3)
        else liftDart (liftDart (D.edge y)) := by
  refine (insertCrossing_edge_liftDart _ _ _ _ _ _ (last_ne_liftDart x 2)
    (last_ne_liftDart y 2)).trans ?_
  rw [insertCrossing_edge_last_two]
  by_cases h : D.edge y = x
  · rw [if_pos h, if_pos h, if_neg (last_ne_liftDart x 3), if_neg (last_ne_liftDart y 3)]
  · rw [if_neg h, if_neg h, if_neg fun h' => h (liftDart_injective h'),
      if_neg fun h' => D.edge_ne y (liftDart_injective h')]

/-- The arc of the new diagram at a dart of `D` other than `x` and `y`: it ends where it ended in
`D`, or at the first new crossing if it ended at `x` or at `y`. -/
theorem insertBigon_edge_liftDart {d : D.Dart} (hdx : d ≠ x) (hdy : d ≠ y) :
    (D.insertBigon x y ov hxy hface).edge (liftDart (liftDart d)) =
      if D.edge d = x then liftDart (Fin.last D.numCrossings, 3)
        else if D.edge d = y then liftDart (Fin.last D.numCrossings, 2)
        else liftDart (liftDart (D.edge d)) := by
  refine (insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => hdx (liftDart_injective h))
    (fun h => hdy (liftDart_injective h))).trans ?_
  rw [insertCrossing_edge_liftDart D x y ov hxy hface hdx hdy]
  by_cases h1 : D.edge d = x
  · rw [if_pos h1, if_pos h1, if_neg (last_ne_liftDart x 3), if_neg (last_ne_liftDart y 3)]
  · by_cases h2 : D.edge d = y
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg (last_ne_liftDart x 2),
        if_neg (last_ne_liftDart y 2)]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg fun h' => h1 (liftDart_injective h'),
        if_neg fun h' => h2 (liftDart_injective h')]

/-- The arc of the new diagram at a dart of `D` whose arc in `D` has neither end at `x` or
`y`. -/
theorem insertBigon_edge_liftDart_of_ne {d : D.Dart} (hdx : d ≠ x) (hdy : d ≠ y)
    (hex : D.edge d ≠ x) (hey : D.edge d ≠ y) :
    (D.insertBigon x y ov hxy hface).edge (liftDart (liftDart d)) =
      liftDart (liftDart (D.edge d)) := by
  rw [insertBigon_edge_liftDart D x y ov hxy hface hdx hdy, if_neg hex, if_neg hey]

/-- The darts of `D` keep their labels. -/
theorem insertBigon_isOver_liftDart (d : D.Dart) :
    (D.insertBigon x y ov hxy hface).isOver (liftDart (liftDart d)) = D.isOver d :=
  (insertCrossing_isOver_liftDart _ _ _ _ _ _ _).trans
    (insertCrossing_isOver_liftDart D x y ov hxy hface d)

/-- At the last crossing the strand through the darts `1` and `3`, which is the strand of `y`,
passes over exactly if `ov` is false. -/
theorem insertBigon_isOver_last (i : ZMod 4) :
    (D.insertBigon x y ov hxy hface).isOver (Fin.last (D.numCrossings + 1), i) =
      (decide (i = 1 ∨ i = 3) == !ov) :=
  insertCrossing_isOver_last _ _ _ _ _ _ _

/-- At the last crossing but one the strand through the darts `1` and `3`, which is the strand
of `x`, passes over exactly if `ov` is true. -/
theorem insertBigon_isOver_inner (i : ZMod 4) :
    (D.insertBigon x y ov hxy hface).isOver (liftDart (Fin.last D.numCrossings, i)) =
      (decide (i = 1 ∨ i = 3) == ov) :=
  (insertCrossing_isOver_liftDart _ _ _ _ _ _ _).trans
    (insertCrossing_isOver_last D x y ov hxy hface i)

/-! ### Erasing the two new crossings -/

variable {D x y ov hxy hface}

/-- **Passing straight through the two new crossings.**  Let `cs` be a list of crossings of the
new diagram that contains the two new crossings and no crossing of `D`.  From the other end of
the arc of the new diagram at a dart of `D`, passing straight through the crossings of `cs` leads
to the dart of `D` at which the arc of `D` ended. -/
theorem insertBigon_exits (cs : List (D.insertBigon x y ov hxy hface).Crossing)
    (hq : Fin.last (D.numCrossings + 1) ∈ cs) (hq' : (Fin.last D.numCrossings).castSucc ∈ cs)
    (hcs : ∀ c : D.Crossing, c.castSucc.castSucc ∉ cs) (d : D.Dart) :
    (D.insertBigon x y ov hxy hface).Exits cs
      ((D.insertBigon x y ov hxy hface).edge (liftDart (liftDart d)))
      (liftDart (liftDart (D.edge d))) := by
  have done : ∀ z : D.Dart, (D.insertBigon x y ov hxy hface).Exits cs (liftDart (liftDart z))
      (liftDart (liftDart z)) := fun z => Exits.done (hcs z.1)
  have stepq : ∀ (i j : ZMod 4) (w t : (D.insertBigon x y ov hxy hface).Dart), i + 2 = j →
      (D.insertBigon x y ov hxy hface).edge (Fin.last (D.numCrossings + 1), j) = w →
      (D.insertBigon x y ov hxy hface).Exits cs w t →
      (D.insertBigon x y ov hxy hface).Exits cs (Fin.last (D.numCrossings + 1), i) t := by
    intro i j w t hij hw h
    subst hij
    subst hw
    exact Exits.step hq h
  have stepp : ∀ (i j : ZMod 4) (w t : (D.insertBigon x y ov hxy hface).Dart), i + 2 = j →
      (D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, j)) = w →
      (D.insertBigon x y ov hxy hface).Exits cs w t →
      (D.insertBigon x y ov hxy hface).Exits cs (liftDart (Fin.last D.numCrossings, i)) t := by
    intro i j w t hij hw h
    subst hij
    subst hw
    exact Exits.step hq' h
  -- from the dart `3` or `2` of the first new crossing back to `x` or `y`
  have back3 : (D.insertBigon x y ov hxy hface).Exits cs (liftDart (Fin.last D.numCrossings, 3))
      (liftDart (liftDart x)) :=
    stepp 3 1 _ _ (by decide) (insertBigon_edge_inner_one D x y ov hxy hface)
      (stepq 2 0 _ _ (by decide) (insertBigon_edge_last_zero D x y ov hxy hface) (done x))
  have back2 : (D.insertBigon x y ov hxy hface).Exits cs (liftDart (Fin.last D.numCrossings, 2))
      (liftDart (liftDart y)) :=
    stepp 2 0 _ _ (by decide) (insertBigon_edge_inner_zero D x y ov hxy hface)
      (stepq 3 1 _ _ (by decide) (insertBigon_edge_last_one D x y ov hxy hface) (done y))
  by_cases hdx : d = x
  · subst hdx
    rw [insertBigon_edge_left]
    refine stepq 0 2 _ _ (by decide) (insertBigon_edge_last_two D d y ov hxy hface)
      (stepp 1 3 _ _ (by decide) (insertBigon_edge_inner_three D d y ov hxy hface) ?_)
    by_cases h : D.edge d = y
    · rw [if_pos h, h]
      exact back2
    · rw [if_neg h]
      exact done _
  by_cases hdy : d = y
  · subst hdy
    rw [insertBigon_edge_right]
    refine stepq 1 3 _ _ (by decide) (insertBigon_edge_last_three D x d ov hxy hface)
      (stepp 0 2 _ _ (by decide) (insertBigon_edge_inner_two D x d ov hxy hface) ?_)
    by_cases h : D.edge d = x
    · rw [if_pos h, h]
      exact back3
    · rw [if_neg h]
      exact done _
  rw [insertBigon_edge_liftDart D x y ov hxy hface hdx hdy]
  by_cases h1 : D.edge d = x
  · rw [if_pos h1, h1]
    exact back3
  by_cases h2 : D.edge d = y
  · rw [if_neg h1, if_pos h2, h2]
    exact back2
  · rw [if_neg h1, if_neg h2]
    exact done _

/-- After the strands are pulled straight through the two new crossings, the darts of `D` are
joined as in `D`. -/
theorem insertBigon_straightened {cs : List (D.insertBigon x y ov hxy hface).Crossing}
    (hnd : cs.Nodup) (hq : Fin.last (D.numCrossings + 1) ∈ cs)
    (hq' : (Fin.last D.numCrossings).castSucc ∈ cs)
    (hcs : ∀ c : D.Crossing, c.castSucc.castSucc ∉ cs) (d : D.Dart) :
    (D.insertBigon x y ov hxy hface).straightened cs (liftDart (liftDart d)) =
      liftDart (liftDart (D.edge d)) :=
  straightened_eq_of_exits hnd (hcs d.1) (insertBigon_exits cs hq hq' hcs d)

/-- No strand closes up when the two new crossings are erased, the last one first. -/
theorem insertBigon_closedStrands_inner_last :
    (D.insertBigon x y ov hxy hface).closedStrands
      [(Fin.last D.numCrossings).castSucc, Fin.last (D.numCrossings + 1)] = 0 := by
  have hne : (Fin.last D.numCrossings).castSucc ≠ Fin.last (D.numCrossings + 1) :=
    Fin.castSucc_ne_last _
  have h0 : (D.insertBigon x y ov hxy hface).closedStrands [Fin.last (D.numCrossings + 1)] = 0 := by
    refine closedStrands_singleton_eq_zero _ _ ?_ ?_
    · rw [insertBigon_edge_last_zero]
      exact liftDart_ne_last _ 2
    · rw [detach_closes_iff (D.insertBigon x y ov hxy hface).edge_edge
        (D.insertBigon x y ov hxy hface).edge_ne, insertBigon_edge_last_one]
      rintro (h | ⟨h, -⟩ | ⟨h, -⟩) <;> exact liftDart_ne_last _ _ h
  have hnd : [Fin.last (D.numCrossings + 1)].Nodup := List.nodup_singleton _
  have hmem : (Fin.last D.numCrossings).castSucc ∉ [Fin.last (D.numCrossings + 1)] := fun h =>
    hne (List.mem_singleton.1 h)
  have hq : Fin.last (D.numCrossings + 1) ∈ [Fin.last (D.numCrossings + 1)] :=
    List.mem_singleton_self _
  have hout : ∀ z : D.Dart, (liftDart (liftDart z)).1 ∉ [Fin.last (D.numCrossings + 1)] :=
    fun z h => Fin.castSucc_ne_last _ (List.mem_singleton.1 h)
  -- the straightened arcs at the darts `0` and `1` of the inner crossing
  have g0 : (D.insertBigon x y ov hxy hface).straightened [Fin.last (D.numCrossings + 1)]
      (liftDart (Fin.last D.numCrossings, 0)) = liftDart (liftDart y) := by
    refine straightened_eq_of_exits hnd hmem ?_
    rw [insertBigon_edge_inner_zero]
    refine Exits.step hq ?_
    show (D.insertBigon x y ov hxy hface).Exits _
      ((D.insertBigon x y ov hxy hface).edge (Fin.last (D.numCrossings + 1), 1)) _
    rw [insertBigon_edge_last_one]
    exact Exits.done (hout y)
  have g1 : (D.insertBigon x y ov hxy hface).straightened [Fin.last (D.numCrossings + 1)]
      (liftDart (Fin.last D.numCrossings, 1)) = liftDart (liftDart x) := by
    refine straightened_eq_of_exits hnd hmem ?_
    rw [insertBigon_edge_inner_one]
    refine Exits.step hq ?_
    show (D.insertBigon x y ov hxy hface).Exits _
      ((D.insertBigon x y ov hxy hface).edge (Fin.last (D.numCrossings + 1), 0)) _
    rw [insertBigon_edge_last_zero]
    exact Exits.done (hout x)
  have hLL : ∀ (z : D.Dart) (i : ZMod 4),
      liftDart (liftDart z) ≠ liftDart (Fin.last D.numCrossings, i) := fun z i h =>
    liftDart_ne_last z i (liftDart_injective h)
  have key := closedStrands_pair (D.insertBigon x y ov hxy hface)
    (Fin.last D.numCrossings).castSucc (Fin.last (D.numCrossings + 1)) (P := False) (Q := False)
    h0 ?_ ?_
  · simpa using key
  · refine iff_false_intro fun h => ?_
    exact hLL y 2 (g0.symm.trans h)
  · refine iff_false_intro fun h => ?_
    rw [detach_closes_iff ((D.insertBigon x y ov hxy hface).straightened_straightened _)
      ((D.insertBigon x y ov hxy hface).straightened_ne _)] at h
    rcases h with h | ⟨h, -⟩ | ⟨h, -⟩ <;> exact hLL x _ (g1.symm.trans h)

/-- No strand closes up when the two new crossings are erased, the last but one first. -/
theorem insertBigon_closedStrands_last_inner :
    (D.insertBigon x y ov hxy hface).closedStrands
      [Fin.last (D.numCrossings + 1), (Fin.last D.numCrossings).castSucc] = 0 := by
  have hne : Fin.last (D.numCrossings + 1) ≠ (Fin.last D.numCrossings).castSucc :=
    (Fin.castSucc_ne_last _).symm
  have h0 : (D.insertBigon x y ov hxy hface).closedStrands
      [(Fin.last D.numCrossings).castSucc] = 0 := by
    refine closedStrands_singleton_eq_zero _ _ ?_ ?_
    · show (D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 0)) ≠
        liftDart (Fin.last D.numCrossings, 2)
      rw [insertBigon_edge_inner_zero]
      exact last_ne_liftDart _ 3
    · rw [detach_closes_iff (D.insertBigon x y ov hxy hface).edge_edge
        (D.insertBigon x y ov hxy hface).edge_ne]
      show ¬ ((D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 1)) =
          liftDart (Fin.last D.numCrossings, 3) ∨
        ((D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 1)) =
          liftDart (Fin.last D.numCrossings, 0) ∧ _) ∨
        ((D.insertBigon x y ov hxy hface).edge (liftDart (Fin.last D.numCrossings, 1)) =
          liftDart (Fin.last D.numCrossings, 2) ∧ _))
      rw [insertBigon_edge_inner_one]
      rintro (h | ⟨h, -⟩ | ⟨h, -⟩) <;> exact last_ne_liftDart _ _ h
  have hnd : [(Fin.last D.numCrossings).castSucc].Nodup := List.nodup_singleton _
  have hmem : Fin.last (D.numCrossings + 1) ∉ [(Fin.last D.numCrossings).castSucc] := fun h =>
    hne (List.mem_singleton.1 h)
  have hout : ∀ z : D.Dart, (liftDart (liftDart z)).1 ∉ [(Fin.last D.numCrossings).castSucc] :=
    fun z h => Fin.castSucc_ne_last z.1 (Fin.castSucc_injective _ (List.mem_singleton.1 h))
  have g0 : (D.insertBigon x y ov hxy hface).straightened [(Fin.last D.numCrossings).castSucc]
      (Fin.last (D.numCrossings + 1), 0) = liftDart (liftDart x) := by
    refine straightened_eq_of_exits hnd hmem ?_
    rw [insertBigon_edge_last_zero]
    exact Exits.done (hout x)
  have g1 : (D.insertBigon x y ov hxy hface).straightened [(Fin.last D.numCrossings).castSucc]
      (Fin.last (D.numCrossings + 1), 1) = liftDart (liftDart y) := by
    refine straightened_eq_of_exits hnd hmem ?_
    rw [insertBigon_edge_last_one]
    exact Exits.done (hout y)
  have key := closedStrands_pair (D.insertBigon x y ov hxy hface)
    (Fin.last (D.numCrossings + 1)) (Fin.last D.numCrossings).castSucc (P := False) (Q := False)
    h0 ?_ ?_
  · simpa using key
  · refine iff_false_intro fun h => ?_
    exact liftDart_ne_last _ 2 (g0.symm.trans h)
  · refine iff_false_intro fun h => ?_
    rw [detach_closes_iff ((D.insertBigon x y ov hxy hface).straightened_straightened _)
      ((D.insertBigon x y ov hxy hface).straightened_ne _)] at h
    rcases h with h | ⟨h, -⟩ | ⟨h, -⟩ <;> exact liftDart_ne_last _ _ (g1.symm.trans h)

/-- **Erasing the two new crossings.**  The diagram `D` is the new diagram with its two new
crossings erased, in either order, every strand being pulled straight through them. -/
theorem insertBigon_erasesVia {cs : List (D.insertBigon x y ov hxy hface).Crossing}
    (hcs : cs = [(Fin.last D.numCrossings).castSucc, Fin.last (D.numCrossings + 1)] ∨
      cs = [Fin.last (D.numCrossings + 1), (Fin.last D.numCrossings).castSucc]) :
    (D.insertBigon x y ov hxy hface).ErasesVia cs D (fun c => c.castSucc.castSucc)
      fun _ => 0 := by
  have hne : (Fin.last D.numCrossings).castSucc ≠ Fin.last (D.numCrossings + 1) :=
    Fin.castSucc_ne_last _
  have hmem : ∀ b : Fin (D.numCrossings + 1 + 1), b ∈ cs ↔
      b = (Fin.last D.numCrossings).castSucc ∨ b = Fin.last (D.numCrossings + 1) := by
    intro b
    rcases hcs with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact or_comm
  have hnd : cs.Nodup := by
    rcases hcs with rfl | rfl
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hne
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hne.symm
  have hold : ∀ c : D.Crossing, c.castSucc.castSucc ∉ cs := by
    intro c hc
    rcases (hmem _).1 hc with h | h
    · exact Fin.castSucc_ne_last c (Fin.castSucc_injective _ h)
    · exact Fin.castSucc_ne_last _ h
  refine ⟨?_, fun c c' h => Fin.castSucc_injective _ (Fin.castSucc_injective _ h), fun b => ?_,
    fun c i => ?_, fun c i => ?_⟩
  · show D.loops = D.loops + _
    rcases hcs with rfl | rfl
    · rw [insertBigon_closedStrands_inner_last, Nat.add_zero]
    · rw [insertBigon_closedStrands_last_inner, Nat.add_zero]
  · rw [hmem]
    induction b using Fin.lastCases with
    | last =>
      exact ⟨fun _ c => Fin.castSucc_ne_last _, fun _ => Or.inr rfl⟩
    | cast b =>
      induction b using Fin.lastCases with
      | last =>
        exact ⟨fun _ c h => Fin.castSucc_ne_last c (Fin.castSucc_injective _ h),
          fun _ => Or.inl rfl⟩
      | cast b =>
        refine ⟨fun h => ?_, fun h => absurd rfl (h b)⟩
        rcases h with h | h
        · exact absurd (Fin.castSucc_injective _ h) (Fin.castSucc_ne_last b)
        · exact absurd h (Fin.castSucc_ne_last _)
  · rw [add_zero, add_zero]
    exact insertBigon_straightened hnd ((hmem _).2 (Or.inr rfl)) ((hmem _).2 (Or.inl rfl)) hold
      (c, i)
  · rw [add_zero]
    exact insertBigon_isOver_liftDart D x y ov hxy hface (c, i)

/-! ### Orientations -/

/-- The directions at the four darts of a crossing through which a strand that arrives at the
dart `0` from a dart with direction `s` and a strand that arrives at the dart `1` from a dart
with direction `t` pass: the strands leave their crossings at the darts labelled `true`. -/
def bigonOut (s t : Bool) (i : ZMod 4) : Bool :=
  if i = 0 then !s else if i = 1 then !t else if i = 2 then s else t

/-- A strand leaves a new crossing opposite to where it arrives. -/
theorem bigonOut_add_two : ∀ (s t : Bool) (i : ZMod 4), bigonOut s t (i + 2) = !bigonOut s t i := by
  decide

/-- The directions `out` on the darts of `D`, extended to the darts of the diagram with the
strand of `x` pushed across the strand of `y`. -/
def insertBigonOut (D : PD) (x y : D.Dart) (out : D.Dart → Bool)
    (d : Fin (D.numCrossings + 1 + 1) × ZMod 4) : Bool :=
  Fin.lastCases (motive := fun _ => Bool) (bigonOut (out x) (out y) d.2)
    (fun c => Fin.lastCases (motive := fun _ => Bool) (bigonOut (out y) (out x) d.2)
      (fun c' => out (c', d.2)) c) d.1

/-- The extended directions at the last crossing. -/
theorem insertBigonOut_last (D : PD) (x y : D.Dart) (out : D.Dart → Bool) (i : ZMod 4) :
    insertBigonOut D x y out (Fin.last (D.numCrossings + 1), i) = bigonOut (out x) (out y) i := by
  unfold insertBigonOut
  rw [Fin.lastCases_last]

/-- The extended directions at the last crossing but one. -/
theorem insertBigonOut_inner (D : PD) (x y : D.Dart) (out : D.Dart → Bool) (i : ZMod 4) :
    insertBigonOut D x y out (liftDart (Fin.last D.numCrossings, i)) =
      bigonOut (out y) (out x) i := by
  unfold insertBigonOut liftDart
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]

/-- The extended directions at the darts of `D` are the given ones. -/
theorem insertBigonOut_liftDart (D : PD) (x y : D.Dart) (out : D.Dart → Bool) (d : D.Dart) :
    insertBigonOut D x y out (liftDart (liftDart d)) = out d := by
  unfold insertBigonOut liftDart
  rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]

variable (D x y ov hxy hface) in
/-- An orientation of `D`, as an orientation of the diagram with the strand of `x` pushed across
the strand of `y`: the darts of `D` keep their directions. -/
def insertBigonOrientation (o : D.Orientation) : (D.insertBigon x y ov hxy hface).Orientation where
  out := insertBigonOut D x y o.out
  out_edge d := by
    have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hb : ∀ s : Bool, s = !(!s) := by decide
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · rw [insertBigonOut_liftDart]
        by_cases hdx : d = x
        · subst hdx
          rw [insertBigon_edge_left, insertBigonOut_last]
          rfl
        by_cases hdy : d = y
        · subst hdy
          rw [insertBigon_edge_right, insertBigonOut_last]
          rfl
        rw [insertBigon_edge_liftDart D x y ov hxy hface hdx hdy]
        by_cases h1 : D.edge d = x
        · rw [if_pos h1, insertBigonOut_inner, ← h1, ← o.out_edge d]
          rfl
        by_cases h2 : D.edge d = y
        · rw [if_neg h1, if_pos h2, insertBigonOut_inner, ← h2, ← o.out_edge d]
          rfl
        · rw [if_neg h1, if_neg h2, insertBigonOut_liftDart, o.out_edge]
      · rw [insertBigonOut_inner]
        rcases h4 i with rfl | rfl | rfl | rfl
        · rw [insertBigon_edge_inner_zero, insertBigonOut_last]
          exact hb _
        · rw [insertBigon_edge_inner_one, insertBigonOut_last]
          exact hb _
        · rw [insertBigon_edge_inner_two]
          by_cases h : D.edge y = x
          · rw [if_pos h, insertBigonOut_inner]
            show o.out x = !o.out y
            rw [← h, o.out_edge]
          · rw [if_neg h, insertBigonOut_liftDart, o.out_edge]
            rfl
        · rw [insertBigon_edge_inner_three]
          by_cases h : D.edge x = y
          · rw [if_pos h, insertBigonOut_inner]
            show o.out y = !o.out x
            rw [← h, o.out_edge]
          · rw [if_neg h, insertBigonOut_liftDart, o.out_edge]
            rfl
    · rw [insertBigonOut_last]
      rcases h4 i with rfl | rfl | rfl | rfl
      · rw [insertBigon_edge_last_zero, insertBigonOut_liftDart]
        exact hb _
      · rw [insertBigon_edge_last_one, insertBigonOut_liftDart]
        exact hb _
      · rw [insertBigon_edge_last_two, insertBigonOut_inner]
        rfl
      · rw [insertBigon_edge_last_three, insertBigonOut_inner]
        rfl
  out_opp d := by
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · show insertBigonOut D x y o.out (liftDart (liftDart (D.opp d))) = _
        rw [insertBigonOut_liftDart, insertBigonOut_liftDart, o.out_opp]
      · show insertBigonOut D x y o.out (liftDart (Fin.last D.numCrossings, i + 2)) = _
        rw [insertBigonOut_inner, insertBigonOut_inner, bigonOut_add_two]
    · show insertBigonOut D x y o.out (Fin.last (D.numCrossings + 1), i + 2) = _
      rw [insertBigonOut_last, insertBigonOut_last, bigonOut_add_two]
  loopDir := o.loopDir

/-- The extended orientation keeps the directions at the darts of `D`. -/
theorem insertBigonOrientation_out (o : D.Orientation) (d : D.Dart) :
    (D.insertBigonOrientation x y ov hxy hface o).out (liftDart (liftDart d)) = o.out d :=
  insertBigonOut_liftDart D x y o.out d

/-- **Pushing a strand across another is a second Reidemeister move.**  For an orientation `o`
of `D`, the diagram with the strand of `x` pushed across the strand of `y`, with the
orientation that extends `o`, is the oriented diagram `D` with a bigon added, in one of the
oriented forms of the second move. -/
theorem exists_addsOrientedBigon_insertBigon (o : D.Orientation) :
    ∃ parallel firstPositive : Bool, AddsOrientedBigon parallel firstPositive ⟨D, o⟩
      ⟨D.insertBigon x y ov hxy hface, D.insertBigonOrientation x y ov hxy hface o⟩ := by
  have hne : (Fin.last D.numCrossings).castSucc ≠ Fin.last (D.numCrossings + 1) :=
    Fin.castSucc_ne_last _
  have e1 : (D.insertBigon x y ov hxy hface).edge ((D.insertBigon x y ov hxy hface).rot
      (Fin.last (D.numCrossings + 1), 2)) = liftDart (Fin.last D.numCrossings, 0) :=
    insertBigon_edge_last_three D x y ov hxy hface
  have e2 : (D.insertBigon x y ov hxy hface).edge ((D.insertBigon x y ov hxy hface).rot
      (liftDart (Fin.last D.numCrossings, 0))) = (Fin.last (D.numCrossings + 1), 2) :=
    insertBigon_edge_inner_one D x y ov hxy hface
  have o1 : (D.insertBigon x y ov hxy hface).isOver (Fin.last (D.numCrossings + 1), 2) = ov := by
    rw [insertBigon_isOver_last]
    cases ov <;> decide
  have o2 : (D.insertBigon x y ov hxy hface).isOver (liftDart (Fin.last D.numCrossings, 0)) =
      !ov := by
    rw [insertBigon_isOver_inner]
    cases ov <;> decide
  have hc : ∀ cs : List (D.insertBigon x y ov hxy hface).Crossing,
      cs = [(Fin.last D.numCrossings).castSucc, Fin.last (D.numCrossings + 1)] ∨
        cs = [Fin.last (D.numCrossings + 1), (Fin.last D.numCrossings).castSucc] →
      (D.insertBigon x y ov hxy hface).ErasesCarrying cs D
        (D.insertBigonOrientation x y ov hxy hface o).out o.out := fun cs hcs =>
    ⟨_, _, insertBigon_erasesVia hcs, fun c i => by
      rw [add_zero]
      exact insertBigonOrientation_out o (c, i)⟩
  cases hov : ov
  · -- the strand of `y` passes over at the last crossing
    subst hov
    exact ⟨_, _, liftDart (Fin.last D.numCrossings, 0), (Fin.last (D.numCrossings + 1), 2), hne,
      e2, e1, o2, o1, decide_eq_true_iff, decide_eq_true_iff, hc _ (Or.inl rfl)⟩
  · subst hov
    exact ⟨_, _, (Fin.last (D.numCrossings + 1), 2), liftDart (Fin.last D.numCrossings, 0),
      hne.symm, e1, e2, o1, o2, decide_eq_true_iff, decide_eq_true_iff, hc _ (Or.inr rfl)⟩

end PD

end Diagram
