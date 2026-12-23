/-
Tests for the state graph of a state of a link diagram.
-/
import Canon.Diagram.StateGraph
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Diagram.SwitchCount
import Mathlib.Tactic

namespace Diagram

namespace PD

namespace StateGraphSanity

open Example

open scoped Graph

/-! ### The circles through the four darts of a crossing -/

/-- Of the four darts at a crossing, either the darts `0`, `1` lie on one circle of a state and
the darts `2`, `3` on one circle, or the darts `0`, `3` and the darts `1`, `2` do: these are the
two arcs of the smoothing. -/
theorem dartCircle_pairs (D : PD) (s : D.State) (c : D.Crossing) :
    (D.dartCircle s (c, 1) = D.dartCircle s (c, 0) ∧
        D.dartCircle s (c, 3) = D.dartCircle s (c, 2)) ∨
      (D.dartCircle s (c, 3) = D.dartCircle s (c, 0) ∧
        D.dartCircle s (c, 1) = D.dartCircle s (c, 2)) := by
  have h02 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h1 := D.isOver_rot c 0
    have h2 := D.isOver_rot c (0 + 1)
    have e : ((0 : ZMod 4) + 1 + 1) = 2 := by decide
    rw [e, h1, Bool.not_not] at h2
    exact h2
  have e1 : ((0 : ZMod 4) + 1) = 1 := by decide
  have e2 : ((2 : ZMod 4) + 1) = 3 := by decide
  have e3 : ((0 : ZMod 4) - 1) = 3 := by decide
  have e4 : ((2 : ZMod 4) - 1) = 1 := by decide
  by_cases h : D.isOver (c, 0) = s c
  · have s0 : D.smooth s (c, 0) = (c, 1) := (if_pos h).trans (by rw [e1])
    have s2 : D.smooth s (c, 2) = (c, 3) := (if_pos (h02.trans h)).trans (by rw [e2])
    exact Or.inl ⟨by rw [← s0, D.dartCircle_smooth], by rw [← s2, D.dartCircle_smooth]⟩
  · have s0 : D.smooth s (c, 0) = (c, 3) := (if_neg h).trans (by rw [e3])
    have s2 : D.smooth s (c, 2) = (c, 1) :=
      (if_neg fun h' => h (h02.symm.trans h')).trans (by rw [e4])
    exact Or.inr ⟨by rw [← s0, D.dartCircle_smooth], by rw [← s2, D.dartCircle_smooth]⟩

/-- The circles through a dart and through the opposite dart at the same crossing are the
circles through the darts `0` and `2` of that crossing. -/
theorem dartCircle_opp (D : PD) (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    s(D.dartCircle s (c, i), D.dartCircle s (c, i + 2)) =
      s(D.dartCircle s (c, 0), D.dartCircle s (c, 2)) := by
  have key : ∀ j : ZMod 4, (j = 0 ∧ j + 2 = 2) ∨ (j = 1 ∧ j + 2 = 3) ∨ (j = 2 ∧ j + 2 = 0) ∨
      (j = 3 ∧ j + 2 = 1) := by decide
  rcases key i with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> rw [h2]
  · rcases dartCircle_pairs D s c with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]
    · rw [h3, h4, Sym2.eq_swap]
  · exact Sym2.eq_swap
  · rcases dartCircle_pairs D s c with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4, Sym2.eq_swap]
    · rw [h3, h4]

/-! ### Vertices and edges -/

/-- Every circle of the state is a vertex of the state graph. -/
theorem vertexSet_stateGraph (D : PD) (s : D.State) : V(D.stateGraph s) = Set.univ :=
  rfl

/-- The state graph has as many vertices as the state has circles. -/
theorem ncard_vertexSet_stateGraph (D : PD) (s : D.State) :
    V(D.stateGraph s).ncard = D.numCircles s := by
  rw [vertexSet_stateGraph, Set.ncard_univ, Nat.card_eq_fintype_card, D.card_circle]

/-- Every crossing of the diagram is an edge of the state graph. -/
theorem edgeSet_stateGraph (D : PD) (s : D.State) : E(D.stateGraph s) = Set.univ :=
  rfl

/-- The state graph has as many edges as the diagram has crossings. -/
theorem ncard_edgeSet_stateGraph (D : PD) (s : D.State) :
    E(D.stateGraph s).ncard = D.numCrossings := by
  rw [edgeSet_stateGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The ends of an edge -/

/-- The edge of a crossing joins the circle through any dart of the crossing to the circle
through the opposite dart: the two arcs of the smoothing contain one end of each strand. -/
theorem isLink_stateGraph_opp (D : PD) (s : D.State) (d : D.Dart) :
    (D.stateGraph s).IsLink d.1 (D.dartCircle s d) (D.dartCircle s (D.opp d)) :=
  dartCircle_opp D s d.1 d.2

/-- The ends of the edge of a crossing can be read off the darts `1` and `3` as well as off the
darts `0` and `2`. -/
theorem isLink_stateGraph_one_three (D : PD) (s : D.State) (c : D.Crossing) :
    (D.stateGraph s).IsLink c (D.dartCircle s (c, 1)) (D.dartCircle s (c, 3)) :=
  isLink_stateGraph_opp D s (c, 1)

/-- A crossing is an edge at a circle exactly when the circle passes through one of the four
darts of the crossing. -/
theorem inc_stateGraph_iff (D : PD) (s : D.State) (c : D.Crossing) (x : D.Circle s) :
    (D.stateGraph s).Inc c x ↔ ∃ i : ZMod 4, x = D.dartCircle s (c, i) := by
  constructor
  · rintro ⟨y, h⟩
    have h' : s(x, y) = s(D.dartCircle s (c, 0), D.dartCircle s (c, 2)) := h
    rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨0, h1⟩
    · exact ⟨2, h1⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, isLink_stateGraph_opp D s (c, i)⟩

/-- The edge of a crossing is a loop at a circle exactly when all four darts of the crossing lie
on that circle. -/
theorem isLoopAt_stateGraph_iff (D : PD) (s : D.State) (c : D.Crossing) (x : D.Circle s) :
    (D.stateGraph s).IsLoopAt c x ↔ ∀ i : ZMod 4, D.dartCircle s (c, i) = x := by
  constructor
  · intro h i
    have h' : s(x, x) = s(D.dartCircle s (c, 0), D.dartCircle s (c, 2)) := h
    have h0 : D.dartCircle s (c, 0) = x := by
      rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨-, h1⟩ <;> exact h1.symm
    have h2 : D.dartCircle s (c, 2) = x := by
      rcases Sym2.eq_iff.1 h' with ⟨-, h1⟩ | ⟨h1, -⟩ <;> exact h1.symm
    have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases dartCircle_pairs D s c with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases key i with rfl | rfl | rfl | rfl <;> simp [h0, h2, h3, h4]
  · intro h
    show s(x, x) = s(D.dartCircle s (c, 0), D.dartCircle s (c, 2))
    rw [h 0, h 2]

/-- Two circles are adjacent in the state graph exactly when some crossing has a dart on the one
and the opposite dart on the other. -/
theorem adj_stateGraph_iff (D : PD) (s : D.State) (x y : D.Circle s) :
    (D.stateGraph s).Adj x y ↔
      ∃ d : D.Dart, x = D.dartCircle s d ∧ y = D.dartCircle s (D.opp d) := by
  constructor
  · rintro ⟨c, h⟩
    have h' : s(x, y) = s(D.dartCircle s (c, 0), D.dartCircle s (c, 2)) := h
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(c, 0), h1, h2.trans (by rw [opp, zero_add])⟩
    · refine ⟨(c, 2), h1, h2.trans ?_⟩
      have e : ((2 : ZMod 4) + 2) = 0 := by decide
      rw [opp, e]
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d.1, isLink_stateGraph_opp D s d⟩

/-! ### Loops and the number of circles -/

/-- The edge of a crossing is a loop exactly when the two arcs of the smoothing at the crossing
lie on one circle, that is, when changing the smoothing at this crossing does not merge two
circles into one. -/
theorem exists_isLoopAt_stateGraph_iff (D : PD) (s : D.State) (c : D.Crossing) :
    (∃ x, (D.stateGraph s).IsLoopAt c x) ↔
      D.numCircles s ≤ D.numCircles (Function.update s c (!s c)) := by
  rw [← D.dartCircle_eq_iff_numCircles_le s c]
  constructor
  · rintro ⟨x, h⟩
    rw [isLoopAt_stateGraph_iff] at h
    rw [h 0, h 2]
  · intro h
    refine ⟨D.dartCircle s (c, 0), ?_⟩
    show s(D.dartCircle s (c, 0), D.dartCircle s (c, 0)) =
      s(D.dartCircle s (c, 0), D.dartCircle s (c, 2))
    rw [← h]

/-- The state graph has no loop exactly when changing the smoothing at any single crossing
lowers the number of circles by one. -/
theorem loopless_stateGraph_iff (D : PD) (s : D.State) :
    (∀ c x, ¬ (D.stateGraph s).IsLoopAt c x) ↔
      ∀ c : D.Crossing, D.numCircles (Function.update s c (!s c)) + 1 = D.numCircles s := by
  refine forall_congr' fun c => ?_
  rw [← D.dartCircle_ne_iff_numCircles s c, ← not_exists, exists_isLoopAt_stateGraph_iff,
    ← D.dartCircle_eq_iff_numCircles_le s c]

/-! ### Alternating diagrams -/

/-- For a connected alternating diagram in the plane with `n` crossings, the state graphs of the
all-`A` state and of the all-`B` state have together `n + 2` vertices: they are the two
checkerboard graphs of the diagram, whose vertices are the `n + 2` faces. -/
theorem ncard_vertexSet_stateGraph_add (D : PD) (halt : D.IsAlternating) (hP : D.IsPlanar)
    (hC : D.IsConnected) :
    V(D.stateGraph fun _ => false).ncard + V(D.stateGraph fun _ => true).ncard =
      D.numCrossings + 2 := by
  rw [ncard_vertexSet_stateGraph, ncard_vertexSet_stateGraph, halt.numCircles_add_numCircles hP,
    D.isConnected_iff_numPieces_add_loops.1 hC]

/-- All reduced alternating diagrams are adequate: neither the state graph of the all-`A` state
nor that of the all-`B` state of an alternating diagram without nugatory crossings has a loop. -/
theorem not_isLoopAt_stateGraph_of_isAlternating {D : PD} (halt : D.IsAlternating)
    (hr : D.IsReduced) :
    (∀ c x, ¬ (D.stateGraph fun _ => false).IsLoopAt c x) ∧
      ∀ c x, ¬ (D.stateGraph fun _ => true).IsLoopAt c x := by
  constructor
  · rw [loopless_stateGraph_iff]
    intro c
    have h := halt.numCircles_singleton_lt (hr c)
    have e1 : LinkPoly.stateOf D {c} = Function.update (fun _ => false) c true := by
      funext x
      by_cases hx : x = c
      · subst hx; simp [LinkPoly.stateOf]
      · simp [LinkPoly.stateOf, hx]
    have e2 : LinkPoly.stateOf D ∅ = fun _ => false := by
      funext x; simp [LinkPoly.stateOf]
    rw [e1, e2] at h
    have t := D.numCircles_update_not (fun _ => false) c
    simp only [Bool.not_false] at t ⊢
    rcases t with ⟨-, h2⟩ | ⟨-, h2 | h2⟩
    · exact h2
    · omega
    · omega
  · rw [loopless_stateGraph_iff]
    intro c
    have h := halt.numCircles_erase_lt (hr c)
    have e1 : LinkPoly.stateOf D (Finset.univ.erase c) =
        Function.update (fun _ => true) c false := by
      funext x
      by_cases hx : x = c
      · subst hx; simp [LinkPoly.stateOf]
      · simp [LinkPoly.stateOf, hx]
    have e2 : LinkPoly.stateOf D Finset.univ = fun _ => true := by
      funext x; simp [LinkPoly.stateOf]
    rw [e1, e2] at h
    have t := D.numCircles_update_not (fun _ => true) c
    simp only [Bool.not_true] at t ⊢
    rcases t with ⟨-, h2⟩ | ⟨-, h2 | h2⟩
    · exact h2
    · omega
    · omega

/-! ### Mirror images -/

/-- The state graph of a state of the mirror image has a loop at a crossing exactly when the
state graph of the complementary state of the diagram has a loop at that crossing. -/
theorem exists_isLoopAt_stateGraph_mirror (D : PD) (s : D.State) (c : D.Crossing) :
    (∃ x, (D.mirror.stateGraph s).IsLoopAt c x) ↔
      ∃ x, (D.stateGraph fun c' => !s c').IsLoopAt c x := by
  have e : (fun c' => !Function.update s c (!s c) c') =
      Function.update (fun c' => !s c') c (!!s c) := by
    funext c'
    by_cases hc : c' = c
    · subst hc; simp
    · simp [Function.update_of_ne hc]
  have h1 : D.mirror.numCircles s = D.numCircles fun c' => !s c' := D.mirror_numCircles s
  have h2 : D.mirror.numCircles (Function.update s c (!s c)) =
      D.numCircles (Function.update (fun c' => !s c') c (!!s c)) :=
    (D.mirror_numCircles _).trans (congrArg D.numCircles e)
  refine (exists_isLoopAt_stateGraph_iff D.mirror s c).trans
    (Iff.trans ?_ (exists_isLoopAt_stateGraph_iff D (fun c' => !s c') c).symm)
  exact ⟨fun h => (h1.symm.trans_le h).trans_eq h2, fun h => (h1.trans_le h).trans_eq h2.symm⟩

/-- A diagram is `A`-adequate exactly when its mirror image is `B`-adequate: the state graph of
the all-`B` state of the mirror image has no loop exactly when the state graph of the all-`A`
state of the diagram has none. -/
theorem not_isLoopAt_stateGraph_mirror_iff (D : PD) :
    (∀ c x, ¬ (D.mirror.stateGraph fun _ => true).IsLoopAt c x) ↔
      ∀ c x, ¬ (D.stateGraph fun _ => false).IsLoopAt c x := by
  refine forall_congr' fun c => ?_
  rw [← not_exists, ← not_exists]
  exact not_congr (exists_isLoopAt_stateGraph_mirror D (fun _ => true) c)

/-! ### Diagrams without crossings -/

/-- The state graph of the crossingless diagram of an unlink has no edge. -/
theorem edgeSet_stateGraph_unlink (k : ℕ) (s : (unlink k).State) :
    E((unlink k).stateGraph s) = ∅ :=
  Set.eq_empty_of_forall_notMem fun c => c.elim0

/-- The state graph of the crossingless diagram of the unlink with three components has three
vertices, one for each circle, and every circle is a vertex. -/
theorem vertexSet_stateGraph_unlink :
    Fintype.card ((unlink 3).Circle fun c => c.elim0) = 3 ∧
      ∀ x, x ∈ V((unlink 3).stateGraph fun c => c.elim0) := by
  decide

/-- The state graph of the round circle is a single vertex. -/
theorem vertexSet_stateGraph_unknot :
    Fintype.card (unknot.Circle fun c => c.elim0) = 1 ∧
      ∀ x, x ∈ V(unknot.stateGraph fun c => c.elim0) := by
  decide

/-- The state graph of the empty diagram has no vertex. -/
theorem vertexSet_stateGraph_empty : V(empty.stateGraph fun c => c.elim0) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x => ?_
  have h : Fintype.card (empty.Circle fun c => c.elim0) = 0 := by decide
  exact (Fintype.card_eq_zero_iff.1 h).elim x

/-! ### The diagrams of the unknot with one crossing -/

/-- In the all-`A` state graph of the diagram of the unknot with one positive crossing, the
crossing joins the two circles of the state. -/
theorem stateGraph_kink_false :
    Fintype.card (kink.Circle fun _ => false) = 2 ∧
      ∀ c x y, x ≠ y → (kink.stateGraph fun _ => false).IsLink c x y := by
  decide

/-- In the all-`B` state graph of the diagram of the unknot with one positive crossing, the
crossing is a loop at the only circle of the state. -/
theorem stateGraph_kink_true :
    Fintype.card (kink.Circle fun _ => true) = 1 ∧
      ∀ c x, (kink.stateGraph fun _ => true).IsLink c x x := by
  decide

/-- For the diagram of the unknot with one negative crossing the two state graphs are exchanged:
a loop for the all-`A` state, an edge between two circles for the all-`B` state. -/
theorem stateGraph_kinkNeg :
    (∀ c x, (kinkNeg.stateGraph fun _ => false).IsLink c x x) ∧
      ∀ c x y, x ≠ y → (kinkNeg.stateGraph fun _ => true).IsLink c x y := by
  decide

/-! ### The Hopf link and the trefoils -/

/-- Both state graphs of the standard diagram of the Hopf link consist of two vertices joined
by two parallel edges. -/
theorem stateGraph_hopf :
    (Fintype.card (hopf.Circle fun _ => false) = 2 ∧
        ∀ c x y, x ≠ y → (hopf.stateGraph fun _ => false).IsLink c x y) ∧
      Fintype.card (hopf.Circle fun _ => true) = 2 ∧
        ∀ c x y, x ≠ y → (hopf.stateGraph fun _ => true).IsLink c x y := by
  decide

/-- The all-`A` state graph of the standard diagram of the left-handed trefoil is a triangle:
three vertices, and every pair of different vertices is joined by exactly one edge. -/
theorem stateGraph_trefoilLeft_false :
    Fintype.card (trefoilLeft.Circle fun _ => false) = 3 ∧
      ∀ x y, x ≠ y → (∃ c, (trefoilLeft.stateGraph fun _ => false).IsLink c x y) ∧
        ∀ c c', (trefoilLeft.stateGraph fun _ => false).IsLink c x y →
          (trefoilLeft.stateGraph fun _ => false).IsLink c' x y → c = c' := by
  decide

/-- The all-`B` state graph of the standard diagram of the left-handed trefoil has two vertices,
joined by three parallel edges. -/
theorem stateGraph_trefoilLeft_true :
    Fintype.card (trefoilLeft.Circle fun _ => true) = 2 ∧
      ∀ c x y, x ≠ y → (trefoilLeft.stateGraph fun _ => true).IsLink c x y := by
  decide

/-- For the right-handed trefoil, the mirror image, the two graphs are exchanged: the all-`A`
state graph has two vertices joined by three parallel edges. -/
theorem stateGraph_trefoilRight_false :
    Fintype.card (trefoilRight.Circle fun _ => false) = 2 ∧
      ∀ c x y, x ≠ y → (trefoilRight.stateGraph fun _ => false).IsLink c x y := by
  decide

/-- The all-`B` state graph of the standard diagram of the right-handed trefoil is a
triangle. -/
theorem stateGraph_trefoilRight_true :
    Fintype.card (trefoilRight.Circle fun _ => true) = 3 ∧
      ∀ x y, x ≠ y → (∃ c, (trefoilRight.stateGraph fun _ => true).IsLink c x y) ∧
        ∀ c c', (trefoilRight.stateGraph fun _ => true).IsLink c x y →
          (trefoilRight.stateGraph fun _ => true).IsLink c' x y → c = c' := by
  decide

/-- No state graph of the trefoil diagrams has a loop. -/
theorem not_isLoopAt_stateGraph_trefoil :
    (∀ c x, ¬ (trefoilLeft.stateGraph fun _ => false).IsLink c x x) ∧
      (∀ c x, ¬ (trefoilLeft.stateGraph fun _ => true).IsLink c x x) ∧
      (∀ c x, ¬ (trefoilRight.stateGraph fun _ => false).IsLink c x x) ∧
      ∀ c x, ¬ (trefoilRight.stateGraph fun _ => true).IsLink c x x := by
  decide

/-- In a state of the trefoil diagram that is neither the all-`A` nor the all-`B` state, the
state graph may have loops: with the `B`-smoothing at one crossing only, the state has two
circles, this crossing is a loop, and each of the other two crossings joins the two circles. -/
theorem stateGraph_trefoilLeft_mixed :
    Fintype.card (trefoilLeft.Circle fun c => decide (c.val = 0)) = 2 ∧
      ∀ c : trefoilLeft.Crossing,
        ((∃ x, (trefoilLeft.stateGraph fun c => decide (c.val = 0)).IsLink c x x) ↔ c.val = 0) ∧
          (c.val ≠ 0 → ∀ x y, x ≠ y →
            (trefoilLeft.stateGraph fun c => decide (c.val = 0)).IsLink c x y) := by
  decide

/-! ### The figure-eight knot -/

/-- Both state graphs of the standard diagram of the figure-eight knot have three vertices and
no loop, any two vertices are adjacent, and some pair of vertices is joined by two parallel
edges: a triangle with one edge doubled. -/
theorem stateGraph_figureEight :
    (Fintype.card (figureEight.Circle fun _ => false) = 3 ∧
        (∀ c x, ¬ (figureEight.stateGraph fun _ => false).IsLink c x x) ∧
        (∀ x y, x ≠ y → ∃ c, (figureEight.stateGraph fun _ => false).IsLink c x y) ∧
        ∃ c c' x y, c ≠ c' ∧ (figureEight.stateGraph fun _ => false).IsLink c x y ∧
          (figureEight.stateGraph fun _ => false).IsLink c' x y) ∧
      Fintype.card (figureEight.Circle fun _ => true) = 3 ∧
        (∀ c x, ¬ (figureEight.stateGraph fun _ => true).IsLink c x x) ∧
        (∀ x y, x ≠ y → ∃ c, (figureEight.stateGraph fun _ => true).IsLink c x y) ∧
        ∃ c c' x y, c ≠ c' ∧ (figureEight.stateGraph fun _ => true).IsLink c x y ∧
          (figureEight.stateGraph fun _ => true).IsLink c' x y := by
  decide

/-! ### Diagrams whose state graphs have loops -/

/-- Both state graphs of the diagram of the unknot with two crossings in which one strand lies
above the other have a loop. -/
theorem exists_isLoopAt_stateGraph_twoCrossingUnknot :
    (∃ c x, (twoCrossingUnknot.stateGraph fun _ => false).IsLink c x x) ∧
      ∃ c x, (twoCrossingUnknot.stateGraph fun _ => true).IsLink c x x := by
  decide

end StateGraphSanity

end PD

end Diagram
