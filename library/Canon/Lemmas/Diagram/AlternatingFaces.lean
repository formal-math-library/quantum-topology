/-
Alternating diagrams: faces are state circles, and crossings that are not nugatory are adequate.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.StateCount
import Canon.Lemmas.StateCircles.Faces

/-!
# State circles of an alternating diagram

In an alternating diagram every arc joins an end of an over strand to an end of an under strand.
Then the boundary of every face is a circle of the all-`A` state or of the all-`B` state, and
conversely.  Two consequences are proved here for the codes of link diagrams.

* `Diagram.PD.IsAlternating.numFaces_eq`: the number of faces is `s_A + s_B`; for a planar code
  this gives `s_A + s_B = n + 2 k` (`Diagram.PD.IsAlternating.numCircles_add_numCircles`).
* `Diagram.PD.IsAlternating.numCircles_singleton_lt`,
  `Diagram.PD.IsAlternating.numCircles_erase_lt`: at a crossing that is not nugatory, switching
  the smoothing of the all-`A` state, or of the all-`B` state, lowers the number of circles.
* `Diagram.PD.IsAlternating.numCircles_stateOf_add`: `s_A + s_B = n + 2` for a connected planar
  alternating diagram, in terms of the sets of `B`-smoothed crossings.
-/

namespace Diagram

namespace PD

open StateCircles LinkPoly

variable {D : PD}

/-- Every smoothing arc joins an end of the over strand to an end of the under strand. -/
private theorem isOver_smooth (D : PD) (s : D.State) (d : D.Dart) : D.isOver (D.smooth s d) = !D.isOver d := by
  have h : ∀ (b : Bool) (i : ZMod 4),
      ((decide (i + 1 = 1 ∨ i + 1 = 3)) == b) = !((decide (i = 1 ∨ i = 3)) == b) ∧
      ((decide (i - 1 = 1 ∨ i - 1 = 3)) == b) = !((decide (i = 1 ∨ i = 3)) == b) := by decide
  rw [D.isOver_eq d.1 d.2]
  unfold smooth
  split
  · rw [D.isOver_eq]
    exact (h (D.oddOver d.1) d.2).1
  · rw [D.isOver_eq]
    exact (h (D.oddOver d.1) d.2).2

/-- The two ends of a strand at a crossing are both over or both under. -/
private theorem isOver_opp (D : PD) (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  have h : ∀ (b : Bool) (i : ZMod 4),
      ((decide (i + 2 = 1 ∨ i + 2 = 3)) == b) = ((decide (i = 1 ∨ i = 3)) == b) := by decide
  rw [D.isOver_eq d.1 d.2]
  unfold opp
  rw [D.isOver_eq]
  exact h (D.oddOver d.1) d.2

/-- At every crossing there is an end of the over strand and an end of the under strand. -/
private theorem exists_isOver_eq (D : PD) (c : D.Crossing) (b : Bool) : ∃ i : ZMod 4, D.isOver (c, i) = b := by
  have h : ∀ b' b : Bool, ∃ i : ZMod 4, ((decide (i = 1 ∨ i = 3)) == b') = b := by decide
  obtain ⟨i, hi⟩ := h (D.oddOver c) b
  exact ⟨i, (D.isOver_eq c i).trans hi⟩

/-- The face permutation of an alternating diagram follows the `A`-smoothing after an arc at the
over darts and the `B`-smoothing at the under darts. -/
theorem IsAlternating.faces_apply (halt : D.IsAlternating) (d : D.Dart) :
    (D.rotPerm * D.edgePerm) d =
      if D.isOver d then D.smooth (fun _ => false) (D.edge d)
      else D.smooth (fun _ => true) (D.edge d) := by
  have h1 : (D.rotPerm * D.edgePerm) d = ((D.edge d).1, (D.edge d).2 + 1) := rfl
  have h2 : D.isOver (D.edge d) = !D.isOver d := halt d
  rw [h1]
  cases hd : D.isOver d <;> simp [smooth, h2, hd]

/-- **Faces of an alternating diagram.**  The faces of an alternating diagram are the circles of
its all-`A` state together with the circles of its all-`B` state. -/
theorem IsAlternating.numFaces_eq (halt : D.IsAlternating) :
    D.numFaces = StateCircles.numCircles D.edge (D.smooth fun _ => false) +
      StateCircles.numCircles D.edge (D.smooth fun _ => true) := by
  unfold numFaces
  rw [numCycles_eq_natCard]
  exact card_sameCycle_eq_numCircles_add D.edge_edge (D.smooth_involutive _)
    (D.smooth_involutive _) halt (D.isOver_smooth _) (D.isOver_smooth _)
    (halt.faces_apply)

/-- For an alternating planar diagram with `n` crossings the all-`A` state and the all-`B` state
have together exactly `n + 2 k` circles, where `k` is the number of connected pieces of the
diagram, the components without crossings included. -/
theorem IsAlternating.numCircles_add_numCircles (halt : D.IsAlternating) (hP : D.IsPlanar) :
    D.numCircles (fun _ => false) + D.numCircles (fun _ => true) =
      D.numCrossings + 2 * (D.numPieces + D.loops) := by
  have h := halt.numFaces_eq
  unfold IsPlanar at hP
  rw [D.numCircles_eq, D.numCircles_eq]
  omega

/-- In an alternating diagram, the two arcs of the `A`-smoothing at a crossing that is not
nugatory lie on different circles of the all-`A` state: giving that crossing the `B`-smoothing
lowers the number of circles. -/
theorem IsAlternating.numCircles_singleton_lt (halt : D.IsAlternating) {x : D.Crossing} (hx : ¬ D.IsNugatory x) :
    D.numCircles (stateOf D {x}) < D.numCircles (stateOf D ∅) := by
  obtain ⟨i, hi⟩ := D.exists_isOver_eq x true
  have hsw := (D.isSmoothingPair.symm.switch (T := ∅) (c := x) (Finset.notMem_empty x)
    (d := (x, i)) rfl).2.2
  rw [statePairing_empty] at hsw
  have hne : ¬ circleSetoid D.edge (D.smooth fun _ => false) (x, i)
      (D.smooth (fun _ => true) (x, i)) := by
    intro hc
    have hc' : circleSetoid D.edge (D.smooth fun _ => false) (x, i) (D.opp (x, i)) := by
      rw [← D.smooth_false_smooth_true]
      exact Setoid.trans' _ hc (Relation.EqvGen.rel _ _ (Or.inr rfl))
    have hs := sameCycle_kindEnd_of_circle (φ := D.rotPerm * D.edgePerm) (k := true)
      D.edge_edge (D.smooth_involutive _) halt (D.isOver_smooth _)
      (fun d hd => by rw [halt.faces_apply, if_pos hd]) hc'
    have ho : D.isOver (D.opp (x, i)) = true := by rw [D.isOver_opp, hi]
    simp only [kindEnd, hi, ho, if_true] at hs
    have hne2 : ∀ j : ZMod 4, j ≠ j + 2 := by decide
    exact hx ⟨i, i + 2, hne2 i, hs⟩
  have h := hsw hne
  rw [D.numCircles_stateOf, D.numCircles_stateOf, statePairing_empty]
  have : insert x (∅ : Finset D.Crossing) = {x} := rfl
  rw [this] at h
  omega

/-- In an alternating diagram, the two arcs of the `B`-smoothing at a crossing that is not
nugatory lie on different circles of the all-`B` state: giving that crossing the `A`-smoothing
lowers the number of circles. -/
theorem IsAlternating.numCircles_erase_lt (halt : D.IsAlternating) {x : D.Crossing} (hx : ¬ D.IsNugatory x) :
    D.numCircles (stateOf D (Finset.univ.erase x)) < D.numCircles (stateOf D Finset.univ) := by
  obtain ⟨i, hi⟩ := D.exists_isOver_eq x false
  have hsw := (D.isSmoothingPair.switch (T := ∅) (c := x) (Finset.notMem_empty x)
    (d := (x, i)) rfl).2.2
  rw [statePairing_empty] at hsw
  have hne : ¬ circleSetoid D.edge (D.smooth fun _ => true) (x, i)
      (D.smooth (fun _ => false) (x, i)) := by
    intro hc
    have hc' : circleSetoid D.edge (D.smooth fun _ => true) (x, i) (D.opp (x, i)) := by
      rw [← D.smooth_true_smooth_false]
      exact Setoid.trans' _ hc (Relation.EqvGen.rel _ _ (Or.inr rfl))
    have hs := sameCycle_kindEnd_of_circle (φ := D.rotPerm * D.edgePerm) (k := false)
      D.edge_edge (D.smooth_involutive _) halt (D.isOver_smooth _)
      (fun d hd => by rw [halt.faces_apply, if_neg (by simp [hd])]) hc'
    have ho : D.isOver (D.opp (x, i)) = false := by rw [D.isOver_opp, hi]
    simp only [kindEnd, hi, ho, if_true] at hs
    have hne2 : ∀ j : ZMod 4, j ≠ j + 2 := by decide
    exact hx ⟨i, i + 2, hne2 i, hs⟩
  have h := hsw hne
  have h1 : statePairing (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst
      (Finset.univ.erase x) =
      statePairing (D.smooth fun _ => false) (D.smooth fun _ => true) (Prod.fst : D.Dart → _)
        (insert x ∅) := by
    rw [← statePairing_compl]
    congr 1
    ext y
    simp
  rw [D.numCircles_stateOf, D.numCircles_stateOf, statePairing_univ, h1]
  omega

/-- For a connected planar alternating diagram with `n` crossings, the all-`A` state and the
all-`B` state have together exactly `n + 2` circles. -/
theorem IsAlternating.numCircles_stateOf_add (halt : D.IsAlternating) (hP : D.IsPlanar)
    (hC : D.IsConnected) :
    D.numCircles (stateOf D ∅) + D.numCircles (stateOf D Finset.univ) =
      Fintype.card D.Crossing + 2 := by
  rw [stateOf_empty, stateOf_univ, Fintype.card_fin, halt.numCircles_add_numCircles hP,
    D.isConnected_iff_numPieces_add_loops.1 hC]

end PD

end Diagram
