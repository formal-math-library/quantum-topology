/-
Tests for alternating diagrams.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Montesinos
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.Orientable
import Mathlib.Tactic

namespace Diagram

namespace PD

namespace AlternatingSanity

open Example

/-- The standard diagram of the left-handed trefoil is alternating. -/
theorem isAlternating_trefoilLeft : trefoilLeft.IsAlternating := by decide

/-- The standard diagram of the right-handed trefoil is alternating. -/
theorem isAlternating_trefoilRight : trefoilRight.IsAlternating := by decide

/-- The standard diagram of the figure-eight knot is alternating. -/
theorem isAlternating_figureEight : figureEight.IsAlternating := by decide

/-- The standard diagram of the Hopf link is alternating. -/
theorem isAlternating_hopf : hopf.IsAlternating := by decide

/-- The standard diagram of the Whitehead link, with five crossings, is alternating. -/
theorem isAlternating_whitehead : whitehead.IsAlternating := by decide

/-- A diagram with one crossing is alternating, whichever strand is on top. -/
theorem isAlternating_kink : kink.IsAlternating ∧ kinkNeg.IsAlternating := by decide

/-- Diagrams without crossings are alternating. -/
theorem isAlternating_unlink (k : ℕ) : (unlink k).IsAlternating := fun d => d.1.elim0

/-- The diagram of the unknot with two crossings, in which one strand lies over the other at both
crossings, is not alternating. -/
theorem not_isAlternating_twoCrossingUnknot : ¬ twoCrossingUnknot.IsAlternating := by decide

/-- The standard diagram of the knot `8_19` is not alternating. -/
theorem not_isAlternating_knot819 : ¬ knot819.IsAlternating := by decide

set_option maxRecDepth 1000000 in
/-- The 2-bridge diagrams with the Conway notations `3`, `2 2`, `5`, `3 2`, `4 2`, `3 1 2`,
`2 1 1 2`, `7`, `5 2`, `4 3`, `3 1 3`, `3 2 2`, `2 2 1 2` and `2 1 1 1 2`, which are diagrams of the
fourteen knots with at most seven crossings, are alternating; the number of crossings of each is
the sum of its entries. -/
theorem isAlternating_twoBridge :
    ∀ a ∈ [[3], [2, 2], [5], [3, 2], [4, 2], [3, 1, 2], [2, 1, 1, 2], [7], [5, 2], [4, 3],
        [3, 1, 3], [3, 2, 2], [2, 2, 1, 2], [2, 1, 1, 1, 2]],
      (twoBridge a).IsAlternating ∧ ((twoBridge a).numCrossings : ℤ) = a.sum := by
  decide

set_option maxRecDepth 1000000 in
/-- A 2-bridge diagram with entries of both signs need not be alternating. -/
theorem not_isAlternating_twoBridge : ¬ (twoBridge [2, -2]).IsAlternating := by decide

set_option maxRecDepth 1000000 in
/-- The standard diagram of the pretzel knot `(-2, 3, 7)` is not alternating, while that of the
pretzel link `(2, 3, 7)` is. -/
theorem not_isAlternating_pretzel :
    ¬ (pretzel [-2, 3, 7]).IsAlternating ∧ (pretzel [2, 3, 7]).IsAlternating := by
  decide

/-- Changing any one crossing of the standard trefoil diagram destroys alternation. -/
theorem not_isAlternating_crossingChange_trefoilLeft (c : trefoilLeft.Crossing) :
    ¬ (trefoilLeft.crossingChange c).IsAlternating := by
  revert c; decide

/-- Changing all crossings of the figure-eight diagram but one destroys alternation. -/
theorem not_isAlternating_crossingChange_figureEight (c : figureEight.Crossing) :
    ¬ (figureEight.crossingChange c).IsAlternating := by
  revert c; decide

/-- Changing one crossing of the standard diagram of the Hopf link destroys alternation: one
circle then lies over the other at both crossings. -/
theorem not_isAlternating_crossingChange_hopf (c : hopf.Crossing) :
    ¬ (hopf.crossingChange c).IsAlternating := by
  revert c; decide

/-- The two darts of one strand at a crossing are both over or both under. -/
theorem isOver_opp (D : PD) (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  obtain ⟨c, i⟩ := d
  have h : ∀ (i : ZMod 4) (b : Bool),
      (decide (i + 2 = 1 ∨ i + 2 = 3) == b) = (decide (i = 1 ∨ i = 3) == b) := by decide
  change D.isOver (c, i + 2) = D.isOver (c, i)
  rw [isOver_eq, isOver_eq]
  exact h i (D.oddOver c)

/-- Neighbouring darts at a crossing lie on different strands. -/
theorem isOver_rot_apply (D : PD) (d : D.Dart) : D.isOver (D.rot d) = !D.isOver d :=
  D.isOver_rot d.1 d.2

/-- In the mirror image every dart changes level. -/
theorem isOver_mirror (D : PD) (d : D.Dart) :
    D.mirror.isOver (show D.mirror.Dart from d) = !D.isOver d := by
  rfl

/-- The mirror image of a diagram is alternating exactly when the diagram is. -/
theorem isAlternating_mirror (D : PD) : D.mirror.IsAlternating ↔ D.IsAlternating := by
  have key : ∀ d : D.Dart, (D.mirror.isOver (show D.mirror.Dart from D.edge d) =
      !D.mirror.isOver (show D.mirror.Dart from d)) ↔ (D.isOver (D.edge d) = !D.isOver d) := by
    intro d
    rw [isOver_mirror, isOver_mirror]
    cases D.isOver (D.edge d) <;> cases D.isOver d <;> simp
  exact ⟨fun h d => (key d).1 (h d), fun h d => (key d).2 (h d)⟩

/-- Travelling along a component of an alternating diagram: after an arc and the crossing at its
end, the strand is over if and only if it was under before.  This is the condition of the sources
in its literal form. -/
theorem isAlternating_iff_passage (D : PD) :
    D.IsAlternating ↔ ∀ d : D.Dart, D.isOver (D.opp (D.edge d)) = !D.isOver d := by
  simp only [IsAlternating, isOver_opp]

/-- Along a component of an alternating diagram the passages are alternately over and under:
after `k` arcs the strand is on the same level as at the start exactly when `k` is even. -/
theorem isOver_pow_of_isAlternating {D : PD} (h : D.IsAlternating) (d : D.Dart) (k : ℕ) :
    D.isOver (((D.oppPerm * D.edgePerm) ^ k) d) = (D.isOver d != decide (Odd k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have e : (D.oppPerm * D.edgePerm) (((D.oppPerm * D.edgePerm) ^ k) d) =
        D.opp (D.edge (((D.oppPerm * D.edgePerm) ^ k) d)) := rfl
    rw [e, isOver_opp, h, ih]
    by_cases hk : Odd k
    · have : ¬ Odd (k + 1) := by
        rw [Nat.not_odd_iff_even]; exact hk.add_one
      simp [hk, this]
    · have : Odd (k + 1) := (Nat.not_odd_iff_even.1 hk).add_one
      simp [hk, this]

/-- In an alternating diagram all corners of a face are of the same kind: walking around a face,
every arc is followed from its overcrossing end to its undercrossing end, or every arc the other
way. Conversely this property characterises alternating diagrams. -/
theorem isAlternating_iff_face (D : PD) :
    D.IsAlternating ↔ ∀ d : D.Dart, D.isOver (D.rot (D.edge d)) = D.isOver d := by
  simp only [IsAlternating, isOver_rot_apply]
  constructor
  · intro h d; rw [h d]; simp
  · intro h d
    have := h d
    cases h1 : D.isOver (D.edge d) <;> cases h2 : D.isOver d <;> simp_all

/-! ### Alternation in the direction of an orientation -/

/-- With an orientation of the diagram, alternation can be tested in the direction of the
orientation alone: every arc, followed from the end at which the strand leaves a crossing, ends
on the other level. -/
theorem isAlternating_iff_of_orientation (D : PD) (o : D.Orientation) :
    D.IsAlternating ↔ ∀ d : D.Dart, o.out d = true → D.isOver (D.edge d) = !D.isOver d := by
  constructor
  · intro h d _
    exact h d
  · intro h d
    by_cases hd : o.out d = true
    · exact h d hd
    · have he : o.out (D.edge d) = true := by
        rw [o.out_edge]
        simpa using hd
      have h' := h (D.edge d) he
      rw [D.edge_edge] at h'
      rw [h', Bool.not_not]

/-- A diagram is alternating exactly when it has an orientation such that, following every
component in the direction of the orientation, the crossings are passed alternately over and
under. -/
theorem isAlternating_iff_exists_orientation (D : PD) :
    D.IsAlternating ↔ ∃ o : D.Orientation, ∀ d : D.Dart, o.out d = true →
      D.isOver (D.edge d) = !D.isOver d := by
  constructor
  · intro h
    obtain ⟨o⟩ := D.nonempty_orientation
    exact ⟨o, (isAlternating_iff_of_orientation D o).1 h⟩
  · rintro ⟨o, ho⟩
    exact (isAlternating_iff_of_orientation D o).2 ho

/-! ### Relabelling -/

/-- Relabelling a diagram preserves alternation. -/
theorem isAlternating_of_iso {D D' : PD} (h : D.Iso D') (hD : D.IsAlternating) :
    D'.IsAlternating := by
  obtain ⟨-, e, r, hedge, hover⟩ := h
  rintro ⟨c', j⟩
  obtain ⟨c, rfl⟩ := e.surjective c'
  have hj : j = (j - r c) + r c := by ring
  rw [hj, hedge, hover, hover]
  exact hD (c, j - r c)

/-- Along the arcs of the virtual Hopf link, which are the arcs of no diagram, no choice of
overcrossings alternates. -/
theorem not_alternating_virtualHopfEdge (b : Fin 1 → Bool) :
    ¬ ∀ d, PD.overOfOdd b (virtualHopfEdge d) = !PD.overOfOdd b d := by
  revert b; decide

/-! ### Diagrams in the plane -/

/-- The arcs of every link diagram in the plane carry an alternating diagram: a planar code has a
choice of the overcrossing strands, on the same arcs, for which it is alternating.  The two
colours of a checkerboard colouring of the faces give the choice.  The arcs of the virtual Hopf
link, which are not planar, have no such choice (`not_alternating_virtualHopfEdge`). -/
theorem exists_isAlternating_of_isPlanar (D : PD) (hD : D.IsPlanar) :
    ∃ b : D.Crossing → Bool,
      (PD.mk D.numCrossings D.edge D.edge_edge D.edge_ne (PD.overOfOdd b) (PD.overOfOdd_rot b)
        D.loops).IsAlternating := by
  obtain ⟨χ, h1, h2⟩ := hD.exists_checkerboard
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
      ∀ j, (decide (j = 1 ∨ j = 3) == f 1) = f j := by decide
  have hχ : ∀ d : D.Dart, PD.overOfOdd (fun c => χ (c, 1)) d = χ d := fun d =>
    key (fun j => χ (d.1, j)) (fun j => D.checkerboard_rot h1 h2 (d.1, j)) d.2
  refine ⟨fun c => χ (c, 1), fun d => ?_⟩
  show PD.overOfOdd (fun c => χ (c, 1)) (D.edge d) = !PD.overOfOdd (fun c => χ (c, 1)) d
  rw [hχ, hχ, h2]

/-- Changing the crossing `c` exchanges the two strands at `c` in the choice of the overcrossing
strands. -/
theorem crossingChange_mk (n : ℕ) (e : Fin n × ZMod 4 → Fin n × ZMod 4)
    (he : ∀ d, e (e d) = d) (he' : ∀ d, e d ≠ d) [Fact (IsPlanarPairing e)]
    (l : ℕ) (b : Fin n → Bool) (c : Fin n) :
    (PD.mk n e he he' (PD.overOfOdd b) (PD.overOfOdd_rot b) l).crossingChange c =
      PD.mk n e he he' (PD.overOfOdd (Function.update b c (!b c))) (PD.overOfOdd_rot _) l := by
  unfold crossingChange
  congr 1
  funext d
  unfold PD.overOfOdd
  by_cases hd : d.1 = c
  · simp only [hd, Function.update_self, if_true]
    generalize decide (d.2 = 1 ∨ d.2 = 3) = x
    cases x <;> cases b c <;> rfl
  · simp [hd]

/-- Changing crossings one after the other leads from a code to the code with any other choice
of the overcrossing strands on the same arcs. -/
theorem reflTransGen_crossingChange (n : ℕ) (e : Fin n × ZMod 4 → Fin n × ZMod 4)
    (he : ∀ d, e (e d) = d) (he' : ∀ d, e d ≠ d) [Fact (IsPlanarPairing e)]
    (l : ℕ) (b b' : Fin n → Bool) :
    Relation.ReflTransGen (fun E E' : PD => ∃ c : E.Crossing, E' = E.crossingChange c)
      (PD.mk n e he he' (PD.overOfOdd b) (PD.overOfOdd_rot b) l)
      (PD.mk n e he he' (PD.overOfOdd b') (PD.overOfOdd_rot b') l) := by
  classical
  induction hk : (Finset.univ.filter fun c => b c ≠ b' c).card using Nat.strong_induction_on
    generalizing b with
  | _ k ih =>
    by_cases hS : (Finset.univ.filter fun c => b c ≠ b' c) = ∅
    · have hb : b = b' := by
        funext c
        by_contra hc
        have : c ∈ (Finset.univ.filter fun c => b c ≠ b' c) := by simp [hc]
        rw [hS] at this
        exact absurd this (Finset.notMem_empty c)
      subst hb
      exact Relation.ReflTransGen.refl
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hS
      have hcb : b c ≠ b' c := (Finset.mem_filter.1 hc).2
      have hbc : (!b c) = b' c := by
        cases h1 : b c <;> cases h2 : b' c <;> simp_all
      refine Relation.ReflTransGen.head ⟨c, (crossingChange_mk n e he he' l b c).symm⟩ ?_
      refine ih _ ?_ (Function.update b c (!b c)) rfl
      rw [← hk]
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
      · have hx' := (Finset.mem_filter.1 hx).2
        by_cases hxc : x = c
        · subst hxc
          rw [Function.update_self] at hx'
          exact absurd hbc hx'
        · rw [Function.update_of_ne hxc] at hx'
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'⟩
      · have := (Finset.mem_filter.1 (h hc)).2
        rw [Function.update_self] at this
        exact this hbc

/-- Every link diagram in the plane becomes alternating after changing some of its crossings. -/
theorem exists_crossingChange_isAlternating_of_isPlanar (D : PD) (hD : D.IsPlanar) :
    ∃ D' : PD, Relation.ReflTransGen (fun E E' : PD => ∃ c : E.Crossing, E' = E.crossingChange c)
      D D' ∧ D'.IsAlternating := by
  obtain ⟨b, hb⟩ := exists_isAlternating_of_isPlanar D hD
  refine ⟨_, ?_, hb⟩
  have hD' : D = PD.mk D.numCrossings D.edge D.edge_edge D.edge_ne (PD.overOfOdd D.oddOver)
      (PD.overOfOdd_rot _) D.loops := by
    cases D with
    | mk n e he he' f hf l =>
      congr 1
      funext d
      exact isOver_eq ⟨n, e, he, he', f, hf, l⟩ d.1 d.2
  have key := reflTransGen_crossingChange D.numCrossings D.edge D.edge_edge D.edge_ne D.loops
    D.oddOver b
  rwa [← hD'] at key

end AlternatingSanity

end PD

end Diagram
