/-
Tests for codes of diagrams on the annulus.
-/
import Canon.Diagram.AnnularCode
import Canon.Diagram.Witnesses.Standard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Tests for diagrams on the annulus

The essential circles and their signs are computed for circles with and without the puncture
inside, for nested circles, for the two placings of the puncture in the kink diagram and for the
closed braid of the left-handed trefoil.  Lists that no path through the regions has are
rejected.  The codes of these standard diagrams are given first, for use in other tests.  In
general the number of essential circles has the parity of the number of meetings,
and the sign of the circle met first is `1`.
-/

namespace Diagram

namespace Example

/-- The empty diagram on the annulus. -/
def annularEmpty : AnnularPD := ⟨empty, [], by decide⟩

/-- A circle around the puncture; the path from the puncture reaches it from its side `b`. -/
def annularCore (b : Bool) : AnnularPD :=
  ⟨unlink 1, [Sum.inr ((0 : Fin 1), b)], by revert b; decide⟩

/-- A circle that does not go around the puncture, missed by the path. -/
def annularSmall : AnnularPD := ⟨unlink 1, [], by decide⟩

/-- A circle that does not go around the puncture, crossed twice by the path. -/
def annularSmallCrossed : AnnularPD :=
  ⟨unlink 1, [Sum.inr ((0 : Fin 1), true), Sum.inr ((0 : Fin 1), false)], by decide⟩

/-- Two concentric circles around the puncture, the loop `0` inside. -/
def annularTwoCores : AnnularPD :=
  ⟨unlink 2, [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true)], by decide⟩

/-- From the puncture outwards: the circle `0` around it, the small circle `1` crossed twice by
the path, and the circle `2` around both. -/
def annularThree : AnnularPD :=
  ⟨unlink 3, [Sum.inr ((0 : Fin 3), true), Sum.inr ((1 : Fin 3), true),
    Sum.inr ((1 : Fin 3), false), Sum.inr ((2 : Fin 3), true)], by decide⟩

/-- The closure of the braid with two strands and one positive crossing: the kink diagram with
the puncture in one of its lobes and infinity in the other. -/
def annularBraid : AnnularPD :=
  ⟨kink, [Sum.inl ((0 : Fin 1), (1 : ZMod 4)), Sum.inl ((0 : Fin 1), (2 : ZMod 4))], by decide⟩

/-- The closure of the braid with two strands and one negative crossing. -/
def annularBraidNeg : AnnularPD :=
  ⟨kinkNeg, [Sum.inl ((0 : Fin 1), (1 : ZMod 4)), Sum.inl ((0 : Fin 1), (2 : ZMod 4))], by decide⟩

/-- A circle around the puncture with a kink: the path leaves the lobe in which the puncture
lies and is in the outer face. -/
def annularKink : AnnularPD :=
  ⟨kink, [Sum.inl ((0 : Fin 1), (1 : ZMod 4))], by decide⟩

/-- The closure of the braid with two strands and three negative crossings: the left-handed
trefoil on the annulus, the path meeting the inner and then the outer strand. -/
def annularTrefoil : AnnularPD :=
  ⟨⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd (fun _ => true),
      PD.overOfOdd_rot _, 0⟩,
    [Sum.inl ((1 : Fin 3), (0 : ZMod 4)), Sum.inl ((1 : Fin 3), (1 : ZMod 4))], by decide⟩

end Example

namespace AnnularCodeSanity

open Example

/-! ### Essential circles -/

/-- A circle around the puncture is essential, a circle beside it is not, whether the path
misses it or crosses it twice. -/
theorem isEssential_circles :
    (∀ b (s : (annularCore b).toPD.State) C, (annularCore b).IsEssential s C) ∧
      (∀ (s : annularSmall.toPD.State) C, ¬ annularSmall.IsEssential s C) ∧
      ∀ (s : annularSmallCrossed.toPD.State) C, ¬ annularSmallCrossed.IsEssential s C := by
  decide

/-- Of the three circles in `annularThree` the outer two are essential and the middle one, which
the path crosses twice, is trivial. -/
theorem isEssential_three :
    ∀ s : annularThree.toPD.State,
      annularThree.IsEssential s (annularThree.toPD.loopCircle s (0 : Fin 3)) ∧
        ¬ annularThree.IsEssential s (annularThree.toPD.loopCircle s (1 : Fin 3)) ∧
          annularThree.IsEssential s (annularThree.toPD.loopCircle s (2 : Fin 3)) := by
  decide

/-- The closed braid with two strands and one positive crossing has two essential circles in its
`A`-smoothing, the braid-like one, and one trivial circle in its `B`-smoothing. -/
theorem isEssential_braid :
    (Finset.univ.filter fun C => annularBraid.IsEssential (fun _ => false) C).card = 2 ∧
      Fintype.card (annularBraid.toPD.Circle fun _ => false) = 2 ∧
      Fintype.card (annularBraid.toPD.Circle fun _ => true) = 1 ∧
      ∀ C, ¬ annularBraid.IsEssential (fun _ => true) C := by
  decide

/-- For the negative crossing the two smoothings exchange their roles. -/
theorem isEssential_braidNeg :
    (Finset.univ.filter fun C => annularBraidNeg.IsEssential (fun _ => true) C).card = 2 ∧
      ∀ C, ¬ annularBraidNeg.IsEssential (fun _ => false) C := by
  decide

/-- With the puncture in one lobe of the kink and infinity in the outer face there is one
essential circle in both smoothings. -/
theorem isEssential_kink :
    ∀ s : annularKink.toPD.State,
      (Finset.univ.filter fun C => annularKink.IsEssential s C).card = 1 := by
  decide

/-- The closed two-strand braid of the left-handed trefoil has two essential circles exactly in
the state with the braid-like smoothing at all three crossings. -/
theorem isEssential_trefoil :
    ∀ s : annularTrefoil.toPD.State,
      (Finset.univ.filter fun C => annularTrefoil.IsEssential s C).card =
        if s = (fun _ => true) then 2 else 0 := by
  decide

/-- Property. The number of essential circles has the parity of the number of meetings of the
path with the diagram. -/
theorem card_essential_mod_two (A : AnnularPD) (s : A.toPD.State) :
    (Finset.univ.filter fun C => A.IsEssential s C).card % 2 = A.gamma.length % 2 := by
  have h : A.gamma.length =
      ∑ C, (Finset.univ.filter fun i => A.meetingCircle s i = C).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  rw [h, Finset.sum_nat_mod, Finset.card_filter]
  congr 1
  refine Finset.sum_congr rfl fun C _ => ?_
  rcases Nat.mod_two_eq_zero_or_one
    (Finset.univ.filter fun i => A.meetingCircle s i = C).card with h' | h' <;>
    simp [AnnularPD.IsEssential, Nat.odd_iff, h']

/-- A diagram that the path misses has no essential circle. -/
theorem not_isEssential_of_gamma_nil (D : PD) (h : D.IsPuncturePath []) (s : D.State)
    (C : D.Circle s) : ¬ (AnnularPD.mk D [] h).IsEssential s C := by
  unfold AnnularPD.IsEssential
  simp only [List.length_nil, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  decide

/-- A loop that the path crosses twice in turn is trivial, written out. -/
theorem not_isEssential_twice :
    let A : AnnularPD :=
      ⟨unlink 1, [Sum.inr ((0 : Fin 1), true), Sum.inr ((0 : Fin 1), false)], by decide⟩
    ∀ (s : A.toPD.State) C, ¬ A.IsEssential s C := by
  decide

/-! ### Signs -/

/-- Of two concentric circles the inner one has sign `1` and the outer one sign `-1`. -/
theorem circleSign_twoCores :
    ∀ s : annularTwoCores.toPD.State,
      annularTwoCores.circleSign s (annularTwoCores.toPD.loopCircle s (0 : Fin 2)) = 1 ∧
        annularTwoCores.circleSign s (annularTwoCores.toPD.loopCircle s (1 : Fin 2)) = -1 := by
  decide

/-- A trivial circle between two essential ones does not count: the outer circle of
`annularThree` has sign `-1`, the inner one sign `1`. -/
theorem circleSign_three :
    ∀ s : annularThree.toPD.State,
      annularThree.circleSign s (annularThree.toPD.loopCircle s (0 : Fin 3)) = 1 ∧
        annularThree.circleSign s (annularThree.toPD.loopCircle s (2 : Fin 3)) = -1 := by
  decide

/-- The two essential circles of the braid-like smoothing of the closed braid have opposite
signs, the inner one, through the dart `1`, the sign `1`. -/
theorem circleSign_braid :
    annularBraid.circleSign (fun _ => false)
        (annularBraid.toPD.dartCircle (fun _ => false) ((0 : Fin 1), (1 : ZMod 4))) = 1 ∧
      annularBraid.circleSign (fun _ => false)
        (annularBraid.toPD.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))) = -1 := by
  decide

/-- The code of two concentric circles written out: the circle met first has sign `1`, the other
one sign `-1`, and both are essential. -/
theorem circleSign_two_loops :
    let A : AnnularPD :=
      ⟨unlink 2, [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true)], by decide⟩
    ∀ s : A.toPD.State,
      A.circleSign s (A.toPD.loopCircle s (0 : Fin 2)) = 1 ∧
        A.circleSign s (A.toPD.loopCircle s (1 : Fin 2)) = -1 ∧
        ∀ C, A.IsEssential s C := by
  decide

/-- A path that crosses the inner of two concentric circles, crosses the outer one and comes back
through both before it leaves: the inner circle keeps the sign `1`, though the outer one is met
before its last meeting, and each sign is the alternating sum of the meetings. -/
theorem circleSign_wandering :
    let A : AnnularPD :=
      ⟨unlink 2, [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true),
        Sum.inr ((1 : Fin 2), false), Sum.inr ((0 : Fin 2), false), Sum.inr ((0 : Fin 2), true),
        Sum.inr ((1 : Fin 2), true)], by decide⟩
    ∀ s : A.toPD.State,
      A.circleSign s (A.toPD.loopCircle s (0 : Fin 2)) = 1 ∧
        A.circleSign s (A.toPD.loopCircle s (1 : Fin 2)) = -1 ∧
        ∀ C, A.IsEssential s C ∧
          (∑ i : Fin A.gamma.length, if A.meetingCircle s i = C then (-1 : ℤ) ^ i.1 else 0) =
            A.circleSign s C := by
  decide +kernel

/-- Property. The sign is the alternating sum of the meetings with the circle, and that sum
vanishes on a trivial circle: this is the marked point formula, on the examples. -/
theorem circleSign_eq_alternatingSum :
    (∀ (s : annularThree.toPD.State) C,
      (∑ i : Fin annularThree.gamma.length,
        if annularThree.meetingCircle s i = C then (-1 : ℤ) ^ i.1 else 0) =
          if annularThree.IsEssential s C then annularThree.circleSign s C else 0) ∧
      ∀ (s : annularTrefoil.toPD.State) C,
        (∑ i : Fin annularTrefoil.gamma.length,
          if annularTrefoil.meetingCircle s i = C then (-1 : ℤ) ^ i.1 else 0) =
            if annularTrefoil.IsEssential s C then annularTrefoil.circleSign s C else 0 := by
  decide

/-- Property. A circle through the first meeting has sign `1`. -/
theorem circleSign_first (A : AnnularPD) (s : A.toPD.State) (C : A.toPD.Circle s)
    (i : Fin A.gamma.length) (hi : i.1 = 0) (hC : A.meetingCircle s i = C) :
    A.circleSign s C = 1 := by
  have h : A.innerEssentialCircles s C = ∅ := by
    ext C'
    simp only [AnnularPD.innerEssentialCircles, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨-, -, j, -, hj⟩
    have := Fin.lt_def.1 (hj i hC)
    omega
  simp [AnnularPD.circleSign, h]

/-! ### The condition on the path -/

/-- Having crossed a loop, a path comes back to it from the other side only. -/
theorem isPuncturePath_loop :
    (unlink 1).IsPuncturePath [Sum.inr ((0 : Fin 1), true), Sum.inr ((0 : Fin 1), false)] ∧
      ¬ (unlink 1).IsPuncturePath [Sum.inr ((0 : Fin 1), true), Sum.inr ((0 : Fin 1), true)] := by
  decide

/-- Between two crossings of a loop a path cannot cross another loop only once: the two loops
would intersect. -/
theorem not_isPuncturePath_interleaved :
    (unlink 2).IsPuncturePath [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true),
        Sum.inr ((1 : Fin 2), false), Sum.inr ((0 : Fin 2), false)] ∧
      ¬ (unlink 2).IsPuncturePath [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true),
          Sum.inr ((0 : Fin 2), false)] ∧
      ¬ (unlink 2).IsPuncturePath [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true),
          Sum.inr ((0 : Fin 2), false), Sum.inr ((1 : Fin 2), false)] := by
  decide

/-- A path may cross one loop three times in turn; but it cannot do so between two crossings of
another loop, which would have to meet the first. -/
theorem isPuncturePath_thrice :
    (unlink 2).IsPuncturePath [Sum.inr ((1 : Fin 2), true), Sum.inr ((1 : Fin 2), false),
        Sum.inr ((1 : Fin 2), true)] ∧
      ¬ (unlink 2).IsPuncturePath [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true),
          Sum.inr ((1 : Fin 2), false), Sum.inr ((1 : Fin 2), true),
          Sum.inr ((0 : Fin 2), false)] := by
  decide

/-- Property. Every code of an annular diagram records a path. -/
theorem isPuncturePath_gamma (A : AnnularPD) : A.toPD.IsPuncturePath A.gamma :=
  A.isPuncturePath

/-- In the kink diagram a path leaving a lobe is in the outer face, from which it reaches the
other lobe: it cannot go from the inside of one lobe directly to the inside of the other. -/
theorem isPuncturePath_kink :
    kink.IsPuncturePath [Sum.inl ((0 : Fin 1), (1 : ZMod 4)), Sum.inl ((0 : Fin 1), (2 : ZMod 4))] ∧
      ¬ kink.IsPuncturePath
          [Sum.inl ((0 : Fin 1), (1 : ZMod 4)), Sum.inl ((0 : Fin 1), (3 : ZMod 4))] := by
  decide

/-- Property. A single meeting with an arc is the record of a path. -/
theorem isPuncturePath_singleton (D : PD) (σ : D.Side) : D.IsPuncturePath [σ] := by
  intro i j hij
  have h1 : i.1 < 1 := i.2
  have h2 : j.1 < 1 := j.2
  have := Fin.lt_def.1 hij
  omega

/-- Property. The other side of the other side is the side itself, and it lies on the same
arc. -/
theorem otherSide_otherSide (D : PD) (σ : D.Side) :
    D.otherSide (D.otherSide σ) = σ ∧ D.sideEdge (D.otherSide σ) = D.sideEdge σ := by
  cases σ with
  | inl d =>
    refine ⟨congrArg Sum.inl (D.edge_edge d), congrArg Sum.inl (Quotient.sound ?_)⟩
    exact Or.inr (D.edge_edge d).symm
  | inr p =>
    exact ⟨congrArg Sum.inr (Prod.ext rfl (Bool.not_not p.2)), rfl⟩

/-- In the trefoil a path that has crossed an arc can reach only an arc of the face it is in. -/
theorem not_isPuncturePath_trefoil :
    ¬ annularTrefoil.toPD.IsPuncturePath
      [Sum.inl ((0 : Fin 3), (0 : ZMod 4)), Sum.inl ((1 : Fin 3), (0 : ZMod 4))] := by
  decide

/-- A loop lies in one face of the kink: between two meetings with the loop a path cannot
go from one lobe of the kink through the outer face into the other lobe. -/
theorem not_isPuncturePath_kink_loop :
    ¬ ({ kink with loops := 1 } : PD).IsPuncturePath
      [Sum.inr ((0 : Fin 1), true), Sum.inl ((0 : Fin 1), (1 : ZMod 4)),
        Sum.inl ((0 : Fin 1), (2 : ZMod 4)), Sum.inr ((0 : Fin 1), false)] := by
  decide

/-- Non-examples of annular diagrams, separating the notion from the plain pairs of a code and a
list.  None has the list of a circle crossed twice from the same side; none that of two circles
crossed in interleaved order, and none that of a kink beside a circle with one lobe reached from
the other while between two meetings with the circle: in the last two the pieces met in between
are not left into the face from which they were entered. -/
theorem not_exists_annularPD :
    (¬ ∃ A : AnnularPD, (⟨A.toPD, A.gamma⟩ : Σ D : PD, List D.Side) =
        ⟨unlink 1, [Sum.inr ((0 : Fin 1), true), Sum.inr ((0 : Fin 1), true)]⟩) ∧
      (¬ ∃ A : AnnularPD, (⟨A.toPD, A.gamma⟩ : Σ D : PD, List D.Side) =
        ⟨unlink 2, [Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true),
          Sum.inr ((0 : Fin 2), false)]⟩) ∧
      ¬ ∃ A : AnnularPD, (⟨A.toPD, A.gamma⟩ : Σ D : PD, List D.Side) =
        ⟨{ kink with loops := 1 }, [Sum.inr ((0 : Fin 1), true),
          Sum.inl ((0 : Fin 1), (1 : ZMod 4)), Sum.inl ((0 : Fin 1), (2 : ZMod 4)),
          Sum.inr ((0 : Fin 1), false)]⟩ := by
  have key : ∀ {q : Σ D : PD, List D.Side}, ¬ q.1.IsPuncturePath q.2 →
      ¬ ∃ A : AnnularPD, (⟨A.toPD, A.gamma⟩ : Σ D : PD, List D.Side) = q := by
    rintro q hq ⟨A, rfl⟩
    exact hq A.isPuncturePath
  exact ⟨key (q := ⟨unlink 1, _⟩) (by decide), key (q := ⟨unlink 2, _⟩) (by decide),
    key (q := ⟨{ kink with loops := 1 }, _⟩) (by decide)⟩

end AnnularCodeSanity

end Diagram
