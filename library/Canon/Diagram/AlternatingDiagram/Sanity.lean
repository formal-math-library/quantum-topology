/-
Tests for alternating link diagrams.
-/
import Canon.Diagram.Alternating.Sanity
import Canon.Diagram.AlternatingDiagram

/-!
# Tests for alternating link diagrams

* `Diagram.PD.IsAlternatingDiagram` is the alternation `Diagram.PD.IsAlternating` along the
  strands;
* examples: the standard diagrams of the two trefoils, of the figure-eight knot, of the Hopf link
  and of the Whitehead link, the diagrams with one crossing, the diagrams without crossings, the
  2-bridge diagrams of the knots with at most seven crossings, the 2-bridge diagrams without
  crossings, a pretzel diagram;
* diagrams that are not alternating: the unknot with two crossings one strand of which lies over
  the other, the knot `8_19`, a 2-bridge diagram and a pretzel diagram with entries of both
  signs, the trefoil, the figure-eight knot and the Hopf link with one crossing changed;
* the signed graph: for a checkerboard shading of a diagram, the sign of a crossing can be read
  at each of its four corners and changes with the shading; a diagram is alternating exactly when
  any two crossings of a connected piece have the same sign; the levels of the strands of the
  trefoil form a shading for which all crossings have the same sign, and for a shading of the
  unknot with two crossings the two crossings, which are joined by an arc, have different signs;
* the mirror image and a relabelling of an alternating diagram are alternating; along a component
  of an alternating diagram the strand is alternately over and under.
-/

namespace Diagram.PD.AlternatingDiagramSanity

open Example

/-! ### The notion unfolded -/

/-- A link diagram is alternating exactly when it alternates along its strands. -/
theorem isAlternatingDiagram_iff (D : PD) : D.IsAlternatingDiagram ↔ D.IsAlternating :=
  Iff.rfl

/-! ### Examples -/

/-- The standard diagram of the left-handed trefoil is alternating. -/
theorem isAlternatingDiagram_trefoilLeft : trefoilLeft.IsAlternatingDiagram := by decide

/-- The standard diagram of the right-handed trefoil is alternating. -/
theorem isAlternatingDiagram_trefoilRight : trefoilRight.IsAlternatingDiagram := by decide

/-- The standard diagram of the figure-eight knot is alternating. -/
theorem isAlternatingDiagram_figureEight : figureEight.IsAlternatingDiagram := by decide

/-- The standard diagram of the Hopf link is alternating. -/
theorem isAlternatingDiagram_hopf : hopf.IsAlternatingDiagram := by decide

/-- The standard diagram of the Whitehead link, with five crossings, is alternating. -/
theorem isAlternatingDiagram_whitehead : whitehead.IsAlternatingDiagram := by decide

/-- A diagram with one crossing is alternating, whichever strand is on top. -/
theorem isAlternatingDiagram_kink : kink.IsAlternatingDiagram ∧ kinkNeg.IsAlternatingDiagram := by
  decide

/-- The diagrams without crossings are alternating. -/
theorem isAlternatingDiagram_unlink (k : ℕ) : (unlink k).IsAlternatingDiagram :=
  AlternatingSanity.isAlternating_unlink k

/-- The 2-bridge diagrams of the fourteen knots with at most seven crossings are alternating. -/
theorem isAlternatingDiagram_twoBridge :
    ∀ a ∈ [[3], [2, 2], [5], [3, 2], [4, 2], [3, 1, 2], [2, 1, 1, 2], [7], [5, 2], [4, 3],
        [3, 1, 3], [3, 2, 2], [2, 2, 1, 2], [2, 1, 1, 1, 2]],
      (twoBridge a).IsAlternatingDiagram :=
  fun a ha => (AlternatingSanity.isAlternating_twoBridge a ha).1

/-- The 2-bridge diagram with the Conway notation `3`, a diagram of the trefoil, is
alternating. -/
theorem isAlternatingDiagram_twoBridge_three : (twoBridge [3]).IsAlternatingDiagram := by decide

/-- The 2-bridge diagrams with the empty Conway notation and with the Conway notation `0`, one
circle and two circles without crossings, are alternating. -/
theorem isAlternatingDiagram_twoBridge_zero :
    (twoBridge []).IsAlternatingDiagram ∧ (twoBridge [0]).IsAlternatingDiagram := by
  decide

/-- The standard diagram of the pretzel link `(2, 3, 7)` is alternating. -/
theorem isAlternatingDiagram_pretzel : (pretzel [2, 3, 7]).IsAlternatingDiagram :=
  AlternatingSanity.not_isAlternating_pretzel.2

/-! ### Diagrams that are not alternating -/

/-- The diagram of the unknot with two crossings, in which one strand lies over the other at both
crossings, is not alternating. -/
theorem not_isAlternatingDiagram_twoCrossingUnknot : ¬ twoCrossingUnknot.IsAlternatingDiagram := by
  decide

/-- The standard diagram of the knot `8_19` is not alternating. -/
theorem not_isAlternatingDiagram_knot819 : ¬ knot819.IsAlternatingDiagram := by decide

/-- A 2-bridge diagram with entries of both signs need not be alternating. -/
theorem not_isAlternatingDiagram_twoBridge : ¬ (twoBridge [2, -2]).IsAlternatingDiagram :=
  AlternatingSanity.not_isAlternating_twoBridge

/-- The standard diagram of the pretzel knot `(-2, 3, 7)` is not alternating. -/
theorem not_isAlternatingDiagram_pretzel : ¬ (pretzel [-2, 3, 7]).IsAlternatingDiagram :=
  AlternatingSanity.not_isAlternating_pretzel.1

/-- Changing any one crossing of the standard diagram of the trefoil, of the figure-eight knot or
of the Hopf link destroys alternation. -/
theorem not_isAlternatingDiagram_crossingChange :
    (∀ c, ¬ (trefoilLeft.crossingChange c).IsAlternatingDiagram) ∧
      (∀ c, ¬ (figureEight.crossingChange c).IsAlternatingDiagram) ∧
      ∀ c, ¬ (hopf.crossingChange c).IsAlternatingDiagram :=
  ⟨AlternatingSanity.not_isAlternating_crossingChange_trefoilLeft,
    AlternatingSanity.not_isAlternating_crossingChange_figureEight,
    AlternatingSanity.not_isAlternating_crossingChange_hopf⟩

/-! ### The signed graph of a shaded diagram

A checkerboard shading of a diagram is given here by the colours `χ d` of the corners of its
regions, the corner that begins at the dart `d` being named by `d`: the colour is the same at all
corners of a region, `χ (D.rot (D.edge d)) = χ d`, and it changes across every arc,
`χ (D.edge d) = !χ d`.  The crossings are the edges of the signed graph of the shaded diagram. -/

/-- The sign of the crossing `c` in the signed graph of the diagram `D` shaded by `χ`: whether
the corner at the dart `0` of `c` is shaded exactly when that dart lies on the overcrossing
strand. -/
def taitSign (D : PD) (χ : D.Dart → Bool) (c : D.Crossing) : Bool :=
  χ (c, 0) == D.isOver (c, 0)

/-- The sign of a crossing can be read at each of its four corners. -/
theorem taitSign_eq (D : PD) {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (d : D.Dart) : taitSign D χ d.1 = (χ d == D.isOver d) := by
  have hχ : ∀ d, χ (D.rot d) = !χ d := fun d => by
    have h := h1 (D.edge d)
    rw [D.edge_edge] at h
    rw [h, h2]
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
      ∀ j, (f 0 == g 0) = (f j == g j) := by decide
  exact key (fun j => χ (d.1, j)) (fun j => D.isOver (d.1, j)) (fun j => hχ (d.1, j))
    (fun j => D.isOver_rot d.1 j) d.2

/-- Exchanging the shaded and the unshaded regions changes the sign of every crossing: only the
equality of the signs of two crossings has a meaning. -/
theorem taitSign_not (D : PD) (χ : D.Dart → Bool) (c : D.Crossing) :
    taitSign D (fun d => !χ d) c = !taitSign D χ c := by
  unfold taitSign
  dsimp only
  cases χ (c, 0) <;> cases D.isOver (c, 0) <;> rfl

/-- **The form of the source.**  For a checkerboard shading of a diagram, the diagram is
alternating exactly when any two crossings that are joined by a chain of arcs, the crossings of a
connected piece of the diagram, have the same sign in the signed graph.  Nothing is asked of
crossings of different pieces. -/
theorem isAlternatingDiagram_iff_taitSign (D : PD) {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) :
    D.IsAlternatingDiagram ↔ ∀ c c' : D.Crossing,
      Relation.ReflTransGen (fun a b : D.Crossing => ∃ i, (D.edge (a, i)).1 = b) c c' →
        taitSign D χ c = taitSign D χ c' := by
  constructor
  · intro h c c' hcc'
    induction hcc' with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨i, rfl⟩ := hstep
      rw [ih, taitSign_eq D h1 h2 (_, i), taitSign_eq D h1 h2 (D.edge (_, i)), h2, h (_, i)]
      cases χ (_, i) <;> cases D.isOver (_, i) <;> rfl
  · intro h d
    have h' := h d.1 (D.edge d).1 (Relation.ReflTransGen.single ⟨d.2, rfl⟩)
    rw [taitSign_eq D h1 h2 d, taitSign_eq D h1 h2 (D.edge d), h2] at h'
    revert h'
    cases χ d <;> cases D.isOver d <;> cases D.isOver (D.edge d) <;> decide

/-- The levels of the strands of an alternating diagram form a checkerboard shading, and for this
shading every crossing has the same sign. -/
theorem taitSign_isOver {D : PD} (h : D.IsAlternatingDiagram) :
    (∀ d, D.isOver (D.rot (D.edge d)) = D.isOver d) ∧ (∀ d, D.isOver (D.edge d) = !D.isOver d) ∧
      ∀ c, taitSign D D.isOver c = true :=
  ⟨(AlternatingSanity.isAlternating_iff_face D).1 h, h, fun c => by simp [taitSign]⟩

/-- The trefoil: the levels of the strands form a checkerboard shading, and all three crossings
have the same sign. -/
theorem taitSign_trefoilLeft :
    (∀ d, trefoilLeft.isOver (trefoilLeft.rot (trefoilLeft.edge d)) = trefoilLeft.isOver d) ∧
      (∀ d, trefoilLeft.isOver (trefoilLeft.edge d) = !trefoilLeft.isOver d) ∧
      ∀ c c',
        taitSign trefoilLeft trefoilLeft.isOver c = taitSign trefoilLeft trefoilLeft.isOver c' := by
  decide

/-- A checkerboard shading of the diagram of the unknot with two crossings, one strand of which
lies over the other: the region between the two strands and the two regions inside the curls are
shaded. -/
def twoCrossingUnknotShading : twoCrossingUnknot.Dart → Bool :=
  PD.overOfOdd fun c : Fin 2 => decide (c = 0)

/-- For this shading of the unknot with two crossings, there are two crossings joined by an arc
that have different signs. -/
theorem taitSign_twoCrossingUnknot :
    (∀ d, twoCrossingUnknotShading (twoCrossingUnknot.rot (twoCrossingUnknot.edge d)) =
        twoCrossingUnknotShading d) ∧
      (∀ d, twoCrossingUnknotShading (twoCrossingUnknot.edge d) = !twoCrossingUnknotShading d) ∧
      ∃ c c' : twoCrossingUnknot.Crossing, (∃ i, (twoCrossingUnknot.edge (c, i)).1 = c') ∧
        taitSign twoCrossingUnknot twoCrossingUnknotShading c ≠
          taitSign twoCrossingUnknot twoCrossingUnknotShading c' := by
  decide

/-! ### Properties -/

/-- The mirror image of a diagram is alternating exactly when the diagram is. -/
theorem isAlternatingDiagram_mirror (D : PD) :
    D.mirror.IsAlternatingDiagram ↔ D.IsAlternatingDiagram :=
  AlternatingSanity.isAlternating_mirror D

/-- Relabelling a diagram preserves alternation. -/
theorem isAlternatingDiagram_of_iso {D D' : PD} (h : D.Iso D') (hD : D.IsAlternatingDiagram) :
    D'.IsAlternatingDiagram :=
  AlternatingSanity.isAlternating_of_iso h hD

/-- Travelling along a component of an alternating diagram, after an arc and the crossing at its
end the strand is over exactly when it was under before. -/
theorem isAlternatingDiagram_iff_passage (D : PD) :
    D.IsAlternatingDiagram ↔ ∀ d : D.Dart, D.isOver (D.opp (D.edge d)) = !D.isOver d :=
  AlternatingSanity.isAlternating_iff_passage D

/-- Along a component of an alternating diagram the passages are alternately over and under:
after `k` arcs the strand is on the same level as at the start exactly when `k` is even. -/
theorem isOver_pow_of_isAlternatingDiagram {D : PD} (h : D.IsAlternatingDiagram) (d : D.Dart)
    (k : ℕ) : D.isOver (((D.oppPerm * D.edgePerm) ^ k) d) = (D.isOver d != decide (Odd k)) :=
  AlternatingSanity.isOver_pow_of_isAlternating h d k

end Diagram.PD.AlternatingDiagramSanity
