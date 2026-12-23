/-
Tests for pretzel knots.
-/
import Canon.Knot.Pretzel
import Canon.Diagram.Alternating
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.CrossingNumber
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.PretzelBraid
import Canon.Lemmas.Knot.TwistKnotJones

/-!
# Tests for `Canon.Knot.Pretzel`

The pretzel diagram of `(1, 1, 1)` is the standard diagram of the left-handed trefoil and that of
`(-1, -1, -1)` the standard diagram of the right-handed trefoil, so the trefoil knots of the
3-sphere are the pretzel knots `P(1, 1, 1)` and `P(-1, -1, -1)`.  The pretzel diagram of
`(-2, 3, 7)` has twelve crossings and one component and is not alternating; a
`(-2, 3, 7)`-pretzel knot has crossing number at most twelve.  The pretzel diagrams of `(1, 1)`
and of `(2, 2, 2)` have two and three components, so no knot is `P(1, 1)` or `P(2, 2, 2)`.  An
explicit closed braid on three strands is the pretzel knot `P(-2, 3, 3)`, the first knot of the
family `P(-2, 3, 2n + 1)`.  The sign of the entries matters: the value of the Jones polynomial at
`t ^ (1 / 2) = 2` in `ℤ/101` is `48` on the pretzel diagram of `(1, 1, 1)` and `14` on that of
`(-1, -1, -1)`, so the right-handed trefoil is not `P(1, 1, 1)` and the left-handed trefoil is
not `P(-1, -1, -1)`.
-/

namespace Knot.PretzelSanity

open scoped Manifold

open Diagram Diagram.Example

/-! ### The diagrams -/

set_option maxRecDepth 100000 in
/-- The pretzel diagram of `(1, 1, 1)` is the standard diagram of the left-handed trefoil. -/
theorem pretzel_one_one_one : (Diagram.pretzel [1, 1, 1]).Iso trefoilLeft := by
  decide

set_option maxRecDepth 100000 in
/-- The pretzel diagram of `(-1, -1, -1)` is the standard diagram of the right-handed trefoil. -/
theorem pretzel_neg_one_neg_one_neg_one : (Diagram.pretzel [-1, -1, -1]).Iso trefoilRight := by
  decide

set_option maxRecDepth 1000000 in
/-- The pretzel diagram of `(-2, 3, 7)` has twelve crossings and one component, and it is not
alternating. -/
theorem pretzel_neg_two_three_seven :
    (Diagram.pretzel [-2, 3, 7]).numCrossings = 12 ∧
      (Diagram.pretzel [-2, 3, 7]).numComponentsB = 1 ∧
      ¬ (Diagram.pretzel [-2, 3, 7]).IsAlternating := by
  decide

set_option maxRecDepth 100000 in
/-- The pretzel diagrams of `(1, 1)` and of `(2, 2, 2)` have two and three components. -/
theorem numComponents_pretzel :
    (Diagram.pretzel [1, 1]).numComponentsB = 2 ∧
      (Diagram.pretzel [2, 2, 2]).numComponentsB = 3 := by
  decide

/-! ### The knots -/

/-- A knot isotopic to the pretzel knot `P(q)` is the pretzel knot `P(q)`. -/
theorem isPretzel_of_isotopic (q : List ℤ)
    (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzel q K) (hK : K.IsotopicB K') : IsPretzel q K' := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, ho.of_isotopic hK⟩

/-- The pretzel diagram of a pretzel knot has one component. -/
theorem numComponents_eq_one_of_isPretzel (q : List ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzel q K) : (Diagram.pretzel q).numComponentsB = 1 := by
  obtain ⟨o, ho⟩ := h
  exact ho.numComponents_eq

/-- No knot is `P(1, 1)`: the diagram is that of a link of two components. -/
theorem not_isPretzel_one_one
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsPretzel [1, 1] K := fun h => by
  have h1 := numComponents_eq_one_of_isPretzel _ K h
  rw [numComponents_pretzel.1] at h1
  omega

/-- No knot is `P(2, 2, 2)`: the diagram is that of a link of three components. -/
theorem not_isPretzel_two_two_two
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsPretzel [2, 2, 2] K := fun h => by
  have h1 := numComponents_eq_one_of_isPretzel _ K h
  rw [numComponents_pretzel.2] at h1
  omega

/-- A `(-2, 3, 7)`-pretzel knot is the image in the 3-sphere of a knot of `ℝ³` with crossing
number at most twelve. -/
theorem exists_crossingNumber_le_of_isPretzel
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzel [-2, 3, 7] K) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L.toSphere ∧ crossingNumber L ≤ 12 := by
  obtain ⟨o, L, hL, D, hD, hDL⟩ := h
  refine ⟨L, hL, ?_⟩
  have h1 : crossingNumber L ≤ (Diagram.pretzel [-2, 3, 7]).numCrossings :=
    Nat.sInf_le ⟨D, hDL, hD.numCrossings_eq.symm⟩
  rwa [pretzel_neg_two_three_seven.1] at h1

/-- A code that differs by a relabelling from a diagram of a link in the 3-sphere is, with some
direction, a diagram of that link. -/
theorem exists_isDiagramOfSphere_of_iso {k : ℕ} {P P' : PD} {o : P.Orientation}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hi : P.Iso P') :
    ∃ o' : P'.Orientation, P'.IsDiagramOfSphere o' K := by
  obtain ⟨L, hL, D, hD, hDL⟩ := h
  obtain ⟨o', ho'⟩ := hD.of_iso hi
  exact ⟨o', L, hL, D, ho', hDL⟩

/-- The left-handed trefoil knot of the 3-sphere is the pretzel knot `P(1, 1, 1)`. -/
theorem isPretzel_leftTrefoil : IsPretzel [1, 1, 1] leftTrefoil.toSphere :=
  exists_isDiagramOfSphere_of_iso PD.PresentsSanity.isDiagramOfSphere_leftTrefoil
    (PD.Iso.symm pretzel_one_one_one)

/-- The right-handed trefoil knot of the 3-sphere, the mirror image of the left-handed one, is
the pretzel knot `P(-1, -1, -1)`. -/
theorem isPretzel_rightTrefoil : IsPretzel [-1, -1, -1] rightTrefoil.toSphere := by
  have h1 := (PD.PresentsSanity.isDiagramOf_leftTrefoil.mirror).toSphere
  have h2 : trefoilLeft.mirror.Iso (Diagram.pretzel [-1, -1, -1]) := by
    set_option maxRecDepth 100000 in decide
  exact exists_isDiagramOfSphere_of_iso h1 h2

/-- Example of the family `P(-2, 3, 2n + 1)` of the source, with `n = 1`: the explicit closed
braid on three strands `Knot.pretzelBraid`, with eight positive crossings, is the pretzel knot
`P(-2, 3, 3)` in the 3-sphere. -/
theorem isPretzel_pretzelBraid : IsPretzel [-2, 3, 3] pretzelBraid.toSphere :=
  ⟨pretzelBraidOrientation, isDiagramOfSphere_pretzelBraid⟩

/-! ### The sign of the entries -/

/-- The value at `t ^ (1 / 2) = 2` in `ℤ/101` of the Jones polynomial of the pretzel diagram of
`(1, 1, 1)` is `48`, for every orientation: the arcs of the diagram, the directions of its darts
for one orientation, and the value of the state sum. -/
theorem jonesAt_pretzel_one_one_one (o : (Diagram.pretzel [1, 1, 1]).Orientation) :
    LinkPoly.jonesAt TwistKnotJones.two (Diagram.pretzel [1, 1, 1]) o = 48 :=
  LinkPoly.jonesAt_eq_of_tables TwistKnotJones.two _
    [(2, 3), (2, 2), (1, 1), (1, 0), (0, 3), (0, 2), (2, 1), (2, 0), (1, 3), (1, 2), (0, 1),
      (0, 0)]
    [true, true, false, false, true, true, false, false, true, true, false, false]
    48 (by decide +kernel) o

/-- The value at `t ^ (1 / 2) = 2` in `ℤ/101` of the Jones polynomial of the pretzel diagram of
`(-1, -1, -1)` is `14`, for every orientation. -/
theorem jonesAt_pretzel_neg_one_neg_one_neg_one
    (o : (Diagram.pretzel [-1, -1, -1]).Orientation) :
    LinkPoly.jonesAt TwistKnotJones.two (Diagram.pretzel [-1, -1, -1]) o = 14 :=
  LinkPoly.jonesAt_eq_of_tables TwistKnotJones.two _
    [(2, 3), (2, 2), (1, 1), (1, 0), (0, 3), (0, 2), (2, 1), (2, 0), (1, 3), (1, 2), (0, 1),
      (0, 0)]
    [true, true, false, false, true, true, false, false, true, true, false, false]
    14 (by decide +kernel) o

/-- The right-handed trefoil knot is not the pretzel knot `P(1, 1, 1)`: the sign of the entries
matters.  The Jones polynomial tells the pretzel diagram of `(1, 1, 1)` from that of
`(-1, -1, -1)`, a diagram of the right-handed trefoil. -/
theorem not_isPretzel_one_one_one_rightTrefoil : ¬ IsPretzel [1, 1, 1] rightTrefoil.toSphere := by
  rintro ⟨o, ho⟩
  obtain ⟨o', ho'⟩ := isPretzel_rightTrefoil
  have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
  exact absurd ((jonesAt_pretzel_one_one_one o).symm.trans
    (h.trans (jonesAt_pretzel_neg_one_neg_one_neg_one o'))) (by decide)

/-- The left-handed trefoil knot is not the pretzel knot `P(-1, -1, -1)`. -/
theorem not_isPretzel_neg_one_neg_one_neg_one_leftTrefoil :
    ¬ IsPretzel [-1, -1, -1] leftTrefoil.toSphere := by
  rintro ⟨o, ho⟩
  obtain ⟨o', ho'⟩ := isPretzel_leftTrefoil
  have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
  exact absurd ((jonesAt_pretzel_neg_one_neg_one_neg_one o).symm.trans
    (h.trans (jonesAt_pretzel_one_one_one o'))) (by decide)

end Knot.PretzelSanity
