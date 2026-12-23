/-
Tests for the `(-2, 3, 2n + 1)`-pretzel knots.
-/
import Canon.Knot.PretzelNegTwoThree
import Canon.Diagram.Montesinos.Sanity
import Canon.Knot.Montesinos.Sanity
import Canon.Knot.Pretzel.Sanity
import Canon.Lemmas.Diagram.ComponentsNat
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.PretzelJones

/-!
# Tests for `Canon.Knot.PretzelNegTwoThree`

* The notion is the pretzel knot of the list `(-2, 3, 2n + 1)`; a knot is the
  `(-2, 3, 2n + 1)`-pretzel knot exactly when it is isotopic to the image of a knot of `ℝ³` with
  the pretzel diagram.
* The diagram has `5 + |2n + 1|` crossings and, for `-4 ≤ n ≤ 4`, one component; with an even
  third number it has two.
* Real example: the closed braid `Knot.pretzelBraid`, an explicit curve of `ℝ³`, is the
  `(-2, 3, 3)`-pretzel knot (`n = 1`).
* Non-examples: it is not the `(-2, 3, 1)`-pretzel knot; the trefoil knots are not the
  `(-2, 3, 3)`-pretzel knot; the mirror image of the example is the pretzel knot `P(2, -3, -3)`
  and not the `(-2, 3, 3)`-pretzel knot.
* Properties: invariance under isotopy and under reversal; the crossing number is at most
  `5 + |2n + 1|`; for `n ≠ 0, -1` the knot is the Montesinos knot `M(0; -1/2, 1/3, 1/(2n + 1))`.
-/

namespace Knot.PretzelNegTwoThreeSanity

open scoped Manifold

open Diagram

/-! ### The notion through pretzel knots -/

/-- The `(-2, 3, 2n + 1)`-pretzel knot is the pretzel knot of the list `(-2, 3, 2n + 1)`. -/
theorem isPretzelNegTwoThree_iff_isPretzel (n : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsPretzelNegTwoThree n K ↔ IsPretzel [-2, 3, 2 * n + 1] K :=
  Iff.rfl

/-- The knot type is meant: a knot of the 3-sphere is the `(-2, 3, 2n + 1)`-pretzel knot exactly
when it is isotopic to the image of a knot of `ℝ³` whose vertical projection is, for some
direction, the pretzel diagram of `(-2, 3, 2n + 1)`. -/
theorem isPretzelNegTwoThree_iff_exists_isDiagramOf (n : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsPretzelNegTwoThree n K ↔
      ∃ (o : (Diagram.pretzel [-2, 3, 2 * n + 1]).Orientation)
        (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsotopicB L.toSphere ∧ (Diagram.pretzel [-2, 3, 2 * n + 1]).IsDiagramOf o L :=
  Iff.rfl

/-! ### The diagram -/

/-- The diagram of the `(-2, 3, 2n + 1)`-pretzel knot has `2 + 3 + |2n + 1|` crossings. -/
theorem numCrossings_pretzel_neg_two_three (n : ℤ) :
    (Diagram.pretzel [-2, 3, 2 * n + 1]).numCrossings = 5 + (2 * n + 1).natAbs := by
  rw [Diagram.numCrossings_pretzel]
  simp
  omega

/-- The pretzel diagrams of `(-2, 3, -7)`, `(-2, 3, -5)` and `(-2, 3, -3)` have one
component. -/
theorem numComponents_pretzel_neg_two_three_neg :
    (Diagram.pretzel [-2, 3, -7]).numComponentsB = 1 ∧
      (Diagram.pretzel [-2, 3, -5]).numComponentsB = 1 ∧
      (Diagram.pretzel [-2, 3, -3]).numComponentsB = 1 :=
  ⟨PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (11, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (11, 0), (6, 1), (2, 2),
        (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (9, 1),
        (7, 0), (7, 3), (9, 2), (10, 1), (8, 0), (8, 3), (10, 2), (11, 1), (9, 0), (9, 3), (11, 2),
        (4, 3), (10, 0), (10, 3), (1, 0)]
      1 (by decide +kernel),
    PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (9, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (9, 0), (6, 1), (2, 2),
        (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (9, 1),
        (7, 0), (7, 3), (9, 2), (4, 3), (8, 0), (8, 3), (1, 0)]
      1 (by decide +kernel),
    PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (7, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (7, 0), (6, 1), (2, 2),
        (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (4, 3), (6, 0), (6, 3), (1, 0)]
      1 (by decide +kernel)⟩

/-- The pretzel diagrams of `(-2, 3, -1)`, `(-2, 3, 1)` and `(-2, 3, 3)` have one component. -/
theorem numComponents_pretzel_neg_two_three_small :
    (Diagram.pretzel [-2, 3, -1]).numComponentsB = 1 ∧
      (Diagram.pretzel [-2, 3, 1]).numComponentsB = 1 ∧
      (Diagram.pretzel [-2, 3, 3]).numComponentsB = 1 :=
  ⟨PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (5, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (5, 0), (4, 3), (2, 2),
        (0, 1), (1, 0)]
      1 (by decide +kernel),
    PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (5, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (5, 0), (4, 3), (2, 2),
        (0, 1), (1, 0)]
      1 (by decide +kernel),
    PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (7, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (7, 0), (6, 1), (2, 2),
        (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (4, 3), (6, 0), (6, 3), (1, 0)]
      1 (by decide +kernel)⟩

/-- The pretzel diagram of `(-2, 3, 5)` has one component. -/
theorem numComponents_pretzel_neg_two_three_five :
    (Diagram.pretzel [-2, 3, 5]).numComponentsB = 1 :=
  PD.numComponentsB_eq_of_natTable _
    [(1, 1), (5, 2), (2, 1), (1, 2), (9, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
      (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (9, 0), (6, 1), (2, 2),
      (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (9, 1),
      (7, 0), (7, 3), (9, 2), (4, 3), (8, 0), (8, 3), (1, 0)]
    1 (by decide +kernel)

/-- The pretzel diagram of `(-2, 3, 7)` has one component. -/
theorem numComponents_pretzel_neg_two_three_seven :
    (Diagram.pretzel [-2, 3, 7]).numComponentsB = 1 :=
  PD.numComponentsB_eq_of_natTable _
    [(1, 1), (5, 2), (2, 1), (1, 2), (11, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
      (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (11, 0), (6, 1), (2, 2),
      (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (9, 1),
      (7, 0), (7, 3), (9, 2), (10, 1), (8, 0), (8, 3), (10, 2), (11, 1), (9, 0), (9, 3), (11, 2),
      (4, 3), (10, 0), (10, 3), (1, 0)]
    1 (by decide +kernel)

/-- The pretzel diagram of `(-2, 3, 9)` has one component. -/
theorem numComponents_pretzel_neg_two_three_nine :
    (Diagram.pretzel [-2, 3, 9]).numComponentsB = 1 :=
  PD.numComponentsB_eq_of_natTable _
    [(1, 1), (5, 2), (2, 1), (1, 2), (13, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
      (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (13, 0), (6, 1), (2, 2),
      (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (9, 1),
      (7, 0), (7, 3), (9, 2), (10, 1), (8, 0), (8, 3), (10, 2), (11, 1), (9, 0), (9, 3), (11, 2),
      (12, 1), (10, 0), (10, 3), (12, 2), (13, 1), (11, 0), (11, 3), (13, 2), (4, 3), (12, 0),
      (12, 3), (1, 0)]
    1 (by decide +kernel)

/-- For `-4 ≤ n ≤ 4` the pretzel diagram of `(-2, 3, 2n + 1)` has one component: it is a diagram
of a knot. -/
theorem numComponents_pretzel_neg_two_three :
    ∀ n ∈ Finset.Icc (-4 : ℤ) 4, (Diagram.pretzel [-2, 3, 2 * n + 1]).numComponentsB = 1 := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  interval_cases n
  · exact numComponents_pretzel_neg_two_three_neg.1
  · exact numComponents_pretzel_neg_two_three_neg.2.1
  · exact numComponents_pretzel_neg_two_three_neg.2.2
  · exact numComponents_pretzel_neg_two_three_small.1
  · exact numComponents_pretzel_neg_two_three_small.2.1
  · exact numComponents_pretzel_neg_two_three_small.2.2
  · exact numComponents_pretzel_neg_two_three_five
  · exact numComponents_pretzel_neg_two_three_seven
  · exact numComponents_pretzel_neg_two_three_nine

/-- With an even third number the diagram has two components: the pretzel diagrams of
`(-2, 3, 2)` and `(-2, 3, 4)` are diagrams of links of two components. -/
theorem numComponents_pretzel_neg_two_three_even :
    (Diagram.pretzel [-2, 3, 2]).numComponentsB = 2 ∧
      (Diagram.pretzel [-2, 3, 4]).numComponentsB = 2 :=
  ⟨PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (6, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (6, 0), (6, 1), (2, 2),
        (0, 1), (6, 2), (4, 3), (5, 0), (5, 3), (1, 0)]
      2 (by decide +kernel),
    PD.numComponentsB_eq_of_natTable _
      [(1, 1), (5, 2), (2, 1), (1, 2), (8, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
        (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (8, 0), (6, 1), (2, 2),
        (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (4, 3),
        (7, 0), (7, 3), (1, 0)]
      2 (by decide +kernel)⟩

/-- The pretzel diagram of a `(-2, 3, 2n + 1)`-pretzel knot has one component. -/
theorem numComponents_eq_one_of_isPretzelNegTwoThree (n : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzelNegTwoThree n K) : (Diagram.pretzel [-2, 3, 2 * n + 1]).numComponentsB = 1 := by
  obtain ⟨o, ho⟩ := h
  exact ho.numComponents_eq

/-! ### A real example -/

/-- The closed braid on three strands `Knot.pretzelBraid`, seen in the 3-sphere, is the
`(-2, 3, 3)`-pretzel knot, the member `n = 1` of the family. -/
theorem isPretzelNegTwoThree_one_pretzelBraid : IsPretzelNegTwoThree 1 pretzelBraid.toSphere :=
  ⟨pretzelBraidOrientation, isDiagramOfSphere_pretzelBraid⟩

/-- An explicit `(-2, 3, 3)`-pretzel knot, with nothing assumed: the closed curve
`t ↦ (r t cos 3t, r t sin 3t, -(2√3 sin 2t) - 4 sin 4t)`, `r t = 3 + √3 cos 2t + cos 4t`, is a
knot in `ℝ³`, and its image in the 3-sphere is the `(-2, 3, 3)`-pretzel knot. -/
theorem exists_isPretzelNegTwoThree_one :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, L 0 t =
        !₂[(3 + √3 * Real.cos (2 * t) + Real.cos (4 * t)) * Real.cos (3 * t),
          (3 + √3 * Real.cos (2 * t) + Real.cos (4 * t)) * Real.sin (3 * t),
          -(2 * √3 * Real.sin (2 * t)) - 4 * Real.sin (4 * t)]) ∧
      IsPretzelNegTwoThree 1 L.toSphere :=
  ⟨pretzelBraid, fun _ => rfl, isPretzelNegTwoThree_one_pretzelBraid⟩

/-! ### Non-examples: the parameter and the handedness -/

/-- The parameter matters: no knot is both the `(-2, 3, 3)`-pretzel knot and the
`(-2, 3, 1)`-pretzel knot.  The Jones polynomial tells the two diagrams apart. -/
theorem not_isPretzelNegTwoThree_zero_of_one
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzelNegTwoThree 1 K) : ¬ IsPretzelNegTwoThree 0 K := by
  obtain ⟨o, ho⟩ := h
  rintro ⟨o', ho'⟩
  exact not_isDiagramOfSphere_pretzel_one_of_three ho o' ho'

/-- The closed braid `Knot.pretzelBraid` is not the `(-2, 3, 1)`-pretzel knot. -/
theorem not_isPretzelNegTwoThree_zero_pretzelBraid :
    ¬ IsPretzelNegTwoThree 0 pretzelBraid.toSphere :=
  not_isPretzelNegTwoThree_zero_of_one _ isPretzelNegTwoThree_one_pretzelBraid

/-- The left-handed trefoil knot is not the `(-2, 3, 3)`-pretzel knot: the value of the Jones
polynomial at `t ^ (1 / 2) = 2` in `ℤ/101` is `48` on its pretzel diagram `P(1, 1, 1)` and `91`
on the pretzel diagram of `(-2, 3, 3)`. -/
theorem not_isPretzelNegTwoThree_one_leftTrefoil :
    ¬ IsPretzelNegTwoThree 1 leftTrefoil.toSphere := by
  rintro ⟨o, ho⟩
  obtain ⟨o', ho'⟩ := PretzelSanity.isPretzel_leftTrefoil
  have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
  exact absurd ((jonesAt_pretzel_neg_two_three_three o).symm.trans
    (h.trans (PretzelSanity.jonesAt_pretzel_one_one_one o'))) (by decide)

/-- The right-handed trefoil knot is not the `(-2, 3, 3)`-pretzel knot: the value of the Jones
polynomial at `t ^ (1 / 2) = 2` in `ℤ/101` is `14` on its pretzel diagram `P(-1, -1, -1)`. -/
theorem not_isPretzelNegTwoThree_one_rightTrefoil :
    ¬ IsPretzelNegTwoThree 1 rightTrefoil.toSphere := by
  rintro ⟨o, ho⟩
  obtain ⟨o', ho'⟩ := PretzelSanity.isPretzel_rightTrefoil
  have h := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two ho ho'
  exact absurd ((jonesAt_pretzel_neg_two_three_three o).symm.trans
    (h.trans (PretzelSanity.jonesAt_pretzel_neg_one_neg_one_neg_one o'))) (by decide)

/-- The mirror image of the pretzel diagram of `(-2, 3, 3)` is the pretzel diagram of
`(2, -3, -3)`. -/
theorem mirror_pretzel_neg_two_three_three :
    (Diagram.pretzel [-2, 3, 3]).mirror.Iso (Diagram.pretzel [2, -3, -3]) :=
  ⟨by decide, finCongr (by decide), fun _ => 0, by decide, by decide⟩

/-- The mirror image of the closed braid `Knot.pretzelBraid` is the pretzel knot
`P(2, -3, -3)`: changing the sign of every number of half twists gives the mirror image. -/
theorem isPretzel_mirror_pretzelBraid : IsPretzel [2, -3, -3] pretzelBraid.mirror.toSphere :=
  PretzelSanity.exists_isDiagramOfSphere_of_iso isDiagramOf_pretzelBraid.mirror.toSphere
    mirror_pretzel_neg_two_three_three

/-- The handedness matters: the closed braid `Knot.pretzelBraid`, the `(-2, 3, 3)`-pretzel knot,
is not the pretzel knot `P(2, -3, -3)`. -/
theorem not_isPretzel_two_neg_three_neg_three_pretzelBraid :
    ¬ IsPretzel [2, -3, -3] pretzelBraid.toSphere := by
  rintro ⟨o, ho⟩
  exact not_isDiagramOfSphere_pretzel_mirror_of_three isDiagramOfSphere_pretzelBraid o ho

/-- The mirror image of the closed braid `Knot.pretzelBraid` is not the `(-2, 3, 3)`-pretzel
knot: this knot differs from its mirror image. -/
theorem not_isPretzelNegTwoThree_one_mirror_pretzelBraid :
    ¬ IsPretzelNegTwoThree 1 pretzelBraid.mirror.toSphere := by
  rintro ⟨o, ho⟩
  obtain ⟨o', ho'⟩ := isPretzel_mirror_pretzelBraid
  exact not_isDiagramOfSphere_pretzel_mirror_of_three ho o' ho'

/-! ### Properties -/

/-- A knot isotopic to the `(-2, 3, 2n + 1)`-pretzel knot is the `(-2, 3, 2n + 1)`-pretzel
knot. -/
theorem isPretzelNegTwoThree_of_isotopic (n : ℤ)
    (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzelNegTwoThree n K) (hK : K.IsotopicB K') : IsPretzelNegTwoThree n K' :=
  PretzelSanity.isPretzel_of_isotopic _ K K' h hK

/-- The direction plays no role: the `(-2, 3, 2n + 1)`-pretzel knot with its direction reversed
is the `(-2, 3, 2n + 1)`-pretzel knot. -/
theorem isPretzelNegTwoThree_reverse (n : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzelNegTwoThree n K) : IsPretzelNegTwoThree n K.reverse := by
  obtain ⟨o, ho⟩ := h
  exact ⟨⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp],
    o.loopDir⟩, ho.reverse fun _ => rfl⟩

/-- A `(-2, 3, 2n + 1)`-pretzel knot is the image in the 3-sphere of a knot of `ℝ³` with
crossing number at most `5 + |2n + 1|`. -/
theorem exists_crossingNumber_le_of_isPretzelNegTwoThree (n : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzelNegTwoThree n K) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L.toSphere ∧ crossingNumber L ≤ 5 + (2 * n + 1).natAbs := by
  obtain ⟨o, L, hL, D, hD, hDL⟩ := h
  refine ⟨L, hL, ?_⟩
  have h1 : crossingNumber L ≤ (Diagram.pretzel [-2, 3, 2 * n + 1]).numCrossings :=
    Nat.sInf_le ⟨D, hDL, hD.numCrossings_eq.symm⟩
  rwa [numCrossings_pretzel_neg_two_three] at h1

/-- For `n ≠ 0, -1` the `(-2, 3, 2n + 1)`-pretzel knot is the Montesinos knot `M(0; -1/2, 1/3,
1/(2n + 1))` of the three rational tangles `-1/2`, `1/3` and `1/(2n + 1)`. -/
theorem isMontesinos_of_isPretzelNegTwoThree (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ -1)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsPretzelNegTwoThree n K) :
    IsMontesinos K 0 [-1 / 2, 1 / 3, 1 / ((2 * n + 1 : ℤ) : ℚ)] := by
  obtain ⟨o, ho⟩ := h
  refine MontesinosSanity.isMontesinos_of_pretzel_neg_two_three (2 * n + 1) ?_ K o ho
  rcases abs_cases (2 * n + 1) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> omega

end Knot.PretzelNegTwoThreeSanity
