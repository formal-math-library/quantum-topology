/-
Tests for the twist knots `K_p`.
-/
import Canon.Knot.TwistKnotOfFullTwists
import Canon.Knot.DoubleTwist.Sanity

/-!
# Tests for `Canon.Knot.TwistKnotOfFullTwists`

* The notion is the twist knot of `Knot.IsTwistKnot`, the double twist knot `J(2, 2p)`; its
  diagram has `2 |p| + 2` crossings and one component, and it is alternating for `p = -1, -2` and
  not for `p = 1, 2`.
* Real examples, the normalisation of the sign of `p`: the left-handed trefoil is `K_1`, the
  figure-eight knot is `K_{-1}`, the explicit knot `Knot.sixOnePlat` is `K_{-2}`, a knot `6_1`,
  and a knot `K_0` is trivial.
* Non-examples: the right-handed trefoil and the figure-eight knot are not `K_1`; the unknot and
  the left-handed trefoil are not `K_{-1}`; the knot `Knot.sixOnePlat` and its mirror image are
  not `K_2`.
* Values: the Jones polynomials of `K_{-2}`, `K_{-1}`, `K_1`, `K_2` are those of the knots `6_1`,
  `4_1`, `3_1`, `5_2`.
* Properties: invariance under isotopy.
-/

namespace Knot.TwistKnotOfFullTwistsSanity

open scoped Manifold

open Diagram

/-! ### The notion through twist knots and double twist knots -/

/-- The twist knot `K_p` is the twist knot with `p` full twists of `Knot.IsTwistKnot`. -/
theorem isTwistKnotOfFullTwists_iff_isTwistKnot (p : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsTwistKnotOfFullTwists p K ↔ IsTwistKnot p K :=
  Iff.rfl

/-- The twist knot `K_p` is the double twist knot `J(2, 2p)`: a clasp of two half twists and a
twist region of `2p` half twists, that is of `p` full twists. -/
theorem isTwistKnotOfFullTwists_iff_isDoubleTwist (p : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsTwistKnotOfFullTwists p K ↔ IsDoubleTwist 2 (2 * p) K :=
  Iff.rfl

/-- The knot type is meant: a knot of the 3-sphere is the twist knot `K_p` exactly when it is
isotopic to the image of a knot of `ℝ³` whose vertical projection is, for some direction, the
diagram of the twist knot with `p` full twists. -/
theorem isTwistKnotOfFullTwists_iff_exists_isDiagramOf (p : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsTwistKnotOfFullTwists p K ↔
      ∃ (o : (twistKnotDiagram p).Orientation) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsotopicB L.toSphere ∧ (twistKnotDiagram p).IsDiagramOf o L :=
  Iff.rfl

/-! ### The diagram -/

/-- The diagram of the twist knot `K_p` has `2 |p| + 2` crossings: `2 |p|` in the twist region
and two in the clasp. -/
theorem numCrossings_twistKnotDiagram (p : ℤ) :
    (twistKnotDiagram p).numCrossings = 2 * p.natAbs + 2 :=
  DoubleTwistSanity.numCrossings_twistKnotDiagram p

/-- The diagram of a twist knot `K_p` has one component. -/
theorem numComponents_eq_one_of_isTwistKnotOfFullTwists (p : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsTwistKnotOfFullTwists p K) : (twistKnotDiagram p).numComponentsB = 1 := by
  obtain ⟨o, ho⟩ := h
  exact ho.numComponents_eq

/-- The handedness of the twisting against the negative clasp: the diagrams of `K_{-1}` and
`K_{-2}` are alternating, those of `K_1` and `K_2` are not. -/
theorem isAlternating_twistKnotDiagram :
    (twistKnotDiagram (-1)).IsAlternating ∧ (twistKnotDiagram (-2)).IsAlternating ∧
      ¬ (twistKnotDiagram 1).IsAlternating ∧ ¬ (twistKnotDiagram 2).IsAlternating :=
  DoubleTwistSanity.isAlternating_twistKnotDiagram

/-! ### Real examples: the normalisation of the sign -/

/-- The twist knot `K_1` is the trefoil: the left-handed trefoil knot of the 3-sphere is the
twist knot `K_1`. -/
theorem isTwistKnotOfFullTwists_one_leftTrefoil :
    IsTwistKnotOfFullTwists 1 leftTrefoil.toSphere :=
  DoubleTwistSanity.isTwistKnot_one_leftTrefoil

/-- The twist knot `K_{-1}` is the figure-eight knot. -/
theorem isTwistKnotOfFullTwists_neg_one_figureEight :
    IsTwistKnotOfFullTwists (-1) figureEight.toSphere :=
  DoubleTwistSanity.isTwistKnot_neg_one_figureEight

/-- The twist knot `K_{-2}` is the knot `6_1`: the explicit knot `Knot.sixOnePlat`, whose
vertical projection is the alternating diagram with six crossings of the knot `6_1`, is the
twist knot `K_{-2}`, and every twist knot `K_{-2}` is a knot `6_1`. -/
theorem isTwistKnotOfFullTwists_neg_two_sixOnePlat :
    IsTwistKnotOfFullTwists (-2) sixOnePlat.toSphere ∧
      ∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsTwistKnotOfFullTwists (-2) K → IsSixOne K :=
  ⟨DoubleTwistSanity.isTwistKnot_neg_two_sixOnePlat,
    fun K => (DoubleTwistSanity.isFiveTwo_isSixOne_of_isTwistKnot K).2⟩

/-- When `p = 0` the strands do not wind at all: a twist knot `K_0` is trivial. -/
theorem isotopic_unknot_of_isTwistKnotOfFullTwists_zero
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsTwistKnotOfFullTwists 0 K) : K.IsotopicB unknot.toSphere :=
  DoubleTwistSanity.isotopic_unknot_of_isTwistKnot_zero h

/-! ### Non-examples -/

/-- The right-handed trefoil knot is not the twist knot `K_1`, and neither is the figure-eight
knot. -/
theorem not_isTwistKnotOfFullTwists_one_rightTrefoil :
    ¬ IsTwistKnotOfFullTwists 1 rightTrefoil.toSphere ∧
      ¬ IsTwistKnotOfFullTwists 1 figureEight.toSphere :=
  DoubleTwistSanity.not_isTwistKnot_one_rightTrefoil

/-- The unknot is not the twist knot `K_{-1}`. -/
theorem not_isTwistKnotOfFullTwists_neg_one_unknot :
    ¬ IsTwistKnotOfFullTwists (-1) unknot.toSphere :=
  DoubleTwistSanity.not_isTwistKnot_neg_one_unknot

/-- The sign of `p` matters: the left-handed trefoil, the twist knot `K_1`, is not the twist
knot `K_{-1}`. -/
theorem not_isTwistKnotOfFullTwists_neg_one_leftTrefoil :
    ¬ IsTwistKnotOfFullTwists (-1) leftTrefoil.toSphere :=
  DoubleTwistSanity.not_isTwistKnot_neg_one_leftTrefoil

/-- The twist knot `K_2` is neither the knot `Knot.sixOnePlat`, the twist knot `K_{-2}`, nor its
mirror image. -/
theorem not_isTwistKnotOfFullTwists_two_sixOnePlat :
    ¬ IsTwistKnotOfFullTwists 2 sixOnePlat.toSphere ∧
      ¬ IsTwistKnotOfFullTwists 2 sixOnePlat.mirror.toSphere :=
  DoubleTwistSanity.not_isTwistKnot_two_sixOnePlat

/-- No knot is both a twist knot `K_2` and a twist knot `K_{-2}`. -/
theorem not_isTwistKnotOfFullTwists_two_of_neg_two
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsTwistKnotOfFullTwists (-2) K) : ¬ IsTwistKnotOfFullTwists 2 K :=
  DoubleTwistSanity.not_isTwistKnot_two_of_isTwistKnot_neg_two h

/-! ### Values and properties -/

open LaurentPolynomial in
/-- The Jones polynomials of the twist knots with at most two full twists, in the variable
`T = t ^ (1 / 2)`, on every diagram of the knot: `K_{-2}` has the polynomial
`t ^ (-2) - t ^ (-1) + 2 - 2 t + t ^ 2 - t ^ 3 + t ^ 4` of a knot `6_1`, `K_{-1}` the polynomial
`t ^ (-2) - t ^ (-1) + 1 - t + t ^ 2` of the figure-eight knot, `K_1` the polynomial
`-t ^ (-4) + t ^ (-3) + t ^ (-1)` of the left-handed trefoil, and `K_2` the polynomial
`-t ^ (-6) + t ^ (-5) - t ^ (-4) + 2 t ^ (-3) - t ^ (-2) + t ^ (-1)` of a knot `5_2`. -/
theorem jones_of_isTwistKnotOfFullTwists
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOfSphere o K) :
    (IsTwistKnotOfFullTwists (-2) K →
      LinkPoly.jones P o = T (-4) - T (-2) + 2 - 2 * T 2 + T 4 - T 6 + T 8) ∧
    (IsTwistKnotOfFullTwists (-1) K → LinkPoly.jones P o = T (-4) - T (-2) + 1 - T 2 + T 4) ∧
    (IsTwistKnotOfFullTwists 1 K → LinkPoly.jones P o = -T (-8) + T (-6) + T (-2)) ∧
    (IsTwistKnotOfFullTwists 2 K →
      LinkPoly.jones P o = -T (-12) + T (-10) - T (-8) + 2 * T (-6) - T (-4) + T (-2)) :=
  DoubleTwistSanity.jones_of_isTwistKnot h

/-- A knot isotopic to the twist knot `K_p` is the twist knot `K_p`. -/
theorem isTwistKnotOfFullTwists_of_isotopic (p : ℤ)
    (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsTwistKnotOfFullTwists p K) (hK : K.IsotopicB K') : IsTwistKnotOfFullTwists p K' :=
  DoubleTwistSanity.isTwistKnot_of_isotopic p K K' h hK

end Knot.TwistKnotOfFullTwistsSanity
