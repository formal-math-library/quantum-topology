/-
Tests for the knots `5_2` and `6_1`.
-/
import Canon.Knot.SmallTwistKnots
import Canon.Knot.CrossingNumber
import Canon.Knot.DoubleTwist.Sanity
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.Knot.TwistKnotPlats

/-!
# Tests for `Canon.Knot.SmallTwistKnots`

The diagrams of `J(2, -3)` and `J(2, -4)` have five and six crossings, one component, and are
alternating; the continued fractions of their bands are `7/3` and `9/4`.  The diagrams of
`J(-2, 3)` and `J(-2, 4)` are their mirror images.  The diagrams of `J(2, 3)` and `J(2, 4)`, whose
two bands have the same handedness, are not alternating.

Being the knot `5_2`, or the knot `6_1`, is a property of the isotopy class of a knot, shared by
the mirror image; such a knot is the image of a knot of `ℝ³` with crossing number at most five,
respectively six.

The Jones polynomial is the same on all diagrams of a knot, and its values tell knots apart: a
knot `5_2` is not a knot `6_1`; the unknot and the figure-eight knot are neither; the double twist
knots `J(2, 3)` and `J(2, 4)` of the signed notation, with both bands of the same handedness, are
not the knots `5_2` and `6_1`; and each of the two knots is different from its mirror image.

The explicit closed curve `Knot.fiveTwoPlat` of `ℝ³` is the knot `5_2`: its vertical projection has
five crossings and the code of `J(2, -3)`.  Its mirror image is the knot `5_2` as well, by the
diagram of `J(-2, 3)`.  Likewise the explicit closed curve `Knot.sixOnePlat` is the knot `6_1`,
by the diagram of `J(2, -4)`, and its mirror image by the diagram of `J(-2, 4)`.
-/

namespace Knot.SmallTwistKnotsSanity

open scoped Manifold

open Diagram Diagram.Example Knot.DoubleTwistSanity

/-! ### The diagrams -/

/-- The two diagrams of the knot `5_2` have five crossings, those of the knot `6_1` six. -/
theorem numCrossings_diagrams :
    (doubleTwistDiagram 2 (-3)).numCrossings = 5 ∧ (doubleTwistDiagram (-2) 3).numCrossings = 5 ∧
      (doubleTwistDiagram 2 (-4)).numCrossings = 6 ∧
      (doubleTwistDiagram (-2) 4).numCrossings = 6 := by
  simp only [numCrossings_doubleTwistDiagram]
  decide

set_option maxRecDepth 100000 in
/-- The diagrams of the knots `5_2` and `6_1` are alternating. -/
theorem isAlternating_diagrams :
    (doubleTwistDiagram 2 (-3)).IsAlternating ∧ (doubleTwistDiagram (-2) 3).IsAlternating ∧
      (doubleTwistDiagram 2 (-4)).IsAlternating ∧ (doubleTwistDiagram (-2) 4).IsAlternating := by
  decide

set_option maxRecDepth 100000 in
/-- With both bands right-handed the diagrams of `J(2, 3)` and `J(2, 4)` are not alternating:
the source's `J(2, 3)` and `J(2, 4)`, which are alternating, are `J(2, -3)` and `J(2, -4)` in
the signed notation. -/
theorem not_isAlternating_same_handedness :
    ¬ (doubleTwistDiagram 2 3).IsAlternating ∧ ¬ (doubleTwistDiagram 2 4).IsAlternating := by
  decide

set_option maxRecDepth 100000 in
/-- The diagrams of the knots `5_2` and `6_1` have one component. -/
theorem numComponents_diagrams :
    (doubleTwistDiagram 2 (-3)).numComponentsB = 1 ∧
      (doubleTwistDiagram (-2) 3).numComponentsB = 1 ∧
      (doubleTwistDiagram 2 (-4)).numComponentsB = 1 ∧
      (doubleTwistDiagram (-2) 4).numComponentsB = 1 := by
  decide

/-- The continued fractions with entries `2, 3` and `2, 4`, the numbers of crossings of the two
bands, are `7/3` and `9/4`. -/
theorem fraction_bands : fraction [2, 3] = (7, 3) ∧ fraction [2, 4] = (9, 4) := by
  decide

set_option maxRecDepth 100000 in
/-- The two diagrams of the knot `5_2` are mirror images of each other, and so are the two
diagrams of the knot `6_1`. -/
theorem mirror_diagrams :
    (doubleTwistDiagram 2 (-3)).mirror.Iso (doubleTwistDiagram (-2) 3) ∧
      (doubleTwistDiagram 2 (-4)).mirror.Iso (doubleTwistDiagram (-2) 4) := by
  decide

set_option maxRecDepth 100000 in
/-- The mirror images of the second diagrams are the first ones. -/
theorem mirror_diagrams' :
    (doubleTwistDiagram (-2) 3).mirror.Iso (doubleTwistDiagram 2 (-3)) ∧
      (doubleTwistDiagram (-2) 4).mirror.Iso (doubleTwistDiagram 2 (-4)) := by
  decide

/-! ### The knots -/

/-- The knot `6_1` is the twist knot `K_{-2}`, with two full twists twisted against the clasp,
or its mirror image. -/
theorem isSixOne_iff_isTwistKnot
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSixOne K ↔ IsTwistKnot (-2) K ∨ IsDoubleTwist (-2) 4 K :=
  Iff.rfl

/-- The knot `5_2` is the knot with the 2-bridge diagram of the continued fraction `[2, 3]`, or
with its mirror image, the 2-bridge diagram of `[-2, -3]`. -/
theorem isFiveTwo_iff_twoBridge
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsFiveTwo K ↔
      (∃ o : (twoBridge [2, 3]).Orientation, (twoBridge [2, 3]).IsDiagramOfSphere o K) ∨
        ∃ o : (twoBridge [-2, -3]).Orientation, (twoBridge [-2, -3]).IsDiagramOfSphere o K :=
  Iff.rfl

/-- The knot `6_1` is the knot with the 2-bridge diagram of the continued fraction `[2, 4]`, or
with its mirror image, the 2-bridge diagram of `[-2, -4]`. -/
theorem isSixOne_iff_twoBridge
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSixOne K ↔
      (∃ o : (twoBridge [2, 4]).Orientation, (twoBridge [2, 4]).IsDiagramOfSphere o K) ∨
        ∃ o : (twoBridge [-2, -4]).Orientation, (twoBridge [-2, -4]).IsDiagramOfSphere o K :=
  Iff.rfl

/-- The knot `5_2` has an alternating diagram with five crossings and one component. -/
theorem exists_alternating_diagram_of_isFiveTwo
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : IsFiveTwo K) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.numCrossings = 5 ∧
      P.IsAlternating ∧ P.numComponentsB = 1 := by
  rcases h with ⟨o, ho⟩ | ⟨o, ho⟩
  · exact ⟨_, o, ho, numCrossings_diagrams.1, isAlternating_diagrams.1, numComponents_diagrams.1⟩
  · exact ⟨_, o, ho, numCrossings_diagrams.2.1, isAlternating_diagrams.2.1,
      numComponents_diagrams.2.1⟩

/-- The knot `6_1` has an alternating diagram with six crossings and one component. -/
theorem exists_alternating_diagram_of_isSixOne
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : IsSixOne K) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.numCrossings = 6 ∧
      P.IsAlternating ∧ P.numComponentsB = 1 := by
  rcases h with ⟨o, ho⟩ | ⟨o, ho⟩
  · exact ⟨_, o, ho, numCrossings_diagrams.2.2.1, isAlternating_diagrams.2.2.1,
      numComponents_diagrams.2.2.1⟩
  · exact ⟨_, o, ho, numCrossings_diagrams.2.2.2, isAlternating_diagrams.2.2.2,
      numComponents_diagrams.2.2.2⟩

/-- A knot isotopic to the knot `5_2` is the knot `5_2`. -/
theorem isFiveTwo_of_isotopic
    (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsFiveTwo K) (hK : K.IsotopicB K') : IsFiveTwo K' :=
  h.imp (fun h => isDoubleTwist_of_isotopic _ _ K K' h hK)
    fun h => isDoubleTwist_of_isotopic _ _ K K' h hK

/-- A knot isotopic to the knot `6_1` is the knot `6_1`. -/
theorem isSixOne_of_isotopic
    (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsSixOne K) (hK : K.IsotopicB K') : IsSixOne K' :=
  h.imp (fun h => isDoubleTwist_of_isotopic _ _ K K' h hK)
    fun h => isDoubleTwist_of_isotopic _ _ K K' h hK

/-- If the mirror image of the diagram of `J(k, l)` is the diagram of `J(k', l')`, then the mirror
image of a double twist knot `J(k, l)` is a double twist knot `J(k', l')`. -/
theorem isDoubleTwist_mirror {k l k' l' : ℤ}
    (hi : (doubleTwistDiagram k l).mirror.Iso (doubleTwistDiagram k' l'))
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsDoubleTwist k l L.toSphere) : IsDoubleTwist k' l' L.mirror.toSphere := by
  obtain ⟨o, ho⟩ := h
  exact exists_isDiagramOfSphere_of_iso (PD.isDiagramOfSphere_toSphere_iff.1 ho).mirror.toSphere hi

/-- The mirror image of the knot `5_2` is the knot `5_2`: the knot table has one entry for
both. -/
theorem isFiveTwo_mirror
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsFiveTwo L.toSphere) : IsFiveTwo L.mirror.toSphere :=
  h.elim (fun h => Or.inr (isDoubleTwist_mirror mirror_diagrams.1 L h))
    fun h => Or.inl (isDoubleTwist_mirror mirror_diagrams'.1 L h)

/-- The mirror image of the knot `6_1` is the knot `6_1`. -/
theorem isSixOne_mirror
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsSixOne L.toSphere) : IsSixOne L.mirror.toSphere :=
  h.elim (fun h => Or.inr (isDoubleTwist_mirror mirror_diagrams.2 L h))
    fun h => Or.inl (isDoubleTwist_mirror mirror_diagrams'.2 L h)

/-- A double twist knot `J(k, l)` in the 3-sphere is the image of a knot of `ℝ³` with crossing
number at most `|k| + |l|`. -/
theorem exists_crossingNumber_le_of_isDoubleTwist (k l : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsDoubleTwist k l K) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L.toSphere ∧ crossingNumber L ≤ k.natAbs + l.natAbs := by
  obtain ⟨o, L, hL, hD⟩ := h
  refine ⟨L, hL, ?_⟩
  rw [← numCrossings_doubleTwistDiagram]
  exact PD.PresentsSanity.crossingNumber_le_numCrossings _ o L hD

/-- The knot `5_2` has crossing number at most five: it is the image in the 3-sphere of a knot of
`ℝ³` with a plane diagram of at most five crossings. -/
theorem exists_crossingNumber_le_five_of_isFiveTwo
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : IsFiveTwo K) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L.toSphere ∧ crossingNumber L ≤ 5 :=
  h.elim (exists_crossingNumber_le_of_isDoubleTwist 2 (-3) K)
    (exists_crossingNumber_le_of_isDoubleTwist (-2) 3 K)

/-- The knot `6_1` has crossing number at most six. -/
theorem exists_crossingNumber_le_six_of_isSixOne
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : IsSixOne K) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L.toSphere ∧ crossingNumber L ≤ 6 :=
  h.elim (exists_crossingNumber_le_of_isDoubleTwist 2 (-4) K)
    (exists_crossingNumber_le_of_isDoubleTwist (-2) 4 K)

/-! ### An explicit knot `5_2` -/

/-- The knot `Knot.fiveTwoPlat` of `ℝ³`, the closed curve
`t ↦ (cos 2t, cos t (6 sin t - 1)(3 sin t - 1)(2 sin t - 1) - sin t (19 - 15 cos 2t),
-2 cos t (4 sin t - 1)(5 sin t - 2) - sin t (25 + 70 cos 2t))`, is the double twist knot
`J(2, -3)`: the code of its vertical projection is the diagram of `J(2, -3)`. -/
theorem isDoubleTwist_fiveTwoPlat : IsDoubleTwist 2 (-3) fiveTwoPlat.toSphere :=
  ⟨fiveTwoOrientation, isDiagramOfSphere_fiveTwoPlat⟩

/-- The knot `Knot.fiveTwoPlat` is the knot `5_2`. -/
theorem isFiveTwo_fiveTwoPlat : IsFiveTwo fiveTwoPlat.toSphere :=
  Or.inl isDoubleTwist_fiveTwoPlat

/-- There is a knot of `ℝ³` parametrised by the closed curve
`t ↦ (cos 2t, c (6s - 1)(3s - 1)(2s - 1) - s (4 + 30 s²), -2 c (4s - 1)(5s - 2) - s (95 - 140 s²))`,
where `c = cos t` and `s = sin t`, and its image in the 3-sphere is the knot `5_2`. -/
theorem exists_isFiveTwo_curve :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, L 0 t = !₂[Real.cos (2 * t),
        Real.cos t * ((6 * Real.sin t - 1) * (3 * Real.sin t - 1) * (2 * Real.sin t - 1)) -
          Real.sin t * (4 + 30 * Real.sin t ^ 2),
        -2 * Real.cos t * ((4 * Real.sin t - 1) * (5 * Real.sin t - 2)) -
          Real.sin t * (95 - 140 * Real.sin t ^ 2)]) ∧
      IsFiveTwo L.toSphere :=
  ⟨fiveTwoPlat, fun _ => rfl, isFiveTwo_fiveTwoPlat⟩

/-- The mirror image of the knot `Knot.fiveTwoPlat` is the double twist knot `J(-2, 3)`. -/
theorem isDoubleTwist_mirror_fiveTwoPlat : IsDoubleTwist (-2) 3 fiveTwoPlat.mirror.toSphere :=
  isDoubleTwist_mirror mirror_diagrams.1 fiveTwoPlat isDoubleTwist_fiveTwoPlat

/-- The mirror image of the knot `Knot.fiveTwoPlat` is the knot `5_2`. -/
theorem isFiveTwo_mirror_fiveTwoPlat : IsFiveTwo fiveTwoPlat.mirror.toSphere :=
  Or.inr isDoubleTwist_mirror_fiveTwoPlat

/-- The knot `Knot.fiveTwoPlat` has crossing number at most five. -/
theorem crossingNumber_fiveTwoPlat_le : crossingNumber fiveTwoPlat ≤ 5 :=
  PD.PresentsSanity.crossingNumber_le_numCrossings _ _ _ isDiagramOf_fiveTwoPlat

/-! ### An explicit knot `6_1` -/

/-- The knot `Knot.sixOnePlat` of `ℝ³`, the closed curve
`t ↦ (cos 2t, cos t (8 sin t - 1)(6 sin t - 1)(4 sin t - 1)(2 sin t - 1) + sin t (167 - 166 cos 2t),
-cos t (7 sin t - 1)(5 sin t - 1)(3 sin t - 1) + sin t (36 + 78 cos 2t))`, is the double twist knot
`J(2, -4)`: the code of its vertical projection is the diagram of `J(2, -4)`. -/
theorem isDoubleTwist_sixOnePlat : IsDoubleTwist 2 (-4) sixOnePlat.toSphere :=
  ⟨sixOneOrientation, isDiagramOfSphere_sixOnePlat⟩

/-- The knot `Knot.sixOnePlat` is the knot `6_1`. -/
theorem isSixOne_sixOnePlat : IsSixOne sixOnePlat.toSphere :=
  Or.inl isDoubleTwist_sixOnePlat

/-- There is a knot of `ℝ³` parametrised by the closed curve
`t ↦ (cos 2t, c (8s - 1)(6s - 1)(4s - 1)(2s - 1) + s (1 + 332 s²),
-c (7s - 1)(5s - 1)(3s - 1) + s (114 - 156 s²))`, where `c = cos t` and `s = sin t`, and its
image in the 3-sphere is the knot `6_1`. -/
theorem exists_isSixOne_curve :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, L 0 t = !₂[Real.cos (2 * t),
        Real.cos t * ((8 * Real.sin t - 1) * (6 * Real.sin t - 1) * (4 * Real.sin t - 1) *
          (2 * Real.sin t - 1)) + Real.sin t * (1 + 332 * Real.sin t ^ 2),
        -Real.cos t * ((7 * Real.sin t - 1) * (5 * Real.sin t - 1) * (3 * Real.sin t - 1)) +
          Real.sin t * (114 - 156 * Real.sin t ^ 2)]) ∧
      IsSixOne L.toSphere :=
  ⟨sixOnePlat, fun _ => rfl, isSixOne_sixOnePlat⟩

/-- The mirror image of the knot `Knot.sixOnePlat` is the double twist knot `J(-2, 4)`. -/
theorem isDoubleTwist_mirror_sixOnePlat : IsDoubleTwist (-2) 4 sixOnePlat.mirror.toSphere :=
  isDoubleTwist_mirror mirror_diagrams.2 sixOnePlat isDoubleTwist_sixOnePlat

/-- The mirror image of the knot `Knot.sixOnePlat` is the knot `6_1`. -/
theorem isSixOne_mirror_sixOnePlat : IsSixOne sixOnePlat.mirror.toSphere :=
  Or.inr isDoubleTwist_mirror_sixOnePlat

/-- The knot `Knot.sixOnePlat` has crossing number at most six. -/
theorem crossingNumber_sixOnePlat_le : crossingNumber sixOnePlat ≤ 6 :=
  PD.PresentsSanity.crossingNumber_le_numCrossings _ _ _ isDiagramOf_sixOnePlat

/-! ### Knots that are not `5_2` or `6_1`

The value of the Jones polynomial at `t ^ (1 / 2) = 2` in `ℤ/101` is the same on all diagrams of
a knot.  It is `20` and `32` on the two diagrams of the knot `5_2`, `44` and `10` on the two
diagrams of the knot `6_1`, `57` on the diagrams of the figure-eight knot and `1` on those of the
unknot. -/

open LinkPoly TwistKnotJones in
/-- A knot `5_2` is not a knot `6_1`. -/
theorem not_isSixOne_of_isFiveTwo
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : IsFiveTwo K) :
    ¬ IsSixOne K := by
  have key : ∀ a b : ZMod 101, (a = 20 ∨ a = 32) → (b = 44 ∨ b = 10) → a ≠ b := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  have h5 : ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      (jonesAt two P o = 20 ∨ jonesAt two P o = 32) := by
    rcases h with ⟨o, ho⟩ | ⟨o, ho⟩
    · exact ⟨_, o, ho, Or.inl (jonesAt_twoBridge_two_three o)⟩
    · exact ⟨_, o, ho, Or.inr (jonesAt_twoBridge_neg_two_neg_three o)⟩
  obtain ⟨P, o, hP, hv⟩ := h5
  rintro (⟨o', ho'⟩ | ⟨o', ho'⟩)
  · exact key _ _ hv (Or.inl (jonesAt_twoBridge_two_four o'))
      (jonesAt_eq_of_isDiagramOfSphere two hP ho')
  · exact key _ _ hv (Or.inr (jonesAt_twoBridge_neg_two_neg_four o'))
      (jonesAt_eq_of_isDiagramOfSphere two hP ho')

open LinkPoly TwistKnotJones in
/-- The unknot, the circle `t ↦ (cos t, sin t, 0)`, is neither the knot `5_2` nor the
knot `6_1`. -/
theorem not_isFiveTwo_unknot
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t : ℝ, L 0 t = !₂[Real.cos t, Real.sin t, 0]) :
    ¬ IsFiveTwo L.toSphere ∧ ¬ IsSixOne L.toSphere := by
  have hLu : L = unknot := by
    refine Link.ext fun i t => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hL t
  subst hLu
  have key : ∀ a : ZMod 101, (a = 20 ∨ a = 32 ∨ a = 44 ∨ a = 10) → a ≠ 1 := by
    rintro a (rfl | rfl | rfl | rfl) <;> decide
  refine ⟨?_, ?_⟩
  · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
    · exact key _ (Or.inl (jonesAt_twoBridge_two_three o))
        (jonesAt_of_isDiagramOfSphere_unknot ho)
    · exact key _ (Or.inr (Or.inl (jonesAt_twoBridge_neg_two_neg_three o)))
        (jonesAt_of_isDiagramOfSphere_unknot ho)
  · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
    · exact key _ (Or.inr (Or.inr (Or.inl (jonesAt_twoBridge_two_four o))))
        (jonesAt_of_isDiagramOfSphere_unknot ho)
    · exact key _ (Or.inr (Or.inr (Or.inr (jonesAt_twoBridge_neg_two_neg_four o))))
        (jonesAt_of_isDiagramOfSphere_unknot ho)

open LinkPoly TwistKnotJones in
/-- The figure-eight knot `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is neither the
knot `5_2` nor the knot `6_1`. -/
theorem not_isFiveTwo_figureEight
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t : ℝ, L 0 t = !₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
      (2 + Real.cos (2 * t)) * Real.sin (3 * t), Real.sin (4 * t)]) :
    ¬ IsFiveTwo L.toSphere ∧ ¬ IsSixOne L.toSphere := by
  have key : ∀ a : ZMod 101, (a = 20 ∨ a = 32 ∨ a = 44 ∨ a = 10) → a ≠ 57 := by
    rintro a (rfl | rfl | rfl | rfl) <;> decide
  have h8 : ∀ {P : PD} {o : P.Orientation}, P.IsDiagramOfSphere o L.toSphere →
      jonesAt two P o = 57 := fun h => jonesAt_of_isDiagramOfSphere_figureEightCurve L hL h
  refine ⟨?_, ?_⟩
  · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
    · exact key _ (Or.inl (jonesAt_twoBridge_two_three o)) (h8 ho)
    · exact key _ (Or.inr (Or.inl (jonesAt_twoBridge_neg_two_neg_three o))) (h8 ho)
  · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
    · exact key _ (Or.inr (Or.inr (Or.inl (jonesAt_twoBridge_two_four o)))) (h8 ho)
    · exact key _ (Or.inr (Or.inr (Or.inr (jonesAt_twoBridge_neg_two_neg_four o)))) (h8 ho)

open LinkPoly TwistKnotJones in
/-- The sign in the notation matters: the double twist knot `J(2, 3)` of the signed notation,
whose two bands have the same handedness, is not the knot `5_2`, and its mirror image `J(-2, -3)`
is not the knot `5_2` either: on their diagrams the Jones polynomial takes the value of the
figure-eight knot. -/
theorem not_isFiveTwo_of_isDoubleTwist_two_three
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsDoubleTwist 2 3 K ∨ IsDoubleTwist (-2) (-3) K) : ¬ IsFiveTwo K := by
  have key : ∀ a b : ZMod 101, a = 57 → (b = 20 ∨ b = 32) → a ≠ b := by
    rintro a b rfl (rfl | rfl) <;> decide
  have h8 : ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ jonesAt two P o = 57 := by
    rcases h with ⟨o, ho⟩ | ⟨o, ho⟩
    · exact ⟨_, o, ho, jonesAt_twoBridge_two_neg_three o⟩
    · exact ⟨_, o, ho, jonesAt_twoBridge_neg_two_three o⟩
  obtain ⟨P, o, hP, hv⟩ := h8
  rintro (⟨o', ho'⟩ | ⟨o', ho'⟩)
  · exact key _ _ hv (Or.inl (jonesAt_twoBridge_two_three o'))
      (jonesAt_eq_of_isDiagramOfSphere two hP ho')
  · exact key _ _ hv (Or.inr (jonesAt_twoBridge_neg_two_neg_three o'))
      (jonesAt_eq_of_isDiagramOfSphere two hP ho')

open LinkPoly TwistKnotJones in
/-- The double twist knot `J(2, 4)` of the signed notation, whose two bands have the same
handedness, is not the knot `6_1`, and neither is its mirror image `J(-2, -4)`: on their diagrams
the Jones polynomial takes the values of the knot `5_2`. -/
theorem not_isSixOne_of_isDoubleTwist_two_four
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : IsDoubleTwist 2 4 K ∨ IsDoubleTwist (-2) (-4) K) : ¬ IsSixOne K := by
  have key : ∀ a b : ZMod 101, (a = 32 ∨ a = 20) → (b = 44 ∨ b = 10) → a ≠ b := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  have h5 : ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧
      (jonesAt two P o = 32 ∨ jonesAt two P o = 20) := by
    rcases h with ⟨o, ho⟩ | ⟨o, ho⟩
    · exact ⟨_, o, ho, Or.inl (jonesAt_twoBridge_two_neg_four o)⟩
    · exact ⟨_, o, ho, Or.inr (jonesAt_twoBridge_neg_two_four o)⟩
  obtain ⟨P, o, hP, hv⟩ := h5
  rintro (⟨o', ho'⟩ | ⟨o', ho'⟩)
  · exact key _ _ hv (Or.inl (jonesAt_twoBridge_two_four o'))
      (jonesAt_eq_of_isDiagramOfSphere two hP ho')
  · exact key _ _ hv (Or.inr (jonesAt_twoBridge_neg_two_neg_four o'))
      (jonesAt_eq_of_isDiagramOfSphere two hP ho')

open LinkPoly TwistKnotJones in
/-- The knot `5_2` and its mirror image are different knots, which the knot table lists under one
name: a knot `5_2` has exactly one of the two diagrams `J(2, -3)` and `J(-2, 3)`. -/
theorem isFiveTwo_iff_xor
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsFiveTwo K ↔ Xor (IsDoubleTwist 2 (-3) K) (IsDoubleTwist (-2) 3 K) := by
  have key : (20 : ZMod 101) ≠ 32 := by decide
  have hne : ¬ (IsDoubleTwist 2 (-3) K ∧ IsDoubleTwist (-2) 3 K) := by
    rintro ⟨⟨o, ho⟩, ⟨o', ho'⟩⟩
    have h := jonesAt_eq_of_isDiagramOfSphere two ho ho'
    rw [show jonesAt two (doubleTwistDiagram 2 (-3)) o = 20 from jonesAt_twoBridge_two_three o,
      show jonesAt two (doubleTwistDiagram (-2) 3) o' = 32 from
        jonesAt_twoBridge_neg_two_neg_three o'] at h
    exact key h
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, fun h' => hne ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, fun h' => hne ⟨h', h⟩⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h

open LinkPoly TwistKnotJones in
/-- The knot `6_1` and its mirror image are different knots: a knot `6_1` has exactly one of the
two diagrams `J(2, -4)` and `J(-2, 4)`. -/
theorem isSixOne_iff_xor
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSixOne K ↔ Xor (IsDoubleTwist 2 (-4) K) (IsDoubleTwist (-2) 4 K) := by
  have key : (44 : ZMod 101) ≠ 10 := by decide
  have hne : ¬ (IsDoubleTwist 2 (-4) K ∧ IsDoubleTwist (-2) 4 K) := by
    rintro ⟨⟨o, ho⟩, ⟨o', ho'⟩⟩
    have h := jonesAt_eq_of_isDiagramOfSphere two ho ho'
    rw [show jonesAt two (doubleTwistDiagram 2 (-4)) o = 44 from jonesAt_twoBridge_two_four o,
      show jonesAt two (doubleTwistDiagram (-2) 4) o' = 10 from
        jonesAt_twoBridge_neg_two_neg_four o'] at h
    exact key h
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, fun h' => hne ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, fun h' => hne ⟨h', h⟩⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h

open LinkPoly TwistKnotJones in
/-- The knot table lists a knot and its mirror image under one name, and for the knot `5_2` these
are two different knots: the knot of `ℝ³` with the parametrization below and its mirror image are
both the knot `5_2`, and they are not isotopic in the 3-sphere. -/
theorem exists_isFiveTwo_curve_mirror :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, L 0 t = !₂[Real.cos (2 * t),
        Real.cos t * ((6 * Real.sin t - 1) * (3 * Real.sin t - 1) * (2 * Real.sin t - 1)) -
          Real.sin t * (4 + 30 * Real.sin t ^ 2),
        -2 * Real.cos t * ((4 * Real.sin t - 1) * (5 * Real.sin t - 2)) -
          Real.sin t * (95 - 140 * Real.sin t ^ 2)]) ∧
      IsFiveTwo L.toSphere ∧ IsFiveTwo L.mirror.toSphere ∧
      ¬ L.toSphere.IsotopicB L.mirror.toSphere := by
  refine ⟨fiveTwoPlat, fun _ => rfl, isFiveTwo_fiveTwoPlat, isFiveTwo_mirror_fiveTwoPlat,
    fun hiso => ?_⟩
  have key : (20 : ZMod 101) ≠ 32 := by decide
  have h := jonesAt_of_isDiagramOfSphere_mirror_fiveTwoPlat
    (isDiagramOfSphere_fiveTwoPlat.of_isotopic hiso)
  rw [jonesAt_twoBridge_two_three] at h
  exact key h

open LinkPoly TwistKnotJones in
/-- The knot `6_1` and its mirror image are different knots under one name: the knot of `ℝ³` with
the parametrization below and its mirror image are both the knot `6_1`, and they are not isotopic
in the 3-sphere. -/
theorem exists_isSixOne_curve_mirror :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t : ℝ, L 0 t = !₂[Real.cos (2 * t),
        Real.cos t * ((8 * Real.sin t - 1) * (6 * Real.sin t - 1) * (4 * Real.sin t - 1) *
          (2 * Real.sin t - 1)) + Real.sin t * (1 + 332 * Real.sin t ^ 2),
        -Real.cos t * ((7 * Real.sin t - 1) * (5 * Real.sin t - 1) * (3 * Real.sin t - 1)) +
          Real.sin t * (114 - 156 * Real.sin t ^ 2)]) ∧
      IsSixOne L.toSphere ∧ IsSixOne L.mirror.toSphere ∧
      ¬ L.toSphere.IsotopicB L.mirror.toSphere := by
  refine ⟨sixOnePlat, fun _ => rfl, isSixOne_sixOnePlat, isSixOne_mirror_sixOnePlat,
    fun hiso => ?_⟩
  have key : (44 : ZMod 101) ≠ 10 := by decide
  have h := jonesAt_of_isDiagramOfSphere_mirror_sixOnePlat
    (isDiagramOfSphere_sixOnePlat.of_isotopic hiso)
  rw [jonesAt_twoBridge_two_four] at h
  exact key h

end Knot.SmallTwistKnotsSanity
