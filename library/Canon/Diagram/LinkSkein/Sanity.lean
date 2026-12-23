/-
Tests for skein triples of oriented links.
-/
import Canon.Diagram.LinkSkein
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Witnesses.SkeinTriples
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.HopfSkeinTriple
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.ResolveInduced
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.SmoothingPresents
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.DescendingTrefoil
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.SmoothingComponents

namespace Diagram

namespace LinkSkeinSanity

open scoped Manifold

open Knot

/-! ### An example: the kink -/

/-- `Diagram.IsLinkSkeinTriple` holds for the trivial links with `n + 1`, `n + 1` and `n + 2`
components: a curl in one circle has a positive crossing, the changed crossing gives the same
link, and the smoothing splits off a circle. -/
theorem isLinkSkeinTriple_unlink (n : ℕ) :
    IsLinkSkeinTriple (unlink (n + 1)).toSphere (unlink (n + 1)).toSphere
      (unlink (n + 2)).toSphere :=
  exists_isSkeinTriple_unlink n

/-- The trivial link with one component is the unknot. -/
theorem unlink_one : unlink 1 = unknot := by
  refine Link.ext fun i t => ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  show unlinkCurve ((0 : Fin 1) : ℕ) t = unknotCurve t
  rw [Fin.val_zero, unlinkCurve_zero]

/-- `Diagram.IsLinkSkeinTriple` holds for the unknot, the unknot and the trivial link with two
components: the skein triple of the one-crossing diagram of the unknot. -/
theorem isLinkSkeinTriple_unknot :
    IsLinkSkeinTriple unknot.toSphere unknot.toSphere (unlink 2).toSphere := by
  have h := isLinkSkeinTriple_unlink 0
  rwa [zero_add, unlink_one] at h

/-! ### Invariance -/

/-- A diagram of a link in the 3-sphere is a diagram of every equivalent oriented link. -/
theorem isDiagramOfSphere_of_equivalent {k : ℕ} {P : PD} {o : P.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hK : K.Equivalent K') : P.IsDiagramOfSphere o K' :=
  h.of_equivalent hK

/-- `Diagram.IsLinkSkeinTriple` depends only on the classes of the three oriented links: each of
them may be replaced by an equivalent link. -/
theorem isLinkSkeinTriple_of_equivalent {n m : ℕ}
    {Lp Lp' Lm Lm' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L0 L0' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkSkeinTriple Lp Lm L0) (hp : Lp.Equivalent Lp') (hm : Lm.Equivalent Lm')
    (h0 : L0.Equivalent L0') : IsLinkSkeinTriple Lp' Lm' L0' := by
  obtain ⟨P, M, Z, hT, h1, h2, h3⟩ := h
  exact ⟨P, M, Z, hT, isDiagramOfSphere_of_equivalent h1 hp,
    isDiagramOfSphere_of_equivalent h2 hm, isDiagramOfSphere_of_equivalent h3 h0⟩

/-- `Diagram.IsLinkSkeinTriple` does not see the numbering of the components. -/
theorem isLinkSkeinTriple_reindex {n m : ℕ}
    {Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkSkeinTriple Lp Lm L0) (σ τ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)) :
    IsLinkSkeinTriple (Lp.reindex σ) (Lm.reindex τ) (L0.reindex ρ) :=
  isLinkSkeinTriple_of_equivalent h (Link.equivalent_reindex Lp σ) (Link.equivalent_reindex Lm τ)
    (Link.equivalent_reindex L0 ρ)

/-! ### Every crossing of a diagram is the crossing of a skein triple -/

/-- A positive crossing `c` of a diagram of a link `K` with at least one component is the crossing
of a skein triple whose first link is `K`: `Diagram.IsLinkSkeinTriple K K₋ K₀` holds for a link
`K₋` of which the diagram with `c` changed is a diagram and a link `K₀` of which the diagram with
`c` smoothed along the orientation is a diagram. -/
theorem exists_isLinkSkeinTriple_of_sign_eq_one {n : ℕ} {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (h : P.IsDiagramOfSphere o K) (c : P.Crossing) (hc : P.sign o c = 1) :
    ∃ (m : ℕ) (Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsLinkSkeinTriple K Km K0 ∧
        (P.crossingChange c).IsDiagramOfSphere (o.crossingChange c) Km ∧
        ∃ o' : (P.resolve c (P.orientedState o c)).Orientation,
          (P.resolve c (P.orientedState o c)).IsDiagramOfSphere o' K0 := by
  obtain ⟨L, hL, D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨D', -, -, hm'⟩ := hm.exists_crossingChange c
  obtain ⟨L', hL'⟩ := D'.exists_isDiagramOf
  obtain ⟨oz, hoz⟩ := P.exists_isInduced o c
  obtain ⟨m, Dz, hmz⟩ := hm.exists_presents_resolve c oz hoz
  obtain ⟨Lz, hLz⟩ := Dz.exists_isDiagramOf
  have h2 : (P.crossingChange c).IsDiagramOfSphere (o.crossingChange c) L'.toSphere :=
    ⟨L', Link.IsotopicB.refl _, D', ⟨comp, par, hm'⟩, hL'⟩
  have h3 : (P.resolve c (P.orientedState o c)).IsDiagramOfSphere oz Lz.toSphere :=
    ⟨Lz, Link.IsotopicB.refl _, Dz, hmz, hLz⟩
  exact ⟨m, L'.toSphere, Lz.toSphere,
    ⟨⟨P, o⟩, ⟨_, _⟩, ⟨_, oz⟩, P.isSkeinTriple_of_pos o c _ hc rfl oz hoz,
      ⟨L, hL, D, ⟨comp, par, hm⟩, hD⟩, h2, h3⟩, h2, oz, h3⟩

/-- A negative crossing `c` of a diagram of a link `K` with at least one component is the crossing
of a skein triple whose second link is `K`: `Diagram.IsLinkSkeinTriple K₊ K K₀` holds for a link
`K₊` of which the diagram with `c` changed is a diagram and a link `K₀` of which that diagram
with `c` smoothed along the orientation is a diagram. -/
theorem exists_isLinkSkeinTriple_of_sign_eq_neg_one {n : ℕ} {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (h : P.IsDiagramOfSphere o K) (c : P.Crossing) (hc : P.sign o c = -1) :
    ∃ (m : ℕ) (Kp : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsLinkSkeinTriple Kp K K0 ∧
        (P.crossingChange c).IsDiagramOfSphere (o.crossingChange c) Kp ∧
        ∃ o' : ((P.crossingChange c).resolve c
            ((P.crossingChange c).orientedState (o.crossingChange c) c)).Orientation,
          ((P.crossingChange c).resolve c
            ((P.crossingChange c).orientedState (o.crossingChange c) c)).IsDiagramOfSphere o'
              K0 := by
  obtain ⟨L, hL, D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨D', -, -, hm'⟩ := hm.exists_crossingChange c
  obtain ⟨L', hL'⟩ := D'.exists_isDiagramOf
  obtain ⟨oz, hoz⟩ := (P.crossingChange c).exists_isInduced (o.crossingChange c) c
  obtain ⟨m, Dz, hmz⟩ := hm'.exists_presents_resolve c oz hoz
  obtain ⟨Lz, hLz⟩ := Dz.exists_isDiagramOf
  have h2 : (P.crossingChange c).IsDiagramOfSphere (o.crossingChange c) L'.toSphere :=
    ⟨L', Link.IsotopicB.refl _, D', ⟨comp, par, hm'⟩, hL'⟩
  have h3 : ((P.crossingChange c).resolve c
      ((P.crossingChange c).orientedState (o.crossingChange c) c)).IsDiagramOfSphere oz
        Lz.toSphere :=
    ⟨Lz, Link.IsotopicB.refl _, Dz, hmz, hLz⟩
  exact ⟨m, L'.toSphere, Lz.toSphere,
    ⟨⟨_, _⟩, ⟨P, o⟩, ⟨_, oz⟩, P.isSkeinTriple_of_neg o c _ hc rfl oz hoz, h2,
      ⟨L, hL, D, ⟨comp, par, hm⟩, hD⟩, h3⟩, h2, oz, h3⟩

/-- The left-handed trefoil is the second link of a skein triple, `Diagram.IsLinkSkeinTriple K₊
leftTrefoil K₀`: its standard diagram has three negative crossings; the first link `K₊` is a knot
with the diagram in which one of them is changed, and the third link `K₀` has two components and
the diagram with two crossings obtained by smoothing it. -/
theorem exists_isLinkSkeinTriple_leftTrefoil :
    ∃ (Kp : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      IsLinkSkeinTriple Kp leftTrefoil.toSphere K0 ∧
        (Example.trefoilLeft.crossingChange (0 : Fin 3)).IsDiagramOfSphere
          (Example.trefoilLeftOrientation.crossingChange (0 : Fin 3)) Kp := by
  obtain ⟨m, Kp, K0, hT, hp, o', h0⟩ := exists_isLinkSkeinTriple_of_sign_eq_neg_one
    PD.PresentsSanity.isDiagramOfSphere_leftTrefoil (0 : Fin 3) (by decide)
  have h1 := h0.numComponents_eq
  have h2 : ((Example.trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3)
      ((Example.trefoilLeft.crossingChange (0 : Fin 3)).orientedState
        (Example.trefoilLeftOrientation.crossingChange (0 : Fin 3)) (0 : Fin 3))).numComponentsB =
      2 := by decide
  have hm : m = 1 := by omega
  subst hm
  exact ⟨Kp, K0, hT, hp⟩

/-! ### Named triples: the trefoils, the unknot and the Hopf links -/

/-- A relabelling of a diagram of a link of the 3-sphere that carries the directions of the darts
is a diagram of the same link. -/
theorem isDiagramOfSphere_of_isoCarrying {k : ℕ} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hi : PD.IsoCarrying P P' o.out o'.out) :
    P'.IsDiagramOfSphere o' K := by
  obtain ⟨L, hK, D, hp, hD⟩ := h
  obtain ⟨e, r, hvia, hout⟩ := hi.exists_isIsoVia
  obtain ⟨comp, par, hm⟩ := hvia.presents hp
  refine ⟨L, hK, D, ⟨comp, par, ?_⟩, hD⟩
  unfold PD.IsMarking at hm ⊢
  rw [hout]
  exact hm

/-- `Diagram.IsLinkSkeinTriple` holds for the right-handed trefoil, the unknot and the mirror
image of the Hopf link, whose linking number is `1`: the standard diagram of the right-handed
trefoil has three positive crossings; changing one of them gives a diagram of the unknot, and
smoothing it along the orientation gives the diagram with two positive crossings of two linked
circles. -/
theorem isLinkSkeinTriple_rightTrefoil :
    IsLinkSkeinTriple rightTrefoil.toSphere unknot.toSphere hopfLink.mirror.toSphere := by
  refine ⟨_, _, _, Example.isSkeinTriple_trefoilRight,
    PD.PresentsSanity.isDiagramOfSphere_rightTrefoil, ?_, ?_⟩
  · exact isDiagramOfSphere_of_isoCarrying Example.isDiagramOfSphere_descendingCode_unknot
      ⟨by decide, Equiv.refl _, fun _ => 0, by decide, by decide, by decide⟩
  · refine isDiagramOfSphere_of_isoCarrying PD.isDiagramOf_hopfCode_hopfLink.mirror.toSphere
      (PD.IsoCarrying.trans ?_ Example.isoCarrying_trefoilRightSmoothed.symm)
    exact ⟨by decide, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2),
      fun c : Fin 2 => if c = 0 then (1 : ZMod 4) else 3, by decide, by decide, by decide⟩

/-- `Diagram.IsLinkSkeinTriple` holds for the unknot, the left-handed trefoil and the Hopf link,
whose linking number is `-1`: the standard diagram of the left-handed trefoil has three negative
crossings, so the trefoil is the second link; changing one crossing gives a diagram of the
unknot, in which this crossing is positive, and smoothing it along the orientation gives the
diagram with two negative crossings of two linked circles. -/
theorem isLinkSkeinTriple_leftTrefoil :
    IsLinkSkeinTriple unknot.toSphere leftTrefoil.toSphere hopfLink.toSphere := by
  refine ⟨_, _, _, Example.isSkeinTriple_trefoilLeft, ?_,
    PD.PresentsSanity.isDiagramOfSphere_leftTrefoil,
    isDiagramOfSphere_of_isoCarrying PD.PresentsSanity.isDiagramOfSphere_hopfLink.1
      Example.isoCarrying_trefoilLeftSmoothed.symm⟩
  have h := Example.isDiagramOf_descendingCode_unknot.mirror
  rw [mirror_unknot_eq] at h
  exact isDiagramOfSphere_of_isoCarrying h.toSphere
    ⟨by decide, Equiv.refl _, fun _ => 0, by decide, by decide, by decide⟩

/-- The first two links of a skein triple can be different links, and which of them comes first
is part of `Diagram.IsLinkSkeinTriple`: in the triple of the right-handed trefoil, the unknot and
the mirror image of the Hopf link the first link is knotted and the second is not, and in the
triple of the unknot, the left-handed trefoil and the Hopf link it is the second link that is
knotted. -/
theorem isLinkSkeinTriple_trefoil_and_not_equivalent :
    (IsLinkSkeinTriple rightTrefoil.toSphere unknot.toSphere hopfLink.mirror.toSphere ∧
        ¬ rightTrefoil.toSphere.Equivalent unknot.toSphere) ∧
      IsLinkSkeinTriple unknot.toSphere leftTrefoil.toSphere hopfLink.toSphere ∧
        ¬ unknot.toSphere.Equivalent leftTrefoil.toSphere := by
  refine ⟨⟨isLinkSkeinTriple_rightTrefoil, fun h => ?_⟩, isLinkSkeinTriple_leftTrefoil,
    fun h => ?_⟩
  · exact not_isotopic_rightTrefoil_unknot
      (Link.equivalent_iff_isotopic.1 (Link.equivalent_toSphere_iff.1 h))
  · exact not_isotopic_leftTrefoil_unknot
      (Link.equivalent_iff_isotopic.1 (Link.equivalent_toSphere_iff.1 h)).symm

/-! ### The Jones polynomial: the order of the links and the third link -/

/-- The skein relation of the Jones polynomial on `Diagram.IsLinkSkeinTriple`: for diagrams of
the three links of a skein triple, the values `V₊`, `V₋`, `V₀` of the Jones state sum at a unit
`x` of a commutative ring, which stands for `t ^ (1 / 2)`, satisfy
`x⁻² V₊ - x² V₋ = (x - x⁻¹) V₀`. -/
theorem jonesAt_of_isLinkSkeinTriple {R : Type*} [CommRing R] (x : Rˣ) {n m : ℕ}
    {Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkSkeinTriple Lp Lm L0) {Dp Dm D0 : PD} {op : Dp.Orientation} {om : Dm.Orientation}
    {oz : D0.Orientation} (hp : Dp.IsDiagramOfSphere op Lp) (hm : Dm.IsDiagramOfSphere om Lm)
    (h0 : D0.IsDiagramOfSphere oz L0) :
    ((x⁻¹ : Rˣ) : R) ^ 2 * LinkPoly.jonesAt x Dp op - (x : R) ^ 2 * LinkPoly.jonesAt x Dm om =
      ((x : R) - ((x⁻¹ : Rˣ) : R)) * LinkPoly.jonesAt x D0 oz := by
  obtain ⟨P, M, Z, hT, hP, hM, hZ⟩ := h
  rw [LinkPoly.jonesAt_eq_of_isDiagramOfSphere x hp hP,
    LinkPoly.jonesAt_eq_of_isDiagramOfSphere x hm hM,
    LinkPoly.jonesAt_eq_of_isDiagramOfSphere x h0 hZ]
  exact LinkPoly.jonesAt_skein x hT

/-- `Diagram.IsLinkSkeinTriple` fails for the unknot, the right-handed trefoil and the mirror
image of the Hopf link: the first two links of the skein triple of the right-handed trefoil
cannot be exchanged.  The values of the Jones polynomial at `t ^ (1 / 2) = 2` in `ℤ/101`, which
are `1`, `14` and `67` on these links, do not satisfy the skein relation in this order. -/
theorem not_isLinkSkeinTriple_unknot_rightTrefoil :
    ¬ IsLinkSkeinTriple unknot.toSphere rightTrefoil.toSphere hopfLink.mirror.toSphere := by
  intro h
  have h1 := jonesAt_of_isLinkSkeinTriple TwistKnotJones.two h
    Example.isDiagramOfSphere_descendingCode_unknot
    PD.isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere
    PD.isDiagramOf_hopfCode_hopfLink.mirror.toSphere
  rw [TwistKnotJones.jonesAt_of_isDiagramOfSphere_unknot
    Example.isDiagramOfSphere_descendingCode_unknot] at h1
  revert h1
  decide

/-- `Diagram.IsLinkSkeinTriple` fails for the right-handed trefoil, the unknot and the Hopf link
with linking number `-1`: the third link of the skein triple of the right-handed trefoil and the
unknot is the Hopf link with linking number `1`, not its mirror image. -/
theorem not_isLinkSkeinTriple_rightTrefoil_hopfLink :
    ¬ IsLinkSkeinTriple rightTrefoil.toSphere unknot.toSphere hopfLink.toSphere := by
  intro h
  have h1 := jonesAt_of_isLinkSkeinTriple TwistKnotJones.two h
    PD.isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere
    Example.isDiagramOfSphere_descendingCode_unknot
    PD.isDiagramOf_hopfCode_hopfLink.toSphere
  rw [TwistKnotJones.jonesAt_of_isDiagramOfSphere_unknot
    Example.isDiagramOfSphere_descendingCode_unknot] at h1
  revert h1
  decide

/-! ### Triples that are not skein triples -/

/-- A code that is a diagram of the empty link has no crossing. -/
theorem isEmpty_crossing_of_isDiagramOfSphere {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    (h : P.IsDiagramOfSphere o K) : IsEmpty P.Crossing := by
  obtain ⟨L, -, D, ⟨comp, -, -⟩, -⟩ := h
  exact ⟨fun c => (comp (c, 0)).elim0⟩

/-- `Diagram.IsLinkSkeinTriple` fails when the first link is empty: the first link of a skein
triple has a diagram with a crossing. -/
theorem not_isLinkSkeinTriple_empty {m : ℕ}
    (Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsLinkSkeinTriple Lp Lm L0 := by
  rintro ⟨P, M, Z, ⟨c, -⟩, h1, -, -⟩
  exact (isEmpty_crossing_of_isDiagramOfSphere h1).false c

/-! ### Linking numbers: which of the two links is `L₊` -/

/-- In `Diagram.IsLinkSkeinTriple` the first link has the total linking number of the second link
or one more: the crossing is positive in the first link, and it counts in the linking number when
its two strands lie on different components. -/
theorem totalLinkingNumber_sub_of_isLinkSkeinTriple {n m : ℕ}
    {Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkSkeinTriple Lp.toSphere Lm.toSphere K0) :
    Lp.totalLinkingNumber - Lm.totalLinkingNumber = 0 ∨
      Lp.totalLinkingNumber - Lm.totalLinkingNumber = 1 := by
  obtain ⟨P, M, Z, hT, h1, h2, -⟩ := h
  exact hT.totalLinkingNumber_sub (PD.isDiagramOfSphere_toSphere_iff.1 h1)
    (PD.isDiagramOfSphere_toSphere_iff.1 h2)

/-- The total linking number of the trivial link with two components is `0`. -/
theorem totalLinkingNumber_unlink_two : (unlink 2).totalLinkingNumber = 0 := by
  simp [Link.totalLinkingNumber, Link.linkingNumber_unlink]

/-- The total linking number of the Hopf link `Knot.hopfLink` is `-1`. -/
theorem totalLinkingNumber_hopfLink : hopfLink.totalLinkingNumber = -1 := by
  have h : hopfLink.linkingNumber 0 1 = -1 := Link.linkingNumber_hopfLink (by decide)
  simp [Link.totalLinkingNumber, Fin.sum_univ_two, h]

/-- The total linking number of the mirror image of the Hopf link is `1`. -/
theorem totalLinkingNumber_mirror_hopfLink : hopfLink.mirror.totalLinkingNumber = 1 := by
  have h : hopfLink.mirror.linkingNumber 0 1 = 1 := Link.linkingNumber_mirror_hopfLink (by decide)
  simp [Link.totalLinkingNumber, Fin.sum_univ_two, h]

/-- `Diagram.IsLinkSkeinTriple` fails when the first link is the Hopf link with linking number
`-1` and the second the trivial link with two components: changing a positive crossing never
raises the linking number.  (With the two links exchanged the linking numbers are those of a
skein triple.) -/
theorem not_isLinkSkeinTriple_hopfLink_unlink {m : ℕ}
    (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsLinkSkeinTriple hopfLink.toSphere (unlink 2).toSphere K0 := by
  intro h
  have h1 := totalLinkingNumber_sub_of_isLinkSkeinTriple h
  rw [totalLinkingNumber_hopfLink, totalLinkingNumber_unlink_two] at h1
  omega

/-- `Diagram.IsLinkSkeinTriple` fails when the first link is the trivial link with two components
and the second the mirror image of the Hopf link, which has linking number `1`. -/
theorem not_isLinkSkeinTriple_unlink_mirror_hopfLink {m : ℕ}
    (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsLinkSkeinTriple (unlink 2).toSphere hopfLink.mirror.toSphere K0 := by
  intro h
  have h1 := totalLinkingNumber_sub_of_isLinkSkeinTriple h
  rw [totalLinkingNumber_mirror_hopfLink, totalLinkingNumber_unlink_two] at h1
  omega

/-! ### The third link is tied to the smoothing -/

/-- In a skein triple whose first link is a knot the third link has two components: the
smoothing that respects the orientation splits the knot in two. -/
theorem eq_two_of_isLinkSkeinTriple_knot {m : ℕ}
    {Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkSkeinTriple Lp Lm L0) : m = 2 := by
  obtain ⟨P, M, Z, ⟨c, -, rfl, o', -, rfl⟩, h1, -, h3⟩ := h
  have e1 : P.1.numComponentsB = 1 := h1.numComponents_eq
  have e3 := h3.numComponents_eq
  have hsub : Subsingleton P.1.Component := by
    rw [← Fintype.card_le_one_iff_subsingleton, PD.card_component, e1]
  have e := LinkPoly.Descent.numComponents_resolve_orientedState_of_componentOf_eq P.2
    (c := c) (Subsingleton.elim _ _)
  dsimp only at e3
  omega

/-- `Diagram.IsLinkSkeinTriple` fails for the unknot taken three times: the third link of a
triple that starts with a knot has two components. -/
theorem not_isLinkSkeinTriple_unknot_unknot_unknot :
    ¬ IsLinkSkeinTriple unknot.toSphere unknot.toSphere unknot.toSphere := fun h => by
  have := eq_two_of_isLinkSkeinTriple_knot h
  omega

/-! ### Skein triples of three different links: Hopf link, trivial link, unknot -/

/-- `Diagram.IsLinkSkeinTriple` holds for the mirror image of the Hopf link `Knot.hopfLink`, the
trivial link with two components and the unknot: the two round circles of the Hopf link with
linking number `1` cross at two positive crossings; changing one of them lifts one circle off the
other, and smoothing it joins the two circles into one closed curve with a curl.  With the first
two links exchanged it fails (`not_isLinkSkeinTriple_unlink_mirror_hopfLink`). -/
theorem isLinkSkeinTriple_mirror_hopfLink_unlink :
    IsLinkSkeinTriple hopfLink.mirror.toSphere (unlink 2).toSphere unknot.toSphere :=
  exists_isSkeinTriple_mirror_hopfLink_unlink

/-- The first two links of the skein triple `isLinkSkeinTriple_mirror_hopfLink_unlink` are
different oriented links: the mirror image of the Hopf link `Knot.hopfLink` has linking number
`1` and the trivial link `0`. -/
theorem not_equivalent_mirror_hopfLink_unlink :
    ¬ hopfLink.mirror.toSphere.Equivalent (unlink 2).toSphere := by
  rw [Link.equivalent_toSphere_iff]
  intro h
  obtain ⟨σ, hσ⟩ := h.exists_perm_linkingNumber_eq
  have h1 := hσ 0 1
  rw [Link.linkingNumber_unlink, Link.linkingNumber_mirror_hopfLink (σ.injective.ne (by decide))]
    at h1
  omega

/-- `Diagram.IsLinkSkeinTriple` holds for the trivial link with two components, the Hopf link
`Knot.hopfLink` and the unknot: the two round circles of the Hopf link with linking number `-1`
cross at two negative crossings, so here the Hopf link is the second link of the triple and the
trivial link, in which one of the crossings is changed, the first.  With the first two links
exchanged it fails (`not_isLinkSkeinTriple_hopfLink_unlink`). -/
theorem isLinkSkeinTriple_unlink_hopfLink :
    IsLinkSkeinTriple (unlink 2).toSphere hopfLink.toSphere unknot.toSphere :=
  exists_isSkeinTriple_unlink_hopfLink

/-- The first two links of the skein triple `isLinkSkeinTriple_unlink_hopfLink` are different
oriented links: the Hopf link `Knot.hopfLink` has linking number `-1` and the trivial link `0`. -/
theorem not_equivalent_unlink_hopfLink :
    ¬ (unlink 2).toSphere.Equivalent hopfLink.toSphere := by
  rw [Link.equivalent_toSphere_iff]
  intro h
  obtain ⟨σ, hσ⟩ := h.exists_perm_linkingNumber_eq
  have h1 := hσ 0 1
  rw [Link.linkingNumber_unlink, Link.linkingNumber_hopfLink (by decide)] at h1
  omega

/-- The first two links of a skein triple can be different links, and which of them comes first
is part of `Diagram.IsLinkSkeinTriple`: in the triple of the mirror image of the Hopf link, the
trivial link with two components and the unknot the linked circles come first, and in the triple
of the trivial link, the Hopf link `Knot.hopfLink` and the unknot they come second; in both the
first link is not equivalent to the second. -/
theorem isLinkSkeinTriple_hopfLink_and_not_equivalent :
    (IsLinkSkeinTriple hopfLink.mirror.toSphere (unlink 2).toSphere unknot.toSphere ∧
        ¬ hopfLink.mirror.toSphere.Equivalent (unlink 2).toSphere) ∧
      IsLinkSkeinTriple (unlink 2).toSphere hopfLink.toSphere unknot.toSphere ∧
        ¬ (unlink 2).toSphere.Equivalent hopfLink.toSphere :=
  ⟨⟨isLinkSkeinTriple_mirror_hopfLink_unlink, not_equivalent_mirror_hopfLink_unlink⟩,
    isLinkSkeinTriple_unlink_hopfLink, not_equivalent_unlink_hopfLink⟩

end LinkSkeinSanity

end Diagram
