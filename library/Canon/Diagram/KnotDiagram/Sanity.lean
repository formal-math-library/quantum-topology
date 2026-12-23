/-
Tests for knot diagrams.
-/
import Canon.Diagram.KnotDiagram
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.CrossingMeasure.Sanity
import Canon.Diagram.KnotImage.Sanity
import Canon.Diagram.Polygonal.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Reidemeister.Sanity
import Canon.Diagram.Unknotted.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.PolygonExamples
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.Diagram.Realization.Main

/-!
# Tests for `Diagram.PD.IsKnotDiagram`

* Examples: the trivial knot diagram, the diagrams of the unknot with one and with two crossings,
  the standard diagrams of the two trefoils, of the figure-eight knot and of the knot `8₁₉`.
* Non-examples: the empty diagram; two or more loops; the standard diagrams of the Hopf link and
  of the Whitehead link, which are drawn in one piece but have two components; two disjoint
  curls; the trefoil diagram with a loop beside it.
* The arcs of every code pair the ends as on a sphere, so the knot diagrams are the codes with
  one component.
* Among the diagrams without crossings, only the single loop is a knot diagram.  A knot diagram
  with one crossing is a relabelling of one of the two curls.
* On a knot diagram the crossing measure is the number of crossings, and a link diagram of
  crossing measure zero is a knot diagram.
* A knot diagram is drawn in one piece, it has no loop beside its crossings, and it can be
  directed in exactly two ways.
* Relabellings, mirror images and crossing changes of knot diagrams are knot diagrams.
* The link diagram of a polygonal link, and the plane diagram of a smooth link, is a knot diagram
  exactly when the link is a knot.  Every unknotted diagram is a knot diagram.
* The knot diagrams are exactly the link diagrams of the closed polygons in space: every knot
  diagram is drawn by some polygonal knot.
* A diagram of a knot that is given by its image in the 3-sphere
  (`Diagram.PD.IsDiagramOfKnot`) is a knot diagram; the trivial knot diagram is a diagram of
  exactly the unknots.
* Not every knot diagram is unknotted: the standard diagrams of the trefoils and of the
  figure-eight knot are not.
* A knot diagram other than the trivial one has positive crossing measure.
* All knots with the trivial knot diagram are ambient isotopic to each other.
* Codes related by Reidemeister moves are knot diagrams together; in particular a code that the
  moves convert to the trivial knot diagram is a knot diagram.
-/

namespace Diagram

namespace PD

open Example

open scoped Manifold

/-! ### Examples -/

/-- The trivial knot diagram, a single loop without crossings, is a knot diagram. -/
theorem isKnotDiagram_unknot : unknot.IsKnotDiagram := by decide

/-- The diagram of the unknot with one positive crossing is a knot diagram. -/
theorem isKnotDiagram_kink : kink.IsKnotDiagram := by decide

/-- The diagram of the unknot with one negative crossing is a knot diagram. -/
theorem isKnotDiagram_kinkNeg : kinkNeg.IsKnotDiagram := by decide

/-- The diagram of the unknot with two crossings is a knot diagram. -/
theorem isKnotDiagram_twoCrossingUnknot : twoCrossingUnknot.IsKnotDiagram := by decide

/-- The standard diagram of the left-handed trefoil is a knot diagram. -/
theorem isKnotDiagram_trefoilLeft : trefoilLeft.IsKnotDiagram := by decide

/-- The standard diagram of the right-handed trefoil is a knot diagram. -/
theorem isKnotDiagram_trefoilRight : trefoilRight.IsKnotDiagram := by decide

/-- The standard diagram of the figure-eight knot is a knot diagram. -/
theorem isKnotDiagram_figureEight : figureEight.IsKnotDiagram := by decide

/-- The standard diagram of the knot `8₁₉` is a knot diagram. -/
theorem isKnotDiagram_knot819 : knot819.IsKnotDiagram := by decide

/-! ### Non-examples -/

/-- The empty diagram has no component: it is not a knot diagram. -/
theorem not_isKnotDiagram_empty : ¬ Example.empty.IsKnotDiagram := by decide

/-- Two disjoint loops are not a knot diagram. -/
theorem not_isKnotDiagram_twoLoops : ¬ (unlink 2).IsKnotDiagram := by decide

/-- The standard diagram of the Hopf link is drawn in one piece, but the link has two
components: it is not a knot diagram. -/
theorem not_isKnotDiagram_hopf : ¬ hopf.IsKnotDiagram := by decide

/-- The standard diagram of the Whitehead link is not a knot diagram. -/
theorem not_isKnotDiagram_whitehead : ¬ whitehead.IsKnotDiagram := by decide

/-- Two disjoint curls are not a knot diagram. -/
theorem not_isKnotDiagram_twoCurls : ¬ twoCurlsDiagram.IsKnotDiagram := by decide

/-- The trefoil diagram with a loop beside it is not a knot diagram. -/
theorem not_isKnotDiagram_trefoilWithLoop : ¬ trefoilWithLoopDiagram.IsKnotDiagram := by decide

/-! ### One component -/

/-- Every code is a link diagram in the plane: its arcs pair the ends as on a sphere.  So a code
is a knot diagram exactly when the link that it draws has one component. -/
theorem isKnotDiagram_iff (D : PD) : D.IsKnotDiagram ↔ D.numComponentsB = 1 :=
  ⟨fun h => h.2, fun h => ⟨D.planar.out, h⟩⟩

/-! ### Diagrams with few crossings -/

/-- Disjoint loops form a knot diagram exactly when there is one loop. -/
theorem isKnotDiagram_unlink_iff (k : ℕ) : (unlink k).IsKnotDiagram ↔ k = 1 := by
  have h2 : (unlink k).numComponentsB = k := by
    have h : numCycles ((unlink k).oppPerm * (unlink k).edgePerm) = 0 := rfl
    show numCycles ((unlink k).oppPerm * (unlink k).edgePerm) / 2 + k = k
    rw [h, Nat.zero_div, Nat.zero_add]
  exact ⟨fun h => h2.symm.trans h.2, fun h => ⟨(unlink k).planar.out, h2.trans h⟩⟩

/-- A knot diagram without crossings is the trivial knot diagram, and conversely. -/
theorem isKnotDiagram_and_numCrossings_eq_zero_iff (D : PD) :
    D.IsKnotDiagram ∧ D.numCrossings = 0 ↔ D = unknot := by
  constructor
  · rintro ⟨h, h0⟩
    have h1 := D.eq_unlink_of_numCrossings_eq_zero h0
    rw [h1] at h
    rw [h1, (isKnotDiagram_unlink_iff _).1 h]
    rfl
  · rintro rfl
    exact ⟨by decide, rfl⟩

/-- A knot diagram with one crossing is a relabelling of one of the two diagrams of the unknot
with one crossing. -/
theorem iso_kink_or_kinkNeg_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram)
    (h1 : D.numCrossings = 1) : D.Iso kink ∨ D.Iso kinkNeg :=
  Unknotted.iso_kink_or_kinkNeg h1 h.2

/-! ### The crossing measure -/

/-- On a knot diagram the crossing measure is the number of crossings. -/
theorem crossingMeasure_eq_numCrossings_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram) :
    D.crossingMeasure = D.numCrossings :=
  D.crossingMeasure_eq_numCrossings_of_numComponents_eq_one h.2

/-- A diagram of crossing measure zero is a knot diagram: it is the trivial knot diagram. -/
theorem isKnotDiagram_of_crossingMeasure_eq_zero {D : PD} (h : D.crossingMeasure = 0) :
    D.IsKnotDiagram := by
  rw [D.crossingMeasure_eq_zero_iff.1 h]
  decide

/-! ### The shape of a knot diagram -/

/-- A knot diagram is drawn in one piece: as a graph it has one connected component.  The Hopf
diagram shows that a link diagram drawn in one piece need not be a knot diagram. -/
theorem numPieces_add_loops_eq_one_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram) :
    D.numPieces + D.loops = 1 := by
  have h1 := crossingMeasure_eq_numCrossings_of_isKnotDiagram h
  unfold crossingMeasure at h1
  omega

/-- A knot diagram with a crossing has no loop beside its crossings. -/
theorem loops_eq_zero_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram) (hc : 0 < D.numCrossings) :
    D.loops = 0 := by
  have h1 := numPieces_add_loops_eq_one_of_isKnotDiagram h
  have h2 := D.numPieces_pos_iff.2 hc
  omega

/-- A knot diagram with `n ≥ 1` crossings cuts the sphere into `n + 2` regions: Euler's count of
the faces, which is the first clause of the definition, for a diagram drawn in one piece. -/
theorem numFaces_eq_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram) (hc : 0 < D.numCrossings) :
    D.numFaces = D.numCrossings + 2 := by
  have h1 := numPieces_add_loops_eq_one_of_isKnotDiagram h
  have h2 := loops_eq_zero_of_isKnotDiagram h hc
  have h3 : D.numFaces = D.numCrossings + 2 * D.numPieces := by
    rw [← D.faceCount_edge, ← D.pieceCount_edge]
    exact (isPlanarPairing_iff D.edge_edge).1 h.1
  omega

/-- A knot diagram can be directed in exactly two ways. -/
theorem card_orientation_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram) :
    Nat.card D.Orientation = 2 :=
  BasicTest.card_orientation_of_numComponents_eq_one D h.2

/-! ### Invariance -/

/-- A relabelling of a knot diagram is a knot diagram. -/
theorem isKnotDiagram_iff_of_iso {D D' : PD} (h : D.Iso D') :
    D.IsKnotDiagram ↔ D'.IsKnotDiagram := by
  have h2 := h.numComponents_eq
  exact ⟨fun hD => ⟨D'.planar.out, h2.symm.trans hD.2⟩,
    fun hD => ⟨D.planar.out, h2.trans hD.2⟩⟩

/-- The mirror image of a knot diagram is a knot diagram. -/
theorem isKnotDiagram_mirror (D : PD) : D.mirror.IsKnotDiagram ↔ D.IsKnotDiagram := by
  have h2 := BasicTest.numComponents_mirror D
  exact ⟨fun hD => ⟨D.planar.out, h2.symm.trans hD.2⟩,
    fun hD => ⟨D.mirror.planar.out, h2.trans hD.2⟩⟩

/-- Changing a crossing of a knot diagram gives a knot diagram. -/
theorem isKnotDiagram_crossingChange (D : PD) (c : D.Crossing) :
    (D.crossingChange c).IsKnotDiagram ↔ D.IsKnotDiagram := by
  have h2 := BasicTest.numComponents_crossingChange D c
  exact ⟨fun hD => ⟨D.planar.out, h2.symm.trans hD.2⟩,
    fun hD => ⟨(D.crossingChange c).planar.out, h2.trans hD.2⟩⟩

/-! ### Diagrams of knots -/

/-- The link diagram of a polygonal link is a knot diagram exactly when the link is a knot: a
single closed polygon. -/
theorem isKnotDiagram_iff_of_isDiagramOfPolygons {k : ℕ} {m : Fin k → ℕ} {D : PD}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v) :
    D.IsKnotDiagram ↔ k = 1 := by
  have h2 := Polygonal.numComponents_eq_of_isDiagramOfPolygons h
  exact ⟨fun hD => h2.symm.trans hD.2, fun hk => ⟨D.planar.out, h2.trans hk⟩⟩

/-- The knot diagrams are exactly the link diagrams of the polygonal knots: every knot diagram is
the link diagram of some closed polygon in space, seen from above, and the link diagram of a
closed polygon is a knot diagram. -/
theorem isKnotDiagram_iff_exists_isDiagramOfPolygons (D : PD) :
    D.IsKnotDiagram ↔ ∃ (m : Fin 1 → ℕ)
      (v : (j : Fin 1) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)), D.IsDiagramOfPolygons v := by
  constructor
  · intro hD
    obtain ⟨k, m, v, h⟩ := D.isPlanar.exists_isDiagramOfPolygons
    have hk : k = 1 := (Polygonal.numComponents_eq_of_isDiagramOfPolygons h).symm.trans hD.2
    subst hk
    exact ⟨m, v, h⟩
  · rintro ⟨m, v, h⟩
    exact ⟨D.planar.out, Polygonal.numComponents_eq_of_isDiagramOfPolygons h⟩

/-- The plane diagram of a smooth link is a knot diagram exactly when the link is a knot. -/
theorem isKnotDiagram_iff_of_isDiagramOf {k : ℕ} {P : PD} {o : P.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : P.IsKnotDiagram ↔ k = 1 := by
  have h2 := h.numComponents_eq
  exact ⟨fun hD => h2.symm.trans hD.2, fun hk => ⟨P.planar.out, h2.trans hk⟩⟩

/-- Every unknotted diagram is a knot diagram. -/
theorem isKnotDiagram_of_isUnknotted {D : PD} (h : D.IsUnknotted) : D.IsKnotDiagram :=
  ⟨D.planar.out, Unknotted.numComponents_eq_one_of_isUnknotted h⟩

/-- A diagram of a knot that is given by its image, a subset of the 3-sphere, is a knot
diagram. -/
theorem isKnotDiagram_of_isDiagramOfKnot {P : PD}
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : P.IsDiagramOfKnot K) :
    P.IsKnotDiagram :=
  ⟨P.planar.out, (KnotImageSanity.isPlanar_and_numComponents_of_isDiagramOfKnot P K h).2⟩

/-- The trivial knot diagram is a knot diagram, and the knots of the 3-sphere of which it is a
diagram are exactly the unknots: the sets ambient isotopic to the great circle. -/
theorem isKnotDiagram_unknot_and_isDiagramOfKnot_iff
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    unknot.IsKnotDiagram ∧
      (unknot.IsDiagramOfKnot K ↔ Knot.AmbientIsotopic K Knot.sphereUnknot) :=
  ⟨isKnotDiagram_unknot, KnotImageSanity.isDiagramOfKnot_unlink_one_iff K⟩

/-- Not every knot diagram is unknotted: the standard diagrams of the two trefoils and of the
figure-eight knot are knot diagrams that are not unknotted. -/
theorem isKnotDiagram_and_not_isUnknotted_examples :
    (trefoilLeft.IsKnotDiagram ∧ ¬ trefoilLeft.IsUnknotted) ∧
      (trefoilRight.IsKnotDiagram ∧ ¬ trefoilRight.IsUnknotted) ∧
      (figureEight.IsKnotDiagram ∧ ¬ figureEight.IsUnknotted) :=
  ⟨⟨isKnotDiagram_trefoilLeft, Unknotted.not_isUnknotted_trefoilLeft⟩,
    ⟨isKnotDiagram_trefoilRight, Unknotted.not_isUnknotted_trefoilRight⟩,
    ⟨isKnotDiagram_figureEight, Unknotted.not_isUnknotted_figureEight⟩⟩

/-! ### The crossing measure, knots with one diagram and Reidemeister moves -/

/-- A knot diagram other than the trivial one has positive crossing measure. -/
theorem crossingMeasure_pos_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram) (hne : D ≠ unknot) :
    0 < D.crossingMeasure :=
  D.crossingMeasure_pos (fun h0 => absurd ((isKnotDiagram_unlink_iff 0).1 (h0 ▸ h)) (by decide))
    hne

/-- All polygonal knots with one and the same knot diagram without crossings are ambient
isotopic to each other: for the trivial knot diagram, all knots with the same diagram are
isotopic. -/
theorem ambientIsotopic_of_isKnotDiagram_of_numCrossings_eq_zero {D : PD} (h : D.IsKnotDiagram)
    (h0 : D.numCrossings = 0) {k k' : ℕ} {m : Fin k → ℕ} {m' : Fin k' → ℕ}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)}
    (hv : D.IsDiagramOfPolygons v) (hv' : D.IsDiagramOfPolygons v') :
    Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v') := by
  have h1 : D.loops = 1 := by
    rw [(isKnotDiagram_and_numCrossings_eq_zero_iff D).1 ⟨h, h0⟩]
    rfl
  exact hv.ambientIsotopic_of_trivial h0 h1 hv' h0 h1

/-- Relabellings and Reidemeister moves take knot diagrams to knot diagrams: each of them keeps
the number of components and turns diagrams in the plane into diagrams in the plane, so two codes
related by a finite sequence of them are knot diagrams together. -/
theorem isKnotDiagram_iff_of_reidemeisterEquivalent {D D' : PD}
    (hR : D.ReidemeisterEquivalent D') : D.IsKnotDiagram ↔ D'.IsKnotDiagram := by
  induction hR with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
    rcases hstep with hiso | hmove
    · exact ih.trans (isKnotDiagram_iff_of_iso hiso)
    · have hc := Reidemeister.isReidemeisterMove_counts hmove
      rw [ih, isKnotDiagram_iff, isKnotDiagram_iff]
      exact ⟨fun h => hc.1.symm.trans h, fun h => hc.1.trans h⟩

/-- A code that a finite sequence of Reidemeister moves converts to the trivial knot diagram is
a knot diagram. -/
theorem isKnotDiagram_of_reidemeisterEquivalent_unknot {D : PD}
    (hR : D.ReidemeisterEquivalent unknot) : D.IsKnotDiagram :=
  (isKnotDiagram_iff_of_reidemeisterEquivalent hR).2 isKnotDiagram_unknot

end PD

end Diagram
