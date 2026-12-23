/-
Unknotted diagrams in the two parts of the library.
-/
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.Diagram.PolygonStrands
import Canon.Lemmas.Diagram.Realization.Main
import Canon.Lemmas.Knot.StereoIsotopyProper
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.KnotDiagram
import Canon.Other.Proofs.Knot.Diagram.Unknotted
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Represents
import Canon.Other.Proofs.Lemmas.Knot.UnknottedCode

/-!
# Unknotted diagrams in the two parts of the library

`Diagram.PD.IsUnknotted` compares polygonal links by a continuous ambient isotopy of space, while
`Canon.UnorientedDiagram.IsUnknotted` compares smooth links by a smooth one.  The diagram of a
polygonal link is a diagram of a smooth link with image ambient isotopic to the polygons, and
smooth knots with ambient isotopic images in the 3-sphere are smoothly isotopic up to direction,
so the two conditions agree on every code.

## Main results

* `Diagram.PD.isUnknotted_iff_toUnoriented`.
-/

noncomputable section

open scoped Manifold

namespace Diagram.PD

variable {D : PD} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {o : D.Orientation}

/-- A code of a diagram of a knot translates to a knot diagram representing the knot of period
one. -/
theorem IsDiagramOf.represents_and_isKnotDiagram (h : D.IsDiagramOf o L) :
    D.toUnoriented.Represents L.toPeriodOne ∧ D.toUnoriented.IsKnotDiagram :=
  have hr := exists_isDiagramOf_iff_represents.1 ⟨o, h⟩
  ⟨hr, hr.numComponents_eq⟩

/-- A knot presented by a code without crossings is unknotted. -/
theorem IsDiagramOf.isUnknot_of_numCrossings_eq_zero (h : D.IsDiagramOf o L)
    (h0 : D.numCrossings = 0) : L.toPeriodOne.IsUnknot := by
  obtain ⟨hr, hk⟩ := h.represents_and_isKnotDiagram
  obtain ⟨-, M, hM, hMu⟩ := Canon.UnorientedDiagram.isUnknotted_of_numCrossings_eq_zero hk h0
  exact (hr.isIsotopicUnoriented hM rfl).trans hMu

/-- A polygonal knot with a code for a diagram gives a smooth knot with that code for a diagram
and ambient isotopic image. -/
theorem IsDiagramOfPolygons.exists_knot {k : ℕ} {m : Fin k → ℕ}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v)
    (hk : k = 1) :
    ∃ (o : D.Orientation)
        (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      D.IsDiagramOf o L ∧ Knot.AmbientIsotopic (polygonCarrier v) L.carrier := by
  subst hk
  exact h.exists_isDiagramOf_ambientIsotopic

/-- **The two notions of unknotted diagram agree.** -/
theorem isUnknotted_iff_toUnoriented : D.IsUnknotted ↔ D.toUnoriented.IsUnknotted := by
  constructor
  · rintro ⟨k, m, v, k', m', v', D', hv, h0, h1, hv', hiso⟩
    obtain rfl : k = 1 := hv.eq_one_of_ambientIsotopic hv' h0 h1 hiso
    obtain ⟨o, L, hL, hLv⟩ := hv.exists_knot rfl
    obtain ⟨o', L', hL', hLv'⟩ := hv'.exists_knot ((hv'.loops_eq h0).symm.trans h1)
    obtain ⟨hr, hk⟩ := hL.represents_and_isKnotDiagram
    refine ⟨hk, L.toPeriodOne, hr, ?_⟩
    have hu : L'.IsUnknot :=
      Knot.Link.isUnknot_toPeriodOne_iff.1 (hL'.isUnknot_of_numCrossings_eq_zero h0)
    have hsph : Knot.AmbientIsotopic L.toSphere.carrier L'.toSphere.carrier := by
      simp only [Knot.Link.toSphere, Knot.Link.carrier_map]
      exact ((hLv.symm.trans hiso).trans hLv').image_stereoInv
    rw [Knot.Link.isUnknot_toPeriodOne_iff]
    rcases Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere hsph with h | h
    · exact h.trans hu
    · have h' := (h.trans hu).reverse
      rw [Knot.Link.reverse_reverse] at h'
      exact h'.trans Knot.unknot_isotopic_reverse.symm
  · rintro ⟨hk, M, hM, hMu⟩
    obtain ⟨k, m, v, hv⟩ := D.isPlanar.exists_isDiagramOfPolygons
    obtain ⟨o, L, hL, hLv⟩ := hv.exists_isDiagramOf_ambientIsotopic
    have hr := exists_isDiagramOf_iff_represents.1 ⟨o, hL⟩
    obtain rfl : k = 1 := hr.numComponents_eq.symm.trans hk
    have ht : Example.unknot.IsDiagramOfPolygons (m := fun _ : Fin 1 => 2)
        fun _ => PolygonWitness.triangle :=
      isDiagramOfPolygons_triangle rfl rfl
    obtain ⟨o', L', hL', hLv'⟩ := ht.exists_knot rfl
    have hu : L.IsUnknot :=
      Knot.Link.isUnknot_toPeriodOne_iff.1 ((hr.isIsotopicUnoriented hM rfl).trans hMu)
    have hu' : L'.IsUnknot :=
      Knot.Link.isUnknot_toPeriodOne_iff.1 (hL'.isUnknot_of_numCrossings_eq_zero rfl)
    exact ⟨1, m, v, 1, _, _, Example.unknot, hv, rfl, rfl, ht,
      (hLv.trans (Knot.Link.IsotopicB.trans hu hu'.symm).ambientIsotopic_carrier).trans
        hLv'.symm⟩

/-- A code is a knot diagram exactly when its translation is one. -/
theorem isKnotDiagram_iff_toUnoriented : D.IsKnotDiagram ↔ D.toUnoriented.IsKnotDiagram := by
  obtain ⟨k, m, v, hv⟩ := D.isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o, L, hL, -⟩ := hv.exists_isDiagramOf_ambientIsotopic
  have hr := exists_isDiagramOf_iff_represents.1 ⟨o, hL⟩
  have h1 : D.toUnoriented.numComponents = k := hr.numComponents_eq
  rw [IsKnotDiagram, hv.numComponents_eq, Canon.UnorientedDiagram.IsKnotDiagram, h1]
  exact and_iff_right D.planar.out

end Diagram.PD
