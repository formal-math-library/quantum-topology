/-
The diagrams of a knot given by its image are those of the polygonal knots in its class.
-/
import Canon.Diagram.KnotImage
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Realization.Main
import Canon.Lemmas.Knot.DiagramCarrier

/-!
# Diagrams of a knot and regular projections of polygons

A diagram of a knot is what a regular projection of a polygonal knot in its class shows.  The
definition `Diagram.PD.IsDiagramOfKnot` speaks of smooth knots instead; this is the same, because
a polygonal knot with a regular projection can be rounded without changing its diagram, and every
planar code is drawn by polygons.

## Main results

* `Diagram.PD.isDiagramOfKnot_iff_exists_isDiagramOfPolygons`
-/

open scoped Manifold
open Knot

namespace Diagram.PD

variable {P : PD}

/-- Two links of space with one code have, in the sphere, ambient isotopic images, whatever the
directions. -/
theorem IsDiagramOf.ambientIsotopic_carrier_toSphere {k k' : ℕ} {o o' : P.Orientation}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k'}
    (h : P.IsDiagramOf o L) (h' : P.IsDiagramOf o' L') :
    AmbientIsotopic L.toSphere.carrier L'.toSphere.carrier := by
  obtain rfl : k = k' := h.numComponents_eq.symm.trans h'.numComponents_eq
  obtain ⟨ε, hε⟩ := h.exists_reorient o'
  obtain ⟨σ, hσ⟩ := hε.equivalent h'
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have h1 := hσ.toSphere.ambientIsotopic_carrier_sphere
  rwa [Link.carrier_toSphere, Link.carrier_reindex, Link.carrier_reorient,
    ← Link.carrier_toSphere] at h1

/-- **The diagrams of a knot are those of polygonal knots.**  The code `P` is a diagram of the
knot `K`, a subset of the sphere, exactly when `K` is ambient isotopic to a closed polygon whose
projection is regular and has the diagram `P`. -/
theorem isDiagramOfKnot_iff_exists_isDiagramOfPolygons
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    P.IsDiagramOfKnot K ↔ ∃ (m : ℕ) (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      P.IsDiagramOfPolygons (fun _ : Fin 1 => v) ∧
        AmbientIsotopic K (stereoInv '' polygonCarrier fun _ : Fin 1 => v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  constructor
  · rintro ⟨o, L, hK, L', hL, hP⟩
    obtain ⟨k, m, v, hv⟩ := hP.isPlanar.exists_isDiagramOfPolygons
    obtain ⟨o', M, hM, hiso⟩ := hv.exists_isDiagramOf_ambientIsotopic
    obtain rfl : k = 1 := hM.numComponents_eq.symm.trans hP.numComponents_eq
    obtain ⟨m, rfl⟩ : ∃ n, m = fun _ => n := ⟨m 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
    obtain ⟨v, rfl⟩ : ∃ w, v = fun _ => w := ⟨v 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
    refine ⟨m, v, hv, hK.trans (hL.ambientIsotopic_carrier_sphere.trans
      ((hP.ambientIsotopic_carrier_toSphere hM).trans ?_))⟩
    rw [Link.carrier_toSphere]
    exact hiso.symm.image_stereoInv
  · rintro ⟨m, v, hv, hK⟩
    obtain ⟨o, L, hL, hiso⟩ := hv.exists_isDiagramOf_ambientIsotopic
    refine ⟨o, L.toSphere, hK.trans ?_, L, Link.IsotopicB.refl _, hL⟩
    rw [Link.carrier_toSphere]
    exact hiso.image_stereoInv

end Diagram.PD
