/-
Not every embedded circle of the 3-sphere is a tame knot.
-/
import Canon.Knot.TameKnot
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.PolygonRounding
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.WildKnot

/-!
# A curve that is not ambient isotopic to a polygon

A tame knot is ambient isotopic to a polygon, hence to a smooth knot, and so it is the core of an
embedded solid torus.  The wild curve of `Canon.Lemmas.Knot.WildKnot` is a knot without such a solid
torus.

## Main results

* `Checks.WildCurve.isTame_of_isTameKnot`: a tame knot is the core of a solid torus.
* `Checks.WildCurve.exists_isEmbedding_not_isTameKnot`: an embedded circle that is not tame.
-/

open scoped Manifold
open Knot Metric Topology

namespace Checks.WildCurve

/-- A knot that is ambient isotopic to a polygon is the core of an embedded solid torus. -/
theorem isTame_of_isTameKnot {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTameKnot C) : IsTame C := by
  obtain ⟨P, ⟨n, v, hv, rfl⟩, hCP⟩ := h
  obtain ⟨K, hK⟩ := exists_link_ambientIsotopic_of_injOn_polygonPath v hv
  obtain ⟨f, rfl⟩ := (hCP.trans hK).symm.coarseEquivalent
  obtain ⟨T⟩ := Tube.nonempty_sphere K.toSphere
  refine IsTame.of_isEmbedding (ν := fun p => f (T.solidTorusMap 0 (p.2, p.1)))
    (f.isEmbedding.comp ((T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp
      (Homeomorph.prodComm _ _).isEmbedding)) ?_
  ext y
  constructor
  · rintro ⟨⟨z, w, hw⟩, rfl : w = 0, rfl⟩
    exact ⟨_, Link.mem_carrier.2 ⟨0, Complex.arg (z : ℂ), (T.core 0 _).symm⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, congrArg f ?_⟩
    exact (T.solidTorusMap_exp 0 _ t).trans (T.core 0 t)

/-- **A knot that is not tame.**  Some embedded circle of the 3-sphere is not ambient isotopic to
any polygon. -/
theorem exists_isEmbedding_not_isTameKnot :
    ∃ f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding f ∧ ¬ IsTameKnot (Set.range f) :=
  exists_isEmbedding_circle_not_isTame.imp fun _ h =>
    ⟨h.1, fun hf => h.2 (isTame_of_isTameKnot hf)⟩

end Checks.WildCurve
