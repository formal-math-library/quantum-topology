/-
One oriented code, one link.
-/
import Canon.Lemmas.Diagram.Layout.FreeArcs
import Canon.Lemmas.Diagram.Layout.OfVogelStep
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.TriangleWrithe

/-!
# One oriented code, one link

An oriented code determines its link, and relabelling keeps the links of a code.

## Main results

* `Diagram.PD.IsDiagramOf.equivalent`: one code, one link.
* `Diagram.PD.IsDiagramOf.of_isoCarrying`: a relabelling keeps the links.
-/

open scoped Manifold

namespace Diagram.PD

variable {k : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- **One oriented code, one link.** -/
theorem IsDiagramOf.equivalent (h : P.IsDiagramOf o L) (h' : P.IsDiagramOf o L') :
    L.Equivalent L' := by
  obtain ⟨F, η, rank, p, z, q, w, hF, hS, hp, hq, ⟨hsp, e⟩, hsq, e'⟩ :=
    exists_layouts_of_isDiagramOf h h'
  obtain ⟨hsp', hsq', hiso⟩ := hp.spatiallyJoined hq hF hS
  exact e.symm.trans (hiso.equivalent.trans e')

/-- A relabelling that keeps the directions is a diagram of the same links. -/
theorem IsDiagramOf.of_isoCarrying (h : P.IsDiagramOf o L)
    (hi : IsoCarrying P P' o.out o'.out) : P'.IsDiagramOf o' L := by
  obtain ⟨e, r, hvia, hout⟩ := hi.exists_isIsoVia
  obtain ⟨D, hp, hD⟩ := h
  obtain ⟨comp, par, hm⟩ := hvia.presents hp
  refine ⟨D, ⟨comp, par, ?_⟩, hD⟩
  unfold IsMarking at hm ⊢
  rw [hout]
  exact hm

end Diagram.PD
