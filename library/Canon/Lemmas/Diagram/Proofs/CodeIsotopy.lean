/-
Relabellings of codes are isotopies of diagrams on the sphere.
-/
import Canon.Braid.Yamada.Proofs.SameCode
import Canon.Diagram.Flype
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.MeetsConnected
import Canon.Lemmas.Diagram.PresentsIso

/-!
# Codes of diagrams that are isotopic on the sphere

An isotopy of the sphere that carries a diagram to another one changes the code by a relabelling,
and for a diagram in one piece every relabelling comes from such an isotopy, up to the directions of
the components.

* `Diagram.PD.Presents.iso_iff_exists_sphereIsotopic`: relabellings of a code in one piece.
* `Diagram.PlaneDiagram.SphereIsotopic.flypeRelated`: isotopic diagrams are flype-related.
-/

namespace Diagram

variable {k : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {D D' : PlaneDiagram k}

/-- **Relabellings are isotopies of the sphere.**  The codes of two diagrams, the first of them in
one piece, differ by a relabelling exactly when an isotopy of the sphere carries the first diagram,
with some components reversed, to the second. -/
theorem PD.Presents.iso_iff_exists_sphereIsotopic (h : P.Presents o D) (h' : P'.Presents o' D')
    (hc : D.MeetsConnected) :
    P.Iso P' ↔ ∃ ε : Fin k → Bool, (D.reorient ε).SphereIsotopic D' := by
  constructor
  · intro hi
    obtain ⟨o₁, comp, par, hm⟩ := h.of_iso hi
    obtain ⟨ε, hε⟩ := hm.exists_out_eq o'
    have hle : D.Meets ≤ (D.reorient ε).Meets := by
      rintro i j ⟨s, t, hst⟩
      refine ⟨PlaneDiagram.flipParam (ε i) s, PlaneDiagram.flipParam (ε j) t, ?_⟩
      rwa [PlaneDiagram.reorient_apply, PlaneDiagram.reorient_apply,
        PlaneDiagram.flipParam_flipParam, PlaneDiagram.flipParam_flipParam]
    exact ⟨ε, PD.Presents.sphereIsotopic ⟨comp, _, hm.reorient ε hε⟩ h' fun i j =>
      Relation.ReflTransGen.mono hle _ _ (hc i j)⟩
  · rintro ⟨ε, hε⟩
    obtain ⟨comp, par, hm⟩ := h
    obtain ⟨o₁, ho₁⟩ := hm.exists_orientation_reorient ε
    exact (hε.presents ⟨comp, _, hm.reorient ε ho₁⟩).iso h'

/-- **Diagrams that are isotopic on the sphere are flype-related.** -/
theorem PlaneDiagram.SphereIsotopic.flypeRelated (e : D.SphereIsotopic D') (h : P.Presents o D)
    (h' : P'.Presents o' D') : P.FlypeRelated P' :=
  ⟨P.planar.out, P'.planar.out, .rel _ _ (.inr ((e.presents h).iso h'))⟩

end Diagram
