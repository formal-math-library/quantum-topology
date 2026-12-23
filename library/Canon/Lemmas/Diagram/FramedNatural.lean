/-
Diagrams of framed links under reversal of components and relabelling.
-/
import Canon.Diagram.FramedDiagram
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere

/-!
# Reversing and relabelling the components of a framed link diagram

A diagram of a framed link carries the directions and, through the matching of its components
with the labels, the numbering of the components of the link.

* `Diagram.PD.IsFramedDiagramOfSphere.exists_reorient`: a diagram of a framed link is, with other
  directions, a diagram of the framed link with some components reversed.
* `Diagram.PD.IsFramedDiagramOfSphere.reindex`: a diagram of a framed link is a diagram of the
  framed link with its components numbered differently.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {f : P.Component → ℤ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}

/-- A diagram of a framed link in the 3-sphere is, with the directions of some of its components
changed, a diagram of the framed link with the components `i` with `ε i = true` reversed: the
integers on the components stay. -/
theorem IsFramedDiagramOfSphere.exists_reorient (h : P.IsFramedDiagramOfSphere o f L)
    (ε : Fin k → Bool) :
    ∃ o' : P.Orientation, P.IsFramedDiagramOfSphere o' f ⟨L.toLink.reorient ε, L.framing⟩ := by
  obtain ⟨K, D, comp, par, e, hiso, hproj, hmark, he, hf⟩ := h
  obtain ⟨o', ho⟩ := hmark.exists_orientation_reorient ε
  refine ⟨o', K.reorient ε, D.reorient ε, comp, _, e, ?_, hproj.reorient ε, hmark.reorient ε ho,
    he, hf⟩
  rw [Knot.Link.toSphere_reorient]
  exact hiso.reorient ε

/-- A diagram of a framed link in the 3-sphere is a diagram of the framed link with its
components numbered differently: the code does not record the numbering. -/
theorem IsFramedDiagramOfSphere.reindex (h : P.IsFramedDiagramOfSphere o f L)
    (σ : Equiv.Perm (Fin k)) :
    P.IsFramedDiagramOfSphere o f ⟨L.toLink.reindex σ, fun i => L.framing (σ i)⟩ := by
  obtain ⟨K, D, comp, par, e, hiso, hproj, hmark, he, hf⟩ := h
  refine ⟨K.reindex σ, D.reindex σ, fun d => σ.symm (comp d), par, e.trans σ.symm, ?_,
    hproj.reindex σ, hmark.reindex σ, fun d => congrArg σ.symm (he d), fun s => ?_⟩
  · rw [Knot.Link.toSphere_reindex]
    exact hiso.reindex σ
  · rw [hf s]
    show L.framing (e s) = L.framing (σ (σ.symm (e s)))
    rw [Equiv.apply_symm_apply]

end PD

end Diagram
