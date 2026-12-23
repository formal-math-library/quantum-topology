import Canon.Diagram.FramedDiagram
import Canon.Diagram.Linking
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The linking matrix of a blackboard diagram of a framed link

A diagram whose components carry their writhes draws a framed link whose linking matrix is, up
to the numbering of the components, the linking matrix of the diagram. So the two matrices have
the same numbers of positive and of negative eigenvalues.
-/

open scoped Manifold ContDiff

namespace Export.DiagramInertia

variable {k : ℕ} {P : Diagram.PD} {o : P.Orientation}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}

/-- The linking matrix of a diagram of a framed link with its blackboard framing is the linking
matrix of the link, with the components renumbered. -/
theorem exists_linkingMatrix_eq (h : P.IsFramedDiagramOfSphere o (fun s => P.linking o s s) L) :
    ∃ e : P.Component ≃ Fin k,
      ∀ a b, P.linkingMatrix o a b = L.toLink.linkingMatrix L.framing (e a) (e b) := by
  obtain ⟨K, D, comp, par, e, hLK, hD, hm, he, hf⟩ := h
  refine ⟨e, fun a b => ?_⟩
  simp only [Knot.Link.linkingMatrix, Matrix.of_apply]
  change P.linking o b a = _
  rcases eq_or_ne a b with rfl | hab
  · rw [if_pos rfl]; exact hf a
  · rw [if_neg (e.injective.ne hab), hm.linking_eq hD e he hab.symm,
      Knot.Link.sphereLinkingNumber_symm, hLK.sphereLinkingNumber_eq,
      Knot.Link.sphereLinkingNumber_toSphere]

/-- A diagram of a framed link with its blackboard framing and the link have linking matrices
with the same indices of inertia. -/
theorem inertia_eq (h : P.IsFramedDiagramOfSphere o (fun s => P.linking o s s) L) :
    ((P.linkingMatrix o).map (Int.cast : ℤ → ℝ)).posInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia ∧
      ((P.linkingMatrix o).map (Int.cast : ℤ → ℝ)).negInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  obtain ⟨e, he⟩ := exists_linkingMatrix_eq h
  exact ⟨Matrix.posInertia_map_intCast_eq_of_equiv e _ _ he,
    Matrix.negInertia_map_intCast_eq_of_equiv e _ _ he⟩

end Export.DiagramInertia
