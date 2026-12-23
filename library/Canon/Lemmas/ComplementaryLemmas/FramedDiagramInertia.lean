/-
The indices of inertia of the linking matrix of a framed diagram.
-/
import Canon.Diagram.FramedDiagram
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Knot.LinkingNumber
import Canon.WRT.Bracket

/-!
# The linking matrix of a framed diagram

A diagram with integers on its components draws a framed link in the 3-sphere.  Up to the numbering
of the components, the linking matrix of the diagram with these integers on the diagonal is the
linking matrix of the framed link, so the two matrices have the same inertia.
-/

open scoped Manifold

namespace ComplementaryLemmas.FramedDiagramInertia

/-- The linking matrix of a framed diagram has the indices of inertia of the linking matrix of the
framed link. -/
theorem inertia_framedLinkingMatrix {n : ℕ} {P : Diagram.PD} {o : P.Orientation}
    {f : P.Component → ℤ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : P.IsFramedDiagramOfSphere o f L) :
    ((WRT.framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).posInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia ∧
      ((WRT.framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).negInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
  obtain ⟨K, D, comp, par, e, hK, hD, hM, he, hf⟩ := h
  have hmat : ∀ a b, WRT.framedLinkingMatrix P o f a b =
      L.toLink.linkingMatrix L.framing (e a) (e b) := fun a b => by
    simp only [WRT.framedLinkingMatrix, Matrix.of_apply]
    by_cases hab : a = b
    · rw [if_pos hab, hf, hab, Knot.Link.linkingMatrix_apply_self]
    · rw [if_neg hab, hM.linking_eq hD e he hab,
        Knot.Link.linkingMatrix_apply_of_ne _ _ (e.injective.ne hab),
        Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hK]
  exact ⟨Matrix.posInertia_map_intCast_eq_of_equiv e _ _ hmat,
    Matrix.negInertia_map_intCast_eq_of_equiv e _ _ hmat⟩

end ComplementaryLemmas.FramedDiagramInertia
