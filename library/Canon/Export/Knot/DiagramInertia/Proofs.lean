import Canon.Export.Knot.DiagramInertia.Statements
import Canon.Lemmas.Export.Knot.DiagramInertia

/-!
# Indices of inertia of a diagram of a framed link: proof
-/

open scoped Manifold

namespace Export

/-- The indices of inertia read off a diagram are those of the linking matrix of the framed link.

Route: the linking numbers are the signed counts of the crossings
(`Diagram.PD.IsMarking.linking_eq`, through `Export.DiagramInertia.exists_linkingMatrix_eq`),
renumbering keeps the indices of inertia (`Export.DiagramInertia.inertia_eq`), and symmetry is
`Knot.Link.linkingMatrix_isSymm`. -/
theorem inertia_eq_of_isFramedDiagramOfSphere_proved {n : ℕ} (D : Diagram.PD) (o : D.Orientation)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : D.IsFramedDiagramOfSphere o (fun s => D.linking o s s) L) :
    ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).posInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia ∧
      ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).negInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia ∧
      (L.toLink.linkingMatrix L.framing).IsSymm :=
  ⟨(DiagramInertia.inertia_eq h).1, (DiagramInertia.inertia_eq h).2,
    Knot.Link.linkingMatrix_isSymm L.toLink L.framing⟩

end Export
