import Canon.Diagram.FramedDiagram
import Canon.Diagram.Linking
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# Indices of inertia of a diagram of a framed link
-/

open scoped Manifold

namespace Export

/-- For a diagram of a framed link `L` in the 3-sphere, the two indices of inertia of the linking
matrix read off the diagram are the numbers of positive and of negative eigenvalues of the
linking matrix of `L`, which is symmetric: linking numbers off the diagonal and framings on it.

Catalogue: qt-thm-w-export-representsframed-indices-eq-inertia
Convention: a diagram of a framed link carries the blackboard framing, so the framing of each component is the writhe of that component in the diagram; eigenvalues are counted with multiplicity. -/
theorem inertia_eq_of_isFramedDiagramOfSphere {n : ℕ} (D : Diagram.PD) (o : D.Orientation)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : D.IsFramedDiagramOfSphere o (fun s => D.linking o s s) L) :
    ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).posInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia ∧
      ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).negInertia =
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia ∧
      (L.toLink.linkingMatrix L.framing).IsSymm := sorry

end Export
