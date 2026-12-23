/-
Diagrams of a knot are diagrams of every isotopic knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknotSingly
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeCone
import Canon.Manifold.Orientation.Sphere

/-!
# Transport of diagrams along isotopies of knots

Isotopic knots of the three-sphere differ by a diffeomorphism that preserves the orientation,
which carries a doubly pointed diagram of one to a doubly pointed diagram of the other on the same
surface, with the same circles and points.

## Main results

* `FloerAnalysis.PointedDiagram.IsKnotDiagramOf.of_isotopicB`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FloerAnalysis

/-- A diagram of a knot in the three-sphere is a diagram of every isotopic knot. -/
theorem PointedDiagram.IsKnotDiagramOf.of_isotopicB {D : PointedDiagram}
    {z : Fin D.k → D.Surface}
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (hK : K.IsotopicB K') :
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K' := by
  obtain ⟨ψ, hψ, h0, h1⟩ := hK.exists_diffeomorph_family_sphere
  exact h.map_diffeomorph (ψ 1)
    ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ h0 1)
    fun t => (h1 0 t).symm

end FloerAnalysis
