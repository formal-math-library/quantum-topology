/-
The signature of a closed 4-manifold with a Kirby diagram.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Manifold.Signature

/-!
# The signature from a Kirby diagram
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- If the oriented compact smooth 4-manifold `(M, o)`, without boundary, is presented by the
Kirby diagram `D`, then the signature of its intersection form is that of the linking matrix of
`D`, whose diagonal carries the framings and whose other entries are linking numbers.  Dotted
circles, standing for 1-handles, are allowed and count with their framing `0`; for a diagram
without dots `M` is the 4-ball with a 2-handle on each component, closed up by 3- and 4-handles.

Catalogue: qt-thm-w-export-spatialframedlink-iskirbydiagram-hassignature
Convention: the intersection form is the cup product form on the second real cohomology, the Poincaré dual of the form on second homology; the signature being a relation, the equality says that this integer and no other is a signature. -/
theorem isSignature_iff_of_isKirbyDiagram (D : HandleCalculus.KirbyDiagram)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : Manifold.Orientation (𝓡 4) M) (hD : D.Presents M o) (s : ℤ) :
    Manifold.IsSignature 1 o s ↔
      s = ((D.link.toLink.linkingMatrix D.link.framing).map (Int.cast : ℤ → ℝ)).signature :=
  sorry

end Export
