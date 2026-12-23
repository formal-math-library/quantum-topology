/-
Proof that a Kirby diagram gives the signature of a closed 4-manifold.
-/
import Canon.Bridge.Proofs.Export.Surgery.ClosedSignature
import Canon.Bridge.Proofs.Kirby.Dotted.Signature
import Canon.Export.Surgery.KirbyDiagramSignature.Statements
import Canon.Lemmas.Knot.LinkingInertia

/-!
# The signature from a Kirby diagram: proof
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Export

/-- The signature of a closed oriented 4-manifold is that of the linking matrix of a Kirby diagram
of it, proved.

Route: an isotopic diagram in standard position is a presentation with dots, so the manifold has
the signature of its linking matrix (`Kirby.IsDottedPresentation.isSignature`, which rests on the
cup form of the openly embedded handlebody,
`Canon.SpatialFramedLink.IsOpenHandlebodyEmbedding.hasSignature`); isotopic framed links have
linking matrices of the same inertia
(`Knot.IntFramedLink.IsotopicB.posInertia_linkingMatrix_eq`, Sylvester's law); the signature is one
integer by `Export.isSignature_unique`, which rests on `Canon.HasSignature.unique`. -/
theorem isSignature_iff_of_isKirbyDiagram_proved (D : HandleCalculus.KirbyDiagram)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : Manifold.Orientation (𝓡 4) M) (hD : D.Presents M o) (s : ℤ) :
    Manifold.IsSignature 1 o s ↔
      s = ((D.link.toLink.linkingMatrix D.link.framing).map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨D', ⟨e, ε, hiso, hfr, -⟩, hD'⟩ := hD
  have h : D.link.IsotopicB D'.link := ⟨e, ε, hiso, hfr⟩
  have key : Manifold.IsSignature 1 o
      ((D.link.toLink.linkingMatrix D.link.framing).map (Int.cast : ℤ → ℝ)).signature := by
    unfold Matrix.signature
    rw [← h.posInertia_linkingMatrix_eq, ← h.negInertia_linkingMatrix_eq]
    exact hD'.isSignature
  exact ⟨fun hs => isSignature_unique hs key, fun h => h ▸ key⟩

end Export

end
