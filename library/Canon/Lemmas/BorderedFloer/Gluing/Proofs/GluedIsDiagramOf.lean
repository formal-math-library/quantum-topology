/-
The glued diagram is a diagram of the glued manifold.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.DiagramOfTopological
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.GluedSplitting
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.GluedWitness

/-!
# The diagram of a glued manifold

When two diagrams represent bordered manifolds that glue to a closed manifold, the diagram glued
from them is a diagram of that manifold.

## Main result

* `BorderedFloer.Gluing.isDiagramOf_gluedDiagram`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace BorderedFloer.Gluing

variable {k : ℕ} {W : PointedMatchedCircle k} {H₁ : AnalyticBorderedDiagram W.reverse}
  {H₂ : AnalyticBorderedDiagram W} {Y Y' M : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) ∞ Y'] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : W.reverse.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : W.Surface → Y'}
  {oM : Manifold.Orientation (𝓡 3) M} {j : Y → M} {j' : Y' → M}

/-- **The glued diagram is a diagram of the glued manifold.** -/
theorem isDiagramOf_gluedDiagram (hj : IsBorderedGluing o φ o' φ' oM j j')
    (h₁ : H₁.Represents o φ) (h₂ : H₂.Represents o' φ') (hd : 0 < H₁.genus + H₂.genus) :
    (gluedDiagram H₁ H₂ hd).IsDiagramOf oM := by
  obtain ⟨e₁, A, B, t₁, A', B', θ, hP, ⟨G, d, hA⟩, hθ, hleft, hr, hD⟩ :=
    exists_gluedSplitting hj h₁ h₂ hd
  obtain ⟨x₀, f, U, hU, h0, hfc, hfi, hs, hfA, hfB, hpl⟩ :=
    exists_gluedWitness hj hP hA A' B' hleft
  exact isDiagramOf_of_topological oM (gluedDiagram H₁ H₂ hd) hθ hr hD hU h0 hfc hfi hs hfA hfB
    hpl

end BorderedFloer.Gluing
