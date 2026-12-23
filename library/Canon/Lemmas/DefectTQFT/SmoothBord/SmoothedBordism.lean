/-
Smoothed barycentric coordinates on triangulated bordisms.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedCoordinates

/-!
# Smoothed coordinates on bordisms

On a triangulated bordism the smoothed barycentric coordinates are constant along the collars near
the ends, where they are given ones: for the vertices of an end those of the triangulated end, and
zero for the other vertices.

## Main definition

* `DefectTQFT.BordismTriangulation.IsSmoothed`
-/

open Function
open scoped Manifold

namespace DefectTQFT

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The functions `l` are smoothed barycentric coordinates of the triangulated bordism `W`, and near
the ends they are those given by `l₁` and `l₂`, constant along the collars. -/
structure BordismTriangulation.IsSmoothed (t : BordismTriangulation W τ₁ τ₂) (ε : ℝ)
    (l₁ : X.carrier → Fin τ₁.toTriangulation.numVertices → ℝ)
    (l₂ : Y.carrier → Fin τ₂.toTriangulation.numVertices → ℝ)
    (l : W.carrier → Fin t.toTriangulation.numVertices → ℝ) : Prop
    extends t.toTriangulation.IsSmoothed (𝓡∂ (m + 1)) ε l where
  exists_inCollar : ∃ δ : ℝ, 0 < δ ∧ ∀ p, p.1.1 0 < δ →
    l (W.inCollar p) = extend t.inVertex (l₁ p.2) 0
  exists_outCollar : ∃ δ : ℝ, 0 < δ ∧ ∀ p, p.1.1 0 < δ →
    l (W.outCollar p) = extend t.outVertex (l₂ p.2) 0

end DefectTQFT
