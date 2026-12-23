import Canon.Bordism.Ends
import Canon.EulerStructure.Canonical

/-!
# Triangulations of bordisms with full ends

A triangulation of a bordism with full ends restricts on the two ends to given triangulations,
keeps the orders of their vertices, and has no other simplex with all vertices in the ends.
Such triangulations of two composable bordisms glue to a simplicial complex.

## Main definitions

* `DefectTQFT.FullEndsTriangulation W T₀ T₁`
-/

open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- A triangulation of class `C¹` of a bordism whose ends are full subcomplexes, carrying the
given triangulations of the ends with the orders of their vertices. -/
structure FullEndsTriangulation (W : BordismB M N) (T₀ : TriangulationB M.carrier)
    (T₁ : TriangulationB N.carrier) where
  /-- The triangulation of the bordism. -/
  T : TriangulationB W.carrier
  isOfClass : T.IsOfClass (𝓡∂ (m + 1)) 1
  /-- The vertices of the incoming end. -/
  ι₀ : Fin T₀.numVertices → Fin T.numVertices
  /-- The vertices of the outgoing end. -/
  ι₁ : Fin T₁.numVertices → Fin T.numVertices
  strictMono₀ : StrictMono ι₀
  strictMono₁ : StrictMono ι₁
  mem_iff₀ : ∀ s, s.image ι₀ ∈ T.faces ↔ s ∈ T₀.faces
  mem_iff₁ : ∀ s, s.image ι₁ ∈ T.faces ↔ s ∈ T₁.faces
  ne : ∀ a b, ι₀ a ≠ ι₁ b
  notMem : ∀ a b, {ι₀ a, ι₁ b} ∉ T.faces
  apply₀ : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (ι₀ v) = (y : Fin T₀.numVertices → ℝ) v) →
      T.toHomeomorph y' = W.inEnd (T₀.toHomeomorph y)
  apply₁ : ∀ (y : T₁.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (ι₁ v) = (y : Fin T₁.numVertices → ℝ) v) →
      T.toHomeomorph y' = W.outEnd (T₁.toHomeomorph y)

end DefectTQFT
