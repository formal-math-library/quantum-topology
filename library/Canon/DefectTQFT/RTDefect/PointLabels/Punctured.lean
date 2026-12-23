/-
Surfaces with marked points at the vertices of decorated complexes.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.DGGPR.DecoratedSurface

/-!
# Surfaces with punctures at the vertices of a complex

A decorated complex that triangulates a closed oriented surface turns some of its vertices into
marked points of the surface.  A decoration of such a vertex names an object, the next vertex in the
direction of the tangent vector, and a sign.

## Main definitions

* `Supplements.PointsAlong T m a b`: the tangent vector of the marked point `m` is the direction
  of an edge.
* `Supplements.IsPunctured R S decorations`: the surface `R` is triangulated by `S` and has
  marked points with the given decorations.
-/

open AbstractSimplicialComplex BordismB DGGPR
open scoped Manifold

universe u

namespace Supplements

variable {A : Type u}

/-- The marked point `m` of a triangulated surface lies at the vertex `a`, and its tangent vector is
the velocity there of the edge from `a` to `b`. -/
def PointsAlong {F : ClosedOrientedManifold 2} (T : TriangulationB F.carrier) (m : MarkedPoint A F)
    (a b : Fin T.numVertices) : Prop :=
  ∃ c : ℝ → F.carrier, c 0 = m.pt ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ y : ↥(⋃ s ∈ T.faces, closedFace s),
      (y : Fin T.numVertices → ℝ) = Pi.single a (1 - t) + Pi.single b t ∧
        T.toHomeomorph y = c t) ∧
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) c (Set.Icc 0 1) 0
      (ContinuousLinearMap.toSpanSingleton ℝ m.vec)

/-- The surface `R` is triangulated by the complex `S`, and its marked points have the decorations
`(p, X, v, ε)`: a vertex `p`, an object `X`, the next vertex `v` in the direction of the tangent
vector and a sign. -/
def IsPunctured {L : Fin 4 → Type u} (R : DecoratedSurface A)
    (S : DefectTQFT.StratifiedComplex L 1) (decorations : Set (ℕ × A × ℕ × Bool)) : Prop :=
  ∃ (T : TriangulationB R.surface.carrier) (name : Fin T.numVertices → ℕ),
    DefectTQFT.RTDefect.IsRealisation S T name R.surface.orientation 2 ∧
    ∀ m, m ∈ R.marks ↔ ∃ a b, (name a, m.colour, name b, m.positive) ∈ decorations ∧
      PointsAlong T m a b

end Supplements
