import Canon.Bordism.TQFT
import Canon.DefectTQFT.Orbifold.Triangulation

/-!
# Ordered triangulations of disjoint unions

An ordered triangulation of a disjoint union of two closed manifolds restricts to one of each
part, whose vertices keep their order.

## Main definitions

* `DefectTQFT.OrderedTriangulation.IsSum`: a triangulation of a disjoint union made of two.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold

noncomputable section

namespace DefectTQFT

variable {m : ℕ}

/-- The ordered triangulation `τ` of the disjoint union of `X` and `Y` restricts to `τ₁` and `τ₂`
on the two parts, through maps of vertices that keep the order: every point of a part is a point
of it with the same coordinates. -/
def OrderedTriangulation.IsSum {X Y : BordismB.ClosedOrientedManifold m}
    (τ : OrderedTriangulation (X ⊗ Y)) (τ₁ : OrderedTriangulation X)
    (τ₂ : OrderedTriangulation Y)
    (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
    (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices) : Prop :=
  StrictMono f₁ ∧ StrictMono f₂ ∧
  (∀ y : τ₁.toTriangulation.complex.stdRealization,
    ∃ y' : τ.toTriangulation.complex.stdRealization,
      (∀ v, (y' : Fin τ.toTriangulation.numVertices → ℝ) (f₁ v) =
        (y : Fin τ₁.toTriangulation.numVertices → ℝ) v) ∧
      τ.toTriangulation.toHomeomorph y' = Sum.inl (τ₁.toTriangulation.toHomeomorph y)) ∧
  ∀ y : τ₂.toTriangulation.complex.stdRealization,
    ∃ y' : τ.toTriangulation.complex.stdRealization,
      (∀ v, (y' : Fin τ.toTriangulation.numVertices → ℝ) (f₂ v) =
        (y : Fin τ₂.toTriangulation.numVertices → ℝ) v) ∧
      τ.toTriangulation.toHomeomorph y' = Sum.inr (τ₂.toTriangulation.toHomeomorph y)

namespace OrderedTriangulation.IsSum

variable {X Y : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation (X ⊗ Y)}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

theorem strictMono_left (h : τ.IsSum τ₁ τ₂ f₁ f₂) : StrictMono f₁ := h.1

theorem strictMono_right (h : τ.IsSum τ₁ τ₂ f₁ f₂) : StrictMono f₂ := h.2.1

theorem exists_left (h : τ.IsSum τ₁ τ₂ f₁ f₂) (y : τ₁.toTriangulation.complex.stdRealization) :
    ∃ y' : τ.toTriangulation.complex.stdRealization,
      (∀ v, (y' : Fin τ.toTriangulation.numVertices → ℝ) (f₁ v) =
        (y : Fin τ₁.toTriangulation.numVertices → ℝ) v) ∧
      τ.toTriangulation.toHomeomorph y' = Sum.inl (τ₁.toTriangulation.toHomeomorph y) :=
  h.2.2.1 y

theorem exists_right (h : τ.IsSum τ₁ τ₂ f₁ f₂) (y : τ₂.toTriangulation.complex.stdRealization) :
    ∃ y' : τ.toTriangulation.complex.stdRealization,
      (∀ v, (y' : Fin τ.toTriangulation.numVertices → ℝ) (f₂ v) =
        (y : Fin τ₂.toTriangulation.numVertices → ℝ) v) ∧
      τ.toTriangulation.toHomeomorph y' = Sum.inr (τ₂.toTriangulation.toHomeomorph y) :=
  h.2.2.2 y

end OrderedTriangulation.IsSum

end DefectTQFT

end
