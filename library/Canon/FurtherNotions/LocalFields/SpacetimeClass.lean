/-
Classes of spacetimes with structure, with their boundaries, bordisms and gluings.
-/
import Canon.Bordism.Unoriented.Gluing

/-!
# Classes of spacetimes

The spacetimes of a field theory are manifolds of one dimension, which may carry structure such as
an orientation, a metric or a volume form.  A class of spacetimes says which manifolds with which
structure these are, which closed manifolds of one dimension less can bound them, and which of
them are bordisms that can be glued.

## Main definitions

* `FurtherNotions.SpacetimeClass m`: a class of spacetimes of dimension `m + 1`.
-/

open scoped Manifold ContDiff

universe w

namespace FurtherNotions

/-- A **class of spacetimes** of dimension `m + 1`.

* The spacetimes are smooth manifolds, with or without boundary, compact or not, which may carry
  structure, such as an orientation or a metric.
* The boundaries are closed manifolds of dimension `m`, which may carry structure too.
* A bordism from `Y₀` to `Y₁` is a compact spacetime whose boundary is identified with `Y₀ ⊔ Y₁`:
  its manifold is that of a bordism of manifolds from `Y₀` to `Y₁`.
* A gluing `g : Gluing X X' Z` presents the bordism `Z` as composed of `X` and `X'` along the
  boundary between them, by the inclusions `left g` and `right g` of the two pieces.  Any two
  composable bordisms can be glued.

See more: freed-remarks-chern-simons p.8
See more: freed-remarks-chern-simons p.9
Convention: manifolds are smooth, of dimension `n = m + 1 ≥ 1`. The arrow of time of a boundary is given by the collar that each bordism has there. Structure, such as a metric, is glued too, so a gluing is data; a composite of two bordisms is any bordism glued from them. -/
structure SpacetimeClass (m : ℕ) where
  /-- The spacetimes. -/
  Spacetime : Type w
  /-- The set of points of a spacetime. -/
  carrier : Spacetime → Type
  [topologicalSpace (X : Spacetime) : TopologicalSpace (carrier X)]
  [t2Space (X : Spacetime) : T2Space (carrier X)]
  [secondCountableTopology (X : Spacetime) : SecondCountableTopology (carrier X)]
  [chartedSpace (X : Spacetime) : ChartedSpace (EuclideanHalfSpace (m + 1)) (carrier X)]
  [isManifold (X : Spacetime) : IsManifold (𝓡∂ (m + 1)) ∞ (carrier X)]
  /-- The boundaries: closed manifolds of dimension `m` with the structure that they carry. -/
  Boundary : Type w
  /-- The closed manifold under a boundary. -/
  manifold : Boundary → Unoriented.BordismB.ClosedManifold m
  /-- The bordisms between two boundaries. -/
  Bordism : Boundary → Boundary → Type w
  /-- The spacetime of a bordism. -/
  spacetime {Y₀ Y₁ : Boundary} : Bordism Y₀ Y₁ → Spacetime
  /-- The bordism of manifolds under a bordism. -/
  bordism {Y₀ Y₁ : Boundary} : Bordism Y₀ Y₁ → Unoriented.BordismB (manifold Y₀) (manifold Y₁)
  /-- The manifold of a bordism is that of its spacetime. -/
  diffeomorph {Y₀ Y₁ : Boundary} (X : Bordism Y₀ Y₁) :
    (bordism X).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ carrier (spacetime X)
  /-- The ways in which a bordism is composed of two others. -/
  Gluing {Y₀ Y₁ Y₂ : Boundary} : Bordism Y₀ Y₁ → Bordism Y₁ Y₂ → Bordism Y₀ Y₂ → Type
  /-- The inclusion of the first piece of a gluing. -/
  left {Y₀ Y₁ Y₂ : Boundary} {X : Bordism Y₀ Y₁} {X' : Bordism Y₁ Y₂} {Z : Bordism Y₀ Y₂} :
    Gluing X X' Z → (bordism X).carrier → (bordism Z).carrier
  /-- The inclusion of the second piece of a gluing. -/
  right {Y₀ Y₁ Y₂ : Boundary} {X : Bordism Y₀ Y₁} {X' : Bordism Y₁ Y₂} {Z : Bordism Y₀ Y₂} :
    Gluing X X' Z → (bordism X').carrier → (bordism Z).carrier
  /-- The two pieces are glued along the closed manifold between them. -/
  isGluing {Y₀ Y₁ Y₂ : Boundary} {X : Bordism Y₀ Y₁} {X' : Bordism Y₁ Y₂} {Z : Bordism Y₀ Y₂}
    (g : Gluing X X' Z) :
    Unoriented.BordismB.IsGluing (bordism X) (bordism X') (bordism Z) (left g) (right g)
  /-- Composable bordisms can be glued. -/
  exists_gluing {Y₀ Y₁ Y₂ : Boundary} (X : Bordism Y₀ Y₁) (X' : Bordism Y₁ Y₂) :
    ∃ Z : Bordism Y₀ Y₂, Nonempty (Gluing X X' Z)

end FurtherNotions
