/-
Complete hyperbolic structures by the developing map and by orbit spaces.
-/
import Canon.Hyperbolic.Manifold.DevelopingMap

/-!
# Completeness by the developing map and by orbit spaces

Thurston calls a hyperbolic 3-manifold complete when its developing map is a covering map. This file
states that every hyperbolic structure on a connected space `X` has a developing map and a holonomy,
and that it is complete exactly when the developing map identifies `X` with the orbit space of
hyperbolic 3-space by a group of isometries that acts freely and properly discontinuously.
-/

open Hyperbolic Topology

namespace ComparisonTheorems.Developing

universe u v w

/-- **A hyperbolic 3-manifold is complete exactly when it is an orbit space of `H³`.** Let `X` be a
connected space.

* Let `H` be a hyperbolic structure on `X`. Then `X` has a universal covering with any base point,
  and for every universal covering `p` and every chart at the image of its base point there is
  exactly one developing map that continues the chart.
* Every developing map `D` of `H` is a local homeomorphism. Near each point it is `g ∘ φ ∘ p` for
  some isometry `g`, where `φ` is any chart at the image of the point. It has exactly one holonomy
  `h`. Every other developing map on the same covering is `g ∘ D` for some isometry `g`.
* `D` is a covering map if and only if `H` is complete, that is, if and only if every developing map
  of `H`, on every universal covering, is a covering map. It is a covering map if and only if it is
  a homeomorphism, and if and only if there are a group `Γ` of isometries of `H³`, acting freely and
  properly discontinuously, and a homeomorphism from `X` onto `H³/Γ` such that `D` followed by the
  projection `H³ → H³/Γ → X` is `p`. For all such `Γ` the image of the holonomy is `Γ`.
* So `X` has a complete hyperbolic structure if and only if it is homeomorphic to `H³/Γ` for such a
  group `Γ`. Conversely, every space `Y` homeomorphic to such an orbit space is connected, the local
  inverses of the projection `H³ → Y` are the charts of a hyperbolic structure on `Y`, and this
  structure is complete.

Catalogue: qt-thm-w-std-bridge-1-1-complete-structure
First proved or stated (we believe): Killing (1891), Ueber die Clifford-Klein'schen Raumformen; Hopf (1926), Zum Clifford-Kleinschen Raumproblem. -/
theorem isComplete_iff_orbitSpace {X : Type u} [TopologicalSpace X] [ConnectedSpace X] :
    (∀ H : HyperbolicStructure X,
      (∀ x₀ : X, ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, X)) (e₀ : E),
        IsUniversalCovering p e₀ x₀) ∧
      ∀ {E : Type v} [TopologicalSpace E] (p : C(E, X)) (e₀ : E),
        IsUniversalCovering p e₀ (p e₀) → ∀ φ₀ : ChartAt H (p e₀),
          ∃! D : E → H3, IsDevelopingMap H p e₀ φ₀ D) ∧
    (∀ (H : HyperbolicStructure X) {E : Type v} [TopologicalSpace E] (p : C(E, X)) (e₀ : E)
      (φ₀ : ChartAt H (p e₀)) (D : E → H3), IsDevelopingMap H p e₀ φ₀ D →
        IsLocalHomeomorph D ∧
        (∀ (e : E) (φ : ChartAt H (p e)), ∃ g : H3 ≃ᵢ H3,
          ∀ᶠ e' in 𝓝 e, D e' = g (φ.chart (p e'))) ∧
        (∃! h, IsHolonomy H p D h) ∧
        (∀ (e₁ : E) (φ₁ : ChartAt H (p e₁)) (D₁ : E → H3), IsDevelopingMap H p e₁ φ₁ D₁ →
          ∃ g : H3 ≃ᵢ H3, D₁ = g ∘ D) ∧
        (IsCoveringMap D ↔ IsComplete H) ∧
        (IsCoveringMap D ↔ IsHomeomorph D) ∧
        (IsCoveringMap D ↔ ∃ S : CompleteStructure X, projection S ∘ D = p) ∧
        ∀ S : CompleteStructure X, projection S ∘ D = p → ∀ h, IsHolonomy H p D h →
          h.range = S.Γ) ∧
    ((∃ H : HyperbolicStructure X, IsComplete H) ↔ Nonempty (CompleteStructure X)) ∧
    ∀ {Y : Type w} [TopologicalSpace Y] (S : CompleteStructure Y), ConnectedSpace Y ∧
      ∃ H : HyperbolicStructure Y,
        {φ : OpenPartialHomeomorph Y H3 | ∀ y ∈ φ.source, projection S (φ y) = y} = H.atlas ∧
          IsComplete H := sorry

end ComparisonTheorems.Developing
