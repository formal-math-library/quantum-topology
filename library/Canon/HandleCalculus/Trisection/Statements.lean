/-
Existence and stable uniqueness of trisections.
-/
import Canon.HandleCalculus.Trisection
import Canon.Manifold.OrientedManifold

/-!
# Statements on trisections

* `HandleCalculus.exists_isTrisection_and_stably_unique`: every closed connected oriented
  4-manifold has a trisection, and any two of its trisections agree after stabilisations.
-/

open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Existence and stable uniqueness of trisections** (Gay–Kirby).  A closed connected oriented
smooth 4-manifold has a trisection; and any two of its trisections, of any parameters, have
finitely repeated stabilisations which an orientation-preserving diffeomorphism of the manifold
carries to each other, the piece `c` to the piece `c` for each `c`.

Catalogue: qt-thm-w-step-trisections-exist-and-are-stably-unique -/
theorem exists_isTrisection_and_stably_unique (X : Manifold.OrientedManifold.{0} (𝓡 4))
    [CompactSpace X.carrier] [ConnectedSpace X.carrier] :
    (∃ (g : ℕ) (k : Fin 3 → ℕ) (T : Fin 3 → Set X.carrier), IsTrisection g k T) ∧
      ∀ (g g' : ℕ) (k k' : Fin 3 → ℕ) (T T' : Fin 3 → Set X.carrier),
        IsTrisection g k T → IsTrisection g' k' T' →
          ∃ U U' : Fin 3 → Set X.carrier,
            Relation.ReflTransGen (IsStabilisation X.orientation) T U ∧
            Relation.ReflTransGen (IsStabilisation X.orientation) T' U' ∧
            ∃ φ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X.carrier,
              X.orientation.Preserves X.orientation φ ∧ ∀ c, φ '' U c = U' c :=
  sorry

end HandleCalculus
