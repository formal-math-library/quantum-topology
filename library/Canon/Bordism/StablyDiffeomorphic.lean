/-
Stable diffeomorphism of four-dimensional bordisms.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Ends
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.ConnectedSum

/-!
# Stably diffeomorphic bordisms

Two bordisms of dimension four between the same closed 3-manifolds are stably diffeomorphic when
they become diffeomorphic, as bordisms, after connected sums with the same number of copies of
`S² × S²` in their interiors.

## Main definitions

* `BordismB.IsInteriorSum S W W'`: `W'` is `W # S`, the sum formed in the interior of `W`.
* `BordismB.IsStabilisation n W W'`: `W'` is `W # n(S² × S²)`.
* `BordismB.IsStablyDiffeomorphic W W'`: some stabilisations by equally many copies agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {A B : ClosedOrientedManifold 3}

/-- The bordism `W'` is an oriented connected sum of `W` with the closed 4-manifold `S`, formed
away from the ends: the data are those of `Manifold3.IsConnectedSum`, and the map of `W` minus
the centre of the ball carries the two ends of `W` to those of `W'`, each point to the point with
the same name. -/
def IsInteriorSum (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (W W' : BordismB A B) : Prop :=
  ∃ (i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier) (i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier)
    (j₁ : W.carrier → W'.carrier) (j₂ : S.carrier → W'.carrier),
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₁ ∧ Function.Injective i₁ ∧
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₂ ∧ Function.Injective i₂ ∧
    (∃ o : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Preserves W.orientation i₁ ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses
          S.orientation i₂) ∧
    IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ {i₁ 0}ᶜ ∧ Set.InjOn j₁ {i₁ 0}ᶜ ∧
    IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ j₂ {i₂ 0}ᶜ ∧ Set.InjOn j₂ {i₂ 0}ᶜ ∧
    (∀ x, x ≠ i₁ 0 → W.orientation.PreservesAt W'.orientation j₁ x) ∧
    (∀ y, y ≠ i₂ 0 → S.orientation.PreservesAt W'.orientation j₂ y) ∧
    j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = Set.univ ∧
    j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 →
      j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) ∧
    (∀ a, j₁ (W.inEnd a) = W'.inEnd a) ∧ ∀ b, j₁ (W.outEnd b) = W'.outEnd b

/-- The bordism `W'` is a connected sum of `W` with one copy of `S² × S²`, formed away from the
ends: an interior sum (`BordismB.IsInteriorSum`) with a closed oriented 4-manifold diffeomorphic
to `S² × S²` by a map preserving orientation. -/
def IsSphereProductSum (W W' : BordismB A B) : Prop :=
  ∃ (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    S.orientation.Preserves ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2))
      ψ ∧ IsInteriorSum S W W'

/-- The bordism `W'` is `W # n(S² × S²)`, connected sums in the interior: it is obtained from `W`
by `n` successive such sums, up to diffeomorphism of bordisms. -/
def IsStabilisation : ℕ → BordismB A B → BordismB A B → Prop
  | 0, W, W' => W.Equiv W'
  | n + 1, W, W' => ∃ V, IsStabilisation n W V ∧ V.IsSphereProductSum W'

/-- Two compact oriented bordisms `W`, `W'` of dimension four between the same closed 3-manifolds
are **`S² × S²`-stably diffeomorphic** if for some `n ≥ 0` their `n`-fold connected sums with
`S² × S²`, taken in the interiors, are diffeomorphic as bordisms, by an orientation-preserving
diffeomorphism compatible with the identifications of the ends.  It need not respect the collars, by
`BordismB.isStablyDiffeomorphic_iff_exists_diffeomorph`.  For connected bordisms it does not depend
on the balls: for some `n` all such sums are equivalent
(`BordismB.isStablyDiffeomorphic_iff_forall_equiv`).

See more: reutter-semisimple-4-dimensional p.2
Convention: the source has connected bordisms, where balls do not matter; for others any balls are allowed and statements ask connectedness; a diffeomorphism is `BordismB.Equiv`, respecting collars near the boundary, and the sums fix the ends only, which by uniqueness of collars gives one class. -/
def IsStablyDiffeomorphic (W W' : BordismB A B) : Prop :=
  ∃ (n : ℕ) (V V' : BordismB A B),
    IsStabilisation n W V ∧ IsStabilisation n W' V' ∧ V.Equiv V'

end BordismB
