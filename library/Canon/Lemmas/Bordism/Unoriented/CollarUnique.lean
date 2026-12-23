/-
Unoriented bordisms which are diffeomorphic compatibly with the parametrisations of their
boundaries are equivalent.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.Bordism.CollarUnique

/-!
# Uniqueness of collars, for unoriented bordisms

The relation `BordismB.Equiv` asks a diffeomorphism of bordisms to respect the collars near the
boundary.  By the uniqueness of collars (`Manifold.exists_diffeomorph_comp_collar_eq`) it holds
as soon as some diffeomorphism respects the parametrisations of the boundary alone: the source's
diffeomorphisms of bordisms, compatible with the identifications of the boundaries with the
disjoint union of the two ends, give the same classes.

## Main results

* `BordismB.equiv_of_boundary`, `BordismB.equiv_iff_exists_boundary`: equivalence of bordisms from
  agreement on the boundary.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- **Bordisms are equivalent as soon as they are diffeomorphic compatibly with the boundary
parametrisations.**  If a diffeomorphism `ψ` between two bordisms from `M` to `N` carries the
incoming end to the incoming end and the outgoing end to the outgoing end,
`ψ (W.inCollar (0, x)) = W'.inCollar (0, x)` and `ψ (W.outCollar (0, y)) = W'.outCollar (0, y)`,
then the bordisms are equivalent: some other such diffeomorphism respects the collars near the
boundary.  This is the uniqueness of collars. -/
theorem equiv_of_boundary {W W' : BordismB M N}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hin : ∀ x : M.carrier, ψ (W.inCollar (Manifold.halfLineMk 0, x)) =
      W'.inCollar (Manifold.halfLineMk 0, x))
    (hout : ∀ y : N.carrier, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
      W'.outCollar (Manifold.halfLineMk 0, y)) : W.Equiv W' := by
  -- straighten the in-collar
  obtain ⟨Φ₁, ε₁, hε₁, hΦ₁, hΦ₁fix, -⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := ψ ∘ W.inCollar) (c' := W'.inCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (W.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_inCollar) W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    hin
  -- then the out-collar, which the first step has not moved along the end
  have hout' : ∀ y : N.carrier, (Φ₁ ∘ ψ ∘ W.outCollar) (Manifold.halfLineMk 0, y) =
      W'.outCollar (Manifold.halfLineMk 0, y) := by
    intro y
    change Φ₁ (ψ (W.outCollar (Manifold.halfLineMk 0, y))) = _
    rw [hout y]
    exact hΦ₁fix _ fun ⟨p, hp⟩ => W'.inCollar_ne_outCollar p _ hp
  obtain ⟨Φ₂, ε₂, hε₂, hΦ₂, hΦ₂fix, -⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := Φ₁ ∘ ψ ∘ W.outCollar) (c' := W'.outCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
        (W.isLocalDiffeomorph_outCollar p) (ψ.isLocalDiffeomorph _)) (Φ₁.isLocalDiffeomorph _))
    (Φ₁.injective.comp (ψ.injective.comp W.injective_outCollar))
    W'.isLocalDiffeomorph_outCollar W'.injective_outCollar hout'
  refine ⟨ψ.trans (Φ₁.trans Φ₂), ⟨ε₁, hε₁, fun p hp => ?_⟩, ⟨ε₂, hε₂, fun p hp => ?_⟩⟩
  · change Φ₂ (Φ₁ (ψ (W.inCollar p))) = W'.inCollar p
    have h1 : Φ₁ (ψ (W.inCollar p)) = W'.inCollar p := hΦ₁ p hp
    rw [h1]
    exact hΦ₂fix _ fun ⟨q, hq⟩ => W'.inCollar_ne_outCollar p q hq.symm
  · exact hΦ₂ p hp

/-- Two bordisms are equivalent exactly when some diffeomorphism between them is compatible with
the parametrisations of the boundary: it carries `W.inCollar (0, x)` to `W'.inCollar (0, x)` and
`W.outCollar (0, y)` to `W'.outCollar (0, y)`. -/
theorem equiv_iff_exists_boundary {W W' : BordismB M N} :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      (∀ x : M.carrier, ψ (W.inCollar (Manifold.halfLineMk 0, x)) =
        W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y : N.carrier, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) := by
  constructor
  · rintro ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    exact ⟨ψ, fun x => hin _ (by
      change Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
      rw [h0]
      exact hε), fun y => hout _ (by
      change Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ
      rw [h0]
      exact hδ)⟩
  · rintro ⟨ψ, hin, hout⟩
    exact equiv_of_boundary ψ hin hout

end BordismB

end

end Unoriented
