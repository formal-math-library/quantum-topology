/-
The quantum field theory of Blanchet, Habegger, Masbaum and Vogel of `θ_p`:
statement.
-/
import Canon.WRT.TQFT
import Canon.Bordism.ExtendedTQFT
import Canon.Skein.Module
import Canon.Manifold3.Handlebody
import Canon.Export.TQFT.ClosedInvariant
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The field theory of `θ_p`

* `Export.exists_bhmv_tqft_of`: `θ_p` is well defined and its universal construction is a field
  theory with finite-dimensional spaces.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB

namespace Export

/-- The field theory of `θ_p`.

Let `p ≥ 3` and let `A` be a primitive root of unity of order `2p`.  Then:

* every closed weighted 3-manifold with a framed link has exactly one value of `θ_p`, and there is
  exactly one admissible invariant, `θ_p`;
* every space `V_p(S)` of the universal construction of `θ_p` has finite dimension;
* these spaces carry a field theory with framed links in which the map of a bordism sends the
  vector of a filling to the vector of the glued filling, disjoint unions go to tensor products,
  and the vector of a closed manifold goes to its value of `θ_p`;
* the skein module of a filling that is a handlebody maps onto `V_p(S)` by `L ↦ [H, L]`;
* `V_p(S)` has a sesquilinear form given by `θ_p` of the double.

Catalogue: qt-thm-w-export-exists-bhmv-tqft-of
Convention: the surgery axiom is not a hypothesis, being a theorem about `θ_p`; weights and Lagrangians as in Walker's form; surfaces `empty` are surfaces without points; the further compatibilities of the field theory are taken to be the tensor, handlebody and form clauses. -/
theorem exists_bhmv_tqft_of (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    (∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
        (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
        ∃! z : ℂ, WRT.IsExtendedValue p A X L z) ∧
    (∃! θ : LinkedClosedManifold → ℂ, IsAdmissibleInvariant p hp A hA θ) ∧
    ∀ θ : LinkedClosedManifold → ℂ, IsAdmissibleInvariant p hp A hA θ →
      (∀ S : ExtendedSurface, Module.Finite ℂ (invariantSpace θ S)) ∧
      (∃ Z : ExtendedLinkTQFT (invariantSpace θ),
        (∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
            (LW : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (E : ExtendedSurface)
            [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
            (LM : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB E S')
            (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
            (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
            (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
            M.IsGluing W X j₁ j₂ →
            (LX : Set X.toBordismB.carrier) =
              j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier) →
            Z.linkMap W LW (invariantVector θ M LM) = invariantVector θ X LX) ∧
        (∀ (S S' E E' : ExtendedSurface) [IsEmpty E.surface.carrier]
            [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
            (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (M' : ExtendedBordismB E' S')
            (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
            (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
            (L'' : Set (M.sum M').toBordismB.carrier) =
              Sum.inl '' (L : Set M.toBordismB.carrier) ∪
                Sum.inr '' (L' : Set M'.toBordismB.carrier) →
            Z.tensor S S' (invariantVector θ M L ⊗ₜ[ℂ] invariantVector θ M' L') =
              invariantVector θ (M.sum M') L'') ∧
        ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier]
          (X : ExtendedBordismB E ExtendedSurface.empty)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
          Z.unit (invariantVector θ X L) = θ (LinkedClosedManifold.of X L)) ∧
      (∀ (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S) (g : ℕ),
        Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g) →
        ∃ f : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ] invariantSpace θ S,
          Function.Surjective f ∧
          ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
            f (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = invariantVector θ H L) ∧
      ∀ S : ExtendedSurface,
        ∃ B : invariantSpace θ S →ₗ[ℂ] invariantSpace θ S →ₗ⋆[ℂ] ℂ,
          ∀ (E₁ E₂ : ExtendedSurface) [IsEmpty E₁.surface.carrier] [IsEmpty E₂.surface.carrier]
            (M₁ : ExtendedBordismB E₁ S)
            (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.toBordismB.carrier)
            (M₂ : ExtendedBordismB E₂ S)
            (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.toBordismB.carrier)
            (X : ExtendedBordismB E₁ E₂) (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
            (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
            (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
            M₁.IsGluing M₂.reverse X j₁ j₂ →
            (L : Set X.toBordismB.carrier) =
              j₁ '' (L₁ : Set M₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set M₂.toBordismB.carrier) →
            B (invariantVector θ M₁ L₁) (invariantVector θ M₂ L₂) =
              θ (LinkedClosedManifold.of X L) :=
  sorry

end Export
