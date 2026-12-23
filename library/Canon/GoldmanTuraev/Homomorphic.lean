/-
Homomorphic expansions of a planar surface.
-/
import Canon.GoldmanTuraev.Expansion

/-!
# Homomorphic expansions

A special expansion is homomorphic when it carries the framed cobracket of the surface to the
cobracket `δ^alg` of cyclic words.

## Main definitions

* `GoldmanTuraev.IsHomomorphicExpansion γ θ`.
-/

open scoped TensorProduct

noncomputable section

-- Quotients of tensor products of `Finsupp` modules need this depth, Mathlib's own default.
set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n}

/-- The expansion `θ` for the loops `γ` is **homomorphic**: it is special and the transferred framed
cobracket of the surface is the cobracket `δ^alg` of cyclic words, `δ⁺_θ = δ^alg`.

See more: akkn-goldman-turaev-lie p.32
Convention: a special expansion always carries the bracket of loops to the necklace bracket, so only the cobracket is asked for; it is compared on all pairs of cyclic words. -/
def IsHomomorphicExpansion (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n)) : Prop :=
  IsSpecialExpansion γ θ ∧
    ∃ f, IsInducedMap θ f ∧ CarriesFramedCobracket γ θ f divCobracket

end GoldmanTuraev

end
