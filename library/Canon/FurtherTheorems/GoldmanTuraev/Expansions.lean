/-
The exponential expansion of a planar surface and its composites with tangential automorphisms.
-/
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.GoldmanTuraev.Bridge.Exponential

/-!
# The exponential expansion and the expansions of tangential automorphisms

The fundamental group of a planar surface with `n` holes is free on a standard system of loops
`γ₁, …, γₙ`.  The simplest expansion sends `γᵢ` to `e^{xᵢ}`; the others that are used for the
Kashiwara–Vergne problem arise from it by tangential automorphisms of the series.

## Main definitions

* `FurtherTheorems.GoldmanTuraev.exponentialExpansion K hγ`: the expansion `θ^exp` with `γᵢ ↦ e^{xᵢ}`.
* `FurtherTheorems.GoldmanTuraev.tangentialExpansion hγ u`: the expansion `θ_F = F⁻¹ ∘ θ^exp` of
  `F = exp u`.
-/

noncomputable section

namespace FurtherTheorems.GoldmanTuraev

open KV _root_.GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

/-- The **exponential expansion** `θ^exp` of a planar surface for a standard system of loops
`γ₁, …, γₙ`: the homomorphism from the fundamental group, which is free on these loops, to series in
`x₁, …, xₙ` that sends `γᵢ` to `e^{xᵢ}`.

See more: akkn-goldman-turaev-lie p.27 -/
def exponentialExpansion (K : Type*) [Field K] [CharZero K] (hγ : P.IsStandardSystem γ) :
    P.Pi →* Ass K (Fin n) :=
  thetaExp.comp (MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1).symm.toMonoidHom

/-- The **expansion of a tangential automorphism** `F = exp u` of the series: the composite
`θ_F = F⁻¹ ∘ θ^exp`, which sends the loop `γᵢ` to `F⁻¹(e^{xᵢ})`.

See more: akkn-goldman-turaev-lie p.30
Convention: an element `F = exp u` of `TAut(Lₙ)` is given by the tuple `u` of Lie series; it acts on series as `tanExp u`, and its inverse as `tanExp (-u)`. -/
def tangentialExpansion {K : Type*} [Field K] [CharZero K] (hγ : P.IsStandardSystem γ)
    (u : ↥(tangentialDerivations K n)) : P.Pi →* Ass K (Fin n) where
  toFun α := tanExp (-u.1) (exponentialExpansion K hγ α)
  map_one' := by rw [map_one, tanExp_apply_one]
  map_mul' _ _ := by rw [map_mul, tanExp_mul]

end FurtherTheorems.GoldmanTuraev

end
