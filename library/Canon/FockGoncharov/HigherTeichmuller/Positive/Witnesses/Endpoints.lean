/-
The endpoints of the geodesics of a hyperbolic surface of finite area.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.FurtherNotions.HyperbolicHolonomy.FixedPoints

/-!
# Endpoints of a surface of finite area

Every hyperbolic structure of a surface has infinitely many endpoints of closed geodesics, whether
the surface is closed or has punctures.

## Main results

* `FurtherNotions.IsHyperbolicHolonomy.exists_deckGroup`: the deck transformations are values of the
  holonomy.
* `FurtherNotions.IsHyperbolicHolonomy.infinite_geodesicEndpoints`
-/

open scoped MatrixGroups UpperHalfPlane
open FockGoncharov

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] {x₀ : S} {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)}

/-- The deck transformations of the universal covering are values of the holonomy. -/
theorem IsHyperbolicHolonomy.exists_deckGroup (h₀ : IsHyperbolicHolonomy ρ₀) :
    ∃ p : C(ℍ, ↥(TopManifold.boundary 2 S)ᶜ), Teichmuller.IsFiniteAreaUniformization p ∧
      ∀ M ∈ WeilPetersson.deckGroup p, ∃ γ, ρ₀ γ = M := by
  obtain ⟨p, z₀, a, hp, hρ⟩ := h₀
  refine ⟨p, hp, fun M hM => ?_⟩
  let c : Path (M • z₀) z₀ := (PathConnectedSpace.joined _ _).somePath
  exact ⟨_, hρ M c ((c.map (continuous_subtype_val.comp p.continuous)).cast
    (congrArg Subtype.val (hM z₀)).symm rfl) hM fun t => rfl⟩

/-- **The endpoints are infinite in number**, for every hyperbolic structure of every surface. -/
theorem IsHyperbolicHolonomy.infinite_geodesicEndpoints (h₀ : IsHyperbolicHolonomy ρ₀) :
    (geodesicEndpoints ρ₀).Infinite := by
  obtain ⟨p, hp, hdeck⟩ := h₀.exists_deckGroup
  refine (infinite_attractingPoints hp).mono ?_
  rintro x ⟨M, hM, lam, v, hv, hlam, hMv, rfl⟩
  obtain ⟨γ, hγ⟩ := hdeck M hM
  exact ⟨γ, fun h => coe_ne_one_of_mulVec hv hlam hMv (by rw [← hγ, h, map_one]), M, lam, v, hv,
    hγ.symm, hlam, hMv, rfl⟩

end FurtherNotions
