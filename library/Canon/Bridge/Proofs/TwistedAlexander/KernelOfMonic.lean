/-
Monic twisted Alexander polynomials of full breadth give a finitely generated kernel.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Bridge.Proofs.TwistedAlexander.BoundaryClass
import Canon.Bridge.Proofs.TwistedAlexander.ClosedSurfaceSplitting
import Canon.Bridge.Proofs.TwistedAlexander.DegenerateSurface
import Canon.Bridge.Proofs.TwistedAlexander.NormSurfaceSplitting
import Canon.Bridge.Proofs.TwistedAlexander.SymmetryTwisted
import Canon.Lemmas.TwistedAlexander.Detection.SplittingConditions
import Canon.Lemmas.TwistedAlexander.Detection.SplittingKernel
import Canon.Lemmas.TwistedAlexander.Detection.SurfaceRank
import Canon.Manifold3.ThurstonNormOfHom
import Canon.TwistedAlexander.Divisibility

/-!
# The kernel of a class with monic polynomials of full breadth

Let `ψ` map the residually finite group of a compact oriented 3-manifold `N` onto the integers,
let its twisted Alexander polynomials for finite groups be monic and of
breadth `|G| ‖ψ‖ + (1 + b₃) div ψ_α`.  The group splits along a connected norm-minimising
surface.  The polynomials are symmetric by duality.  If the surface is a sphere or a disc, `ψ` is injective; otherwise the breadth is the one that
the rank of the covers of the surface asks for, so the push-offs satisfy the conditions at every
finite quotient and the kernel is the finitely generated group of the surface.

## Main results

* `TwistedAlexanderB.fg_ker_of_isMonic_and_breadth`: the kernel of `ψ` is finitely generated.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff LaurentPolynomial

namespace TwistedAlexanderB

open Canon Detection

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **The kernel is finitely generated** when the twisted Alexander polynomials for finite groups
are monic and of breadth `|G| ‖ψ‖ + (1 + b₃) div ψ_α` and the group is residually finite. -/
theorem fg_ker_of_isMonic_and_breadth (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ}
    (τ : Manifold3.BoundaryTori N k)
    [Group.ResiduallyFinite (FundamentalGroup N x₀)]
    {ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hψ : Surjective ψ)
    (h : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder ψ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * Manifold3.thurstonNormOfHom ψ +
            ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
              (ψ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    ψ.ker.FG := by
  have hΔ : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder ψ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ ≠ 0 :=
    fun G _ _ α hα => by
      obtain ⟨Δ, hΔ, -, hbr⟩ := h G α hα
      refine ⟨Δ, hΔ, ?_⟩
      rintro rfl
      simp [LaurentPolynomial.breadth] at hbr
      exact WithBot.bot_ne_coe hbr
  obtain ⟨C, c, b, m, g, n, p, q, j, t, hC, hCc, hcompl, hinj, hdual, hnorm, htype, hchi, -,
    hp, hq, -, hs, hB, hA, hfree, -⟩ := exists_norm_surface_splitting o hψ hΔ
  have hψ1 : ψ ≠ 1 := by
    rintro rfl
    obtain ⟨γ, hγ⟩ := hψ (Multiplicative.ofAdd 1)
    exact one_ne_zero (congrArg Multiplicative.toAdd hγ).symm
  by_cases hdeg : g = 0 ∧ n ≤ 1
  · obtain ⟨rfl, hn⟩ := hdeg
    have : PathConnectedSpace C := htype.pathConnectedSpace
    rw [ker_eq_bot_of_isOfType_zero hψ1 hΔ hC (isPathConnected_iff_pathConnectedSpace.2 this)
      hcompl htype hn]
    exact ⟨∅, by simp⟩
  -- the conditions
  have hm : (m : ℤ) = 2 * (g : ℤ) + n - 2 := by
    unfold Surface.chiMinusOfType at hchi
    omega
  have hcond := hs.conditions hp hq (2 * (g : ℤ) + n - 2)
    (if n = 0 then 2 else 1 : ℤ)
    (fun Q _ _ γ hγ => exists_rank_of_surface htype c (MulEquiv.refl _) Q γ hγ)
    fun G _ _ α hα => by
      obtain ⟨Δ, hΔ', hmon, hbr⟩ := h G α hα
      refine ⟨Δ, (isModuleOrder_leftRegular_iff_isOrderB_regularRep ψ α Δ).1 hΔ',
        hmon, isMonic_invert_of_boundaryTori o τ hψ1 α hα hΔ' hmon, ?_⟩
      rw [hnorm, ← Nat.cast_mul, ← Nat.cast_add, ← WithBot.map_coe Nat.cast] at hbr
      rw [WithBot.map_injective Nat.cast_injective hbr, WithBot.map_coe,
        (surface_boundary_and_bettiNumber_three o τ hψ hΔ hC hdual htype).2, ← hm]
      congr 1
      push_cast
      split_ifs <;> ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hs.fg_ker_of_closedSurface htype c hcond
  · obtain ⟨e⟩ := hfree hn
    have : IsFreeGroup (FundamentalGroup C c) := IsFreeGroup.ofMulEquiv e.symm
    exact hs.fg_ker_of_conditions hcond

end TwistedAlexanderB

end
