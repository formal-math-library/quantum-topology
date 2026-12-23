/-
Monic twisted Alexander polynomials of full breadth make a knot fibred.
-/
import Canon.Bridge.Proofs.TwistedAlexander.KnotFibredOfKernel
import Canon.Lemmas.LaurentPolynomial.AssociatedMonic
import Canon.Lemmas.TwistedAlexander.Detection.KnotSymmetry
import Canon.Lemmas.TwistedAlexander.Detection.KnotSplitting
import Canon.Lemmas.TwistedAlexander.Detection.SplittingConditions
import Canon.Lemmas.TwistedAlexander.Detection.SplittingKernel

/-!
# Fibred knots from monic twisted Alexander polynomials

Let the group of the exterior of a knot be residually finite and let its twisted Alexander
polynomials for finite groups be monic of breadth `|G| (2 g(K) - 1) + div φ_α`; they are symmetric,
so the bottom coefficient is a unit as well.
The group splits along a least genus Seifert surface, the conditions hold at every finite
quotient, so the kernel of `φ` is finitely generated and the knot is fibred.

* `TwistedAlexanderB.isFibred_of_isMonic_and_breadth`: the criterion.
* `TwistedAlexanderB.isFibred_iff_isMonic_and_breadth_of_residuallyFinite`: the equivalence.
-/

open scoped Manifold LaurentPolynomial

namespace TwistedAlexanderB

open Detection

/-- **Detection for knots with residually finite group.** -/
theorem isFibred_of_isMonic_and_breadth
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (x₀ : T.exterior) [Group.ResiduallyFinite (FundamentalGroup T.exterior x₀)]
    (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ) (hφ : Subgroup.zpowers φ = ⊤)
    (hcond : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup T.exterior x₀ →* G),
      Function.Surjective α →
        ∃ Δ : LaurentPolynomial ℤ,
          IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
            ((Nat.card G * (2 * Knot.genus K - 1) + (φ.comp α.ker.subtype).divisibility : ℤ) :
              WithBot ℤ)) :
    Knot.IsFibred K := by
  obtain ⟨B, _, p, m, j, t, hs, hp, hm, -, hB, -⟩ :=
    exists_isSplitting_of_isMonic T x₀ φ hφ hcond
  refine isFibred_of_fg_ker T x₀ φ hφ (hs.fg_ker_of_conditions
    (hs.conditions hp hm _ 1
      (exists_rank_of_freeGroup (FreeGroup.freeGroupCongr finSumFinEquiv.symm))
      fun G _ _ α hα => ?_))
  obtain ⟨Δ, hΔ, hmon, hbr⟩ := hcond G α hα
  refine ⟨Δ, (isModuleOrder_leftRegular_iff_isOrderB_regularRep φ α Δ).1 hΔ, hmon,
    hmon.of_associated (associated_invert_of_knot T x₀ φ hφ G α hα hΔ).symm, ?_⟩
  rw [hbr, two_mul, Nat.cast_add, one_mul]

/-- **The criterion of Friedl and Vidussi for a knot with residually finite group.** -/
theorem isFibred_iff_isMonic_and_breadth_of_residuallyFinite
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (x₀ : T.exterior) [Group.ResiduallyFinite (FundamentalGroup T.exterior x₀)]
    (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ) (hφ : Subgroup.zpowers φ = ⊤) :
    Knot.IsFibred K ↔
      ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup T.exterior x₀ →* G),
        Function.Surjective α →
        ∃ Δ : LaurentPolynomial ℤ,
          IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
            ((Nat.card G * (2 * Knot.genus K - 1) + (φ.comp α.ker.subtype).divisibility : ℤ) :
              WithBot ℤ) :=
  ⟨fun hK G _ _ α hα => isMonic_and_breadth_of_isFibred_knot hK T x₀ φ hφ G α hα,
    isFibred_of_isMonic_and_breadth T x₀ φ hφ⟩

end TwistedAlexanderB
