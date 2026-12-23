/-
Connes fusions of sectors, seen on the two halves of the circle.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Coercions

/-!
# Connes fusions and the two halves of the circle

In a horizontal fusion of sectors every interval of the circle acts through its parts. Here only
the two halves are asked to do so. Between conformal nets and for defects this is all of horizontal
fusion, by `ConformalNet.Sector.HasFusedHalves.isHorizontalFusion`.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsRealisedBy`: on a given Connes fusion the halves act through their
  parts.
* `ConformalNet.Sector.HasFusedHalves`: they do so on some Connes fusion.

## Main results

* `ConformalNet.Sector.IsHorizontalFusion.hasFusedHalves`: in a horizontal fusion they do.
-/

open VonNeumannAlgebra ConformalNet BiInterval

noncomputable section

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ : BicolouredNet A C}

/-- The unitary `U` realises the two halves of the sector `L` on the Connes fusion of `G`: they act
through their parts on the first and on the second space. -/
def FieldTheoryResults.ConformalNets.IsRealisedBy {H : Sector D₁ E₁} {K : Sector D₂ E₂}
    (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (G : Sector.Gluing H K) (L : Sector F₁ F₂) (U : G.space ≃ₗᵢ[ℂ] L.space) : Prop :=
  (∀ x, G.ActsOnFirst (H.upper _ isUpper_leftPart x)
    (U.symm.conjStarAlgEquiv (L.upper _ isUpper_standard (φ.left _ x)))) ∧
  (∀ y, G.ActsOnSecond (K.upper _ isUpper_rightPart y)
    (U.symm.conjStarAlgEquiv (L.upper _ isUpper_standard (φ.right _ y)))) ∧
  (∀ x, G.ActsOnFirst (H.lower _ isLower_leftPart x)
    (U.symm.conjStarAlgEquiv (L.lower _ isLower_standard_reverse (ψ.left _ x)))) ∧
  ∀ y, G.ActsOnSecond (K.lower _ isLower_rightPart y)
    (U.symm.conjStarAlgEquiv (L.lower _ isLower_standard_reverse (ψ.right _ y)))

namespace ConformalNet.Sector

/-- `L` is a Connes fusion of `H` and `K` over the gluing interval, on which the upper and the lower
half of the circle act through their parts on the first and on the second space. -/
def HasFusedHalves (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (H : Sector D₁ E₁) (K : Sector D₂ E₂) (L : Sector F₁ F₂) : Prop :=
  ∃ (G : Gluing H K) (U : G.space ≃ₗᵢ[ℂ] L.space), FieldTheoryResults.ConformalNets.IsRealisedBy φ ψ G L U

/-- In a horizontal fusion the two halves act through their parts. -/
theorem IsHorizontalFusion.hasFusedHalves {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
    (h : IsHorizontalFusion φ ψ H K L) : HasFusedHalves φ ψ H K L := by
  obtain ⟨G, U, -, -, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨G, U, h₁ _ isUpper_standard, h₂ _ isUpper_standard, h₃ _ isLower_standard_reverse,
    h₄ _ isLower_standard_reverse⟩

end ConformalNet.Sector
