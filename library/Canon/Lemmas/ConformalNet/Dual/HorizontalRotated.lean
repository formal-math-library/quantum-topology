/-
Horizontal fusion after a half turn.
-/
import Canon.Lemmas.ConformalNet.Dual.FusionExchanged
import Canon.Lemmas.ConformalNet.Dual.GluingRotated

/-!
# Horizontal fusion after a half turn

A half turn carries a horizontal fusion to that of the rotated sectors in the opposite order,
along the fusions with the colours exchanged.

## Main results

* `ConformalNet.Sector.IsHorizontalFusion.rotated`: this fusion.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

namespace Sector

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {F₁ F₂ : BicolouredNet A C}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}

/-- **A half turn keeps horizontal fusion and exchanges its two sectors.** -/
theorem IsHorizontalFusion.rotated (h : IsHorizontalFusion φ ψ H K L) :
    IsHorizontalFusion ψ.exchanged φ.exchanged K.rotated H.rotated L.rotated := by
  obtain ⟨G, U, hw, hb, hu₁, hu₂, hl₁, hl₂⟩ := h
  obtain ⟨G', e, ef, es⟩ := G.exists_rotated
  have he : ∀ (T : L.space →L[ℂ] L.space) (z : G'.space),
      e ((e.trans U).symm (T ((e.trans U) z))) = U.symm (T (U (e z))) :=
    fun T z => e.apply_symm_apply _
  refine ⟨G', e.trans U, fun J hJ x => es _ _ _ (he _) (hb _ hJ.isBlack_shifted _),
    fun J hJ x => ef _ _ _ (fun y => ?_) (he _) (hw _ hJ.isWhite_shifted _),
    fun I hI x => es _ _ _ (he _) (hl₂ _ hI.isLower_exchanged x), fun I hI x => ?_,
    fun I hI x => es _ _ _ (he _) (hu₂ _ hI.isUpper_exchanged x), fun I hI x => ?_⟩
  · exact H.white_black_comm hJ.isWhite_shifted isBlack_gluingBlack _ _
  · have ha : H.rotated.upper _ hI.rightPart x =
        H.lower _ hI.isLower_exchanged.leftPart (E₁.map I.rightPartExchanged x) :=
      (H.lower_incl hI.rightPart.isLower_exchanged hI.isLower_exchanged.leftPart
        (show -I.hi ≤ -I.hi from le_rfl) (show - -(1 / 3 : ℝ) ≤ 1 / 3 by norm_num) x).symm
    refine ef _ _ _ (fun y => ?_) (he _) (ha ▸ hl₁ _ hI.isLower_exchanged
      (E₁.map I.rightPartExchanged x))
    rw [ha]
    exact (H.black_lower_comm isBlack_gluingBlack hI.isLower_exchanged.leftPart
      (by norm_num [leftPart, gluingBlack]) _ _).symm
  · have ha : H.rotated.lower _ hI.rightPart x =
        H.upper _ hI.isUpper_exchanged.leftPart (D₁.map I.rightPartExchanged x) :=
      (H.upper_incl hI.rightPart.isUpper_exchanged hI.isUpper_exchanged.leftPart
        (show -I.hi ≤ -I.hi from le_rfl) (show - -(1 / 3 : ℝ) ≤ 1 / 3 by norm_num) x).symm
    refine ef _ _ _ (fun y => ?_) (he _) (ha ▸ hu₁ _ hI.isUpper_exchanged
      (D₁.map I.rightPartExchanged x))
    rw [ha]
    exact (H.black_upper_comm isBlack_gluingBlack hI.isUpper_exchanged.leftPart
      (by norm_num [leftPart, gluingBlack]) _ _).symm

end Sector

end ConformalNet
