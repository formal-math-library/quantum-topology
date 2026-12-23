/-
Identity expansions of moved twists.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalRealisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansionRight

/-!
# Identity expansions of moved twists

Two twists of an identity sector that differ by an element of the outer net give one identity
expansion: that element acts on the outer factor of a fused vacuum sector.

## Main results

* `FieldTheoryResults.ConformalNets.IsLeftIdentityExpansion.moved`,
  `FieldTheoryResults.ConformalNets.IsRightIdentityExpansion.moved`: the two laws.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
  {p : O.VacuumPresentation D E}

/-- **A left identity expansion stays one when both twists are moved by an element of the white
net.** -/
theorem IsLeftIdentityExpansion.moved
    {a a' : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    {a₂ a₂' : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space}
    {W : (O.whiskerRight (O.leftUnit D) E).sector.space →L[ℂ]
      (O.leftUnit (O.comp D E)).sector.space}
    (hW : IsLeftIdentityExpansion p a a₂ W) {J : Interval} (hJ : J.IsWhite)
    (z : (A.net.alg J).Elements)
    (ha : ∀ v, a' v = a ((O.vacuum D).sector.white J hJ z v))
    (ha₂ : ∀ v, a₂' v = a₂ ((O.vacuum (O.comp D E)).sector.white J hJ z v)) :
    IsLeftIdentityExpansion p a' a₂' W := by
  intro η ξ x hξ
  let η₁ := (O.middle B).boundedVectorsComp (X := (O.vacuum D).sector.firstBimodule)
    (X' := (O.vacuum D).sector.firstBimodule) ((O.vacuum D).sector.white J hJ z)
    (fun _ => (O.vacuum D).sector.white_black_comm hJ isBlack_gluingBlack z _) η
  refine (hW η₁ ξ x fun v => (hξ v).trans (ha _)).trans
    (Eq.trans (congrArg a₂ ?_) (ha₂ _).symm)
  have hr : IsRealisedBy (O.fusion D E) (O.fusion D E)
      (⟨O.middle B, p.product⟩ : Sector.Gluing (O.vacuum D).sector (O.vacuum E).sector)
      (O.vacuum (O.comp D E)).sector p.iso := p.isHorizontalFusionUnitary.halves
  exact (congrArg p.iso (hr.white A.isConformal J hJ z η η₁ x rfl)).symm.trans
    (p.iso.apply_symm_apply _)

/-- **A right identity expansion stays one when both twists are moved by an element of the black
net.** -/
theorem IsRightIdentityExpansion.moved
    {b b' : (O.vacuum E).sector.space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    {b₂ b₂' : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp D E)).sector.space}
    {W : (O.whiskerLeft D (O.rightUnit E)).sector.space →L[ℂ]
      (O.rightUnit (O.comp D E)).sector.space}
    (hW : IsRightIdentityExpansion p b b₂ W) {J : Interval} (hJ : J.IsBlack)
    (z : (C.net.alg J).Elements)
    (hb : ∀ v, b' v = b ((O.vacuum E).sector.black J hJ z v))
    (hb₂ : ∀ v, b₂' v = b₂ ((O.vacuum (O.comp D E)).sector.black J hJ z v)) :
    IsRightIdentityExpansion p b' b₂' W := by
  intro ξ x
  rw [hb, hb₂]
  refine (hW ξ _).trans (congrArg b₂ ?_)
  have hr : IsRealisedBy (O.fusion D E) (O.fusion D E)
      (⟨O.middle B, p.product⟩ : Sector.Gluing (O.vacuum D).sector (O.vacuum E).sector)
      (O.vacuum (O.comp D E)).sector p.iso := p.isHorizontalFusionUnitary.halves
  exact (congrArg p.iso (hr.black C.isConformal J hJ z ξ x)).symm.trans
    (p.iso.apply_symm_apply _)

end FieldTheoryResults.ConformalNets

end
