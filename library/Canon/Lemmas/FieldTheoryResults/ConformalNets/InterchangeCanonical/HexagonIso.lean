/-
The hexagon of the interchange isomorphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Hexagon
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.UnitLaws

/-!
# The hexagon of the interchange isomorphism

For two columns of three sectors, interchanging the upper pair and the third row agrees with
interchanging the lower pair and the first row, up to the three associators.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso.hexagon`: the hexagon.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- An isomorphism of sectors as a continuous linear equivalence. -/
theorem exists_continuousLinearEquiv {X Y : SectorObj} (e : X ≅ Y) :
    ∃ a : X.sector.sector.space ≃L[ℂ] Y.sector.sector.space,
      ∀ v, a v = SectorHom.toCLM e.hom v :=
  ⟨ContinuousLinearEquiv.equivOfInverse (SectorHom.toCLM e.hom) (SectorHom.toCLM e.inv)
    (DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id :))
    (DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id :)), fun _ => rfl⟩

/-- An isomorphism of sectors is onto. -/
theorem surjective_toCLM {X Y : SectorObj} (e : X ≅ Y) :
    Function.Surjective (SectorHom.toCLM e.hom) := fun v =>
  ⟨SectorHom.toCLM e.inv v, DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id :) v⟩

namespace Operations

variable {op : Operations} {A B C : FiniteNet} {D₁ E₁ G₁ N₁ : Defect A B}
  {D₂ E₂ G₂ N₂ : Defect B C} {H : DefectSector D₁ E₁} {H' : DefectSector E₁ G₁}
  {H'' : DefectSector G₁ N₁} {K : DefectSector D₂ E₂} {K' : DefectSector E₂ G₂}
  {K'' : DefectSector G₂ N₂} {L : DefectSector (op.comp D₁ D₂) (op.comp E₁ E₂)}
  {L' : DefectSector (op.comp E₁ E₂) (op.comp G₁ G₂)}
  {L'' : DefectSector (op.comp G₁ G₂) (op.comp N₁ N₂)}
  {Y₁₂ : DefectSector (op.comp D₁ D₂) (op.comp G₁ G₂)}
  {Y₂₃ : DefectSector (op.comp E₁ E₂) (op.comp N₁ N₂)}
  {Y Y' : DefectSector (op.comp D₁ D₂) (op.comp N₁ N₂)}
  {cL : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion E₁ E₂) H.sector K.sector
    L.sector}
  {cL' : HorizontalFusion (op.middle B) (op.fusion E₁ E₂) (op.fusion G₁ G₂) H'.sector K'.sector
    L'.sector}
  {cL'' : HorizontalFusion (op.middle B) (op.fusion G₁ G₂) (op.fusion N₁ N₂) H''.sector K''.sector
    L''.sector}
  {cY₁₂ : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion G₁ G₂)
    (op.vertical H H').sector (op.vertical K K').sector Y₁₂.sector}
  {cY₂₃ : HorizontalFusion (op.middle B) (op.fusion E₁ E₂) (op.fusion N₁ N₂)
    (op.vertical H' H'').sector (op.vertical K' K'').sector Y₂₃.sector}
  {cY : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion N₁ N₂)
    (op.vertical (op.vertical H H') H'').sector (op.vertical (op.vertical K K') K'').sector
    Y.sector}
  {cY' : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion N₁ N₂)
    (op.vertical H (op.vertical H' H'')).sector (op.vertical K (op.vertical K' K'')).sector
    Y'.sector}
  {cE : op.VacuumPresentation E₁ E₂} {cG : op.VacuumPresentation G₁ G₂}

/-- **The hexagon of the interchange isomorphism.** -/
theorem IsInterchangeIso.hexagon {e₁₂ e₂₃ ea eb} (h₁₂ : IsInterchangeIso cL cL' cY₁₂ cE e₁₂)
    (h₂₃ : IsInterchangeIso cL' cL'' cY₂₃ cG e₂₃) (ha : IsInterchangeIso cY₁₂ cL'' cY cG ea)
    (hb : IsInterchangeIso cL cY₂₃ cY' cE eb) {aH aK aL}
    (haH : op.IsAssociatorIso H H' H'' aH) (haK : op.IsAssociatorIso K K' K'' aK)
    (haL : op.IsAssociatorIso L L' L'' aL)
    {g₁ : (⟨A, C, _, _, op.vertical Y₁₂ L''⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical L L') L''⟩}
    (hu₁ : SectorObj.upperFunctor.map g₁ = 𝟙 (⟨A, C, op.comp D₁ D₂⟩ : DefectObj))
    (hl₁ : SectorObj.lowerFunctor.map g₁ = 𝟙 (⟨A, C, op.comp N₁ N₂⟩ : DefectObj))
    (hg₁ : op.IsVerticalValue e₁₂.hom (SectorHom.id _) (SectorHom.toCLM g₁))
    {g₂ : (⟨A, C, _, _, op.vertical L Y₂₃⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical L (op.vertical L' L'')⟩}
    (hu₂ : SectorObj.upperFunctor.map g₂ = 𝟙 (⟨A, C, op.comp D₁ D₂⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map g₂ = 𝟙 (⟨A, C, op.comp N₁ N₂⟩ : DefectObj))
    (hg₂ : op.IsVerticalValue (SectorHom.id _) e₂₃.hom (SectorHom.toCLM g₂))
    {t : (⟨A, C, _, _, Y⟩ : SectorObj) ⟶ ⟨A, C, _, _, Y'⟩}
    (hut : SectorObj.upperFunctor.map t = 𝟙 (⟨A, C, op.comp D₁ D₂⟩ : DefectObj))
    (hlt : SectorObj.lowerFunctor.map t = 𝟙 (⟨A, C, op.comp N₁ N₂⟩ : DefectObj))
    (ht : IsHorizontalValue cY cY' aH.hom aK.hom (SectorHom.toCLM t)) :
    ea.hom ≫ g₁ ≫ aL.hom = t ≫ eb.hom ≫ g₂ := by
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ha.1, hb.1, hu₁, hu₂,
      haL.1, hut]
    rfl
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ha.2.1, hb.2.1, hl₁, hl₂,
      haL.2.1, hlt]
    rfl
  obtain ⟨-, -, U₁₂, hU₁₂, hv₁₂⟩ := h₁₂
  obtain ⟨hu₂₃, -, U₂₃, hU₂₃, hv₂₃⟩ := h₂₃
  obtain ⟨-, -, Ua, hUa, hva⟩ := ha
  obtain ⟨-, -, Ub, hUb, hvb⟩ := hb
  obtain ⟨αX, hαX⟩ := exists_continuousLinearEquiv aL
  have e₁ : SectorHom.toCLM e₁₂.hom = (U₁₂ : _ →L[ℂ] _) := ContinuousLinearMap.ext hv₁₂
  have eL : SectorHom.toCLM aL.hom = (αX : _ →L[ℂ] _) :=
    ContinuousLinearMap.ext fun v => (hαX v).symm
  obtain ⟨W, hg₁⟩ := hg₁
  obtain rfl : W = LinearIsometryEquiv.refl ℂ _ :=
    hg₁.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  have haLv := haL.2.2
  rw [eL] at haLv
  rw [e₁] at hg₁
  show SectorHom.toCLM aL.hom (SectorHom.toCLM g₁ (SectorHom.toCLM ea.hom v)) =
    SectorHom.toCLM g₂ (SectorHom.toCLM eb.hom (SectorHom.toCLM t v))
  rw [hva, hvb, ← hαX]
  exact hU₁₂.hexagon B.isConformal E₁.isDefect E₂.isDefect G₁.isDefect G₂.isDefect
    (op.isVacuum_vacuum E₁) (op.isVacuum_vacuum E₂) (op.isVacuum_vacuum G₁) (op.isVacuum_vacuum G₂)
    (op.isBimoduleUnitary_vacuumIso E₁) (op.isBimoduleUnitary_vacuumIso E₂)
    (op.isBimoduleUnitary_vacuumIso _) (op.isBimoduleUnitary_vacuumIso G₁)
    (op.isBimoduleUnitary_vacuumIso G₂) (op.isBimoduleUnitary_vacuumIso _)
    hU₂₃ hUa hUb hg₁
    (fun ξ η => (IsVerticalValue.apply hu₂₃ hg₂ ξ ξ η fun _ => rfl).trans
      (congrArg (fun z => (op.verticalFusion L (op.vertical L' L'')).iso
        ((op.verticalFusion L (op.vertical L' L'')).product.tmul ξ z)) (hv₂₃ η)))
    haLv haH.2.2 haK.2.2 (SectorHom.commutesFirst aH.hom (congrArg DefectHom.tgt haH.1 :))
    (fun n => (SectorHom.comm_second aK.hom n).trans (congrArg
      (fun z => (op.vertical K (op.vertical K' K'')).sector.secondBimodule.left z ∘L
        SectorHom.toCLM aK.hom)
      (congrArg (fun q : DefectHom _ _ => q.src.hom gluingInterval n) haK.1 :)))
    (surjective_toCLM aH) (surjective_toCLM aK)
    (ht.isPairMap (congrArg DefectHom.src haK.1 :)) v

end Operations

end FieldTheoryResults.ConformalNets

end
