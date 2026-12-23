import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.RightUnit
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory

/-!
# Units and ends in the tensor products of conformal nets

Two facts on which the definitions of the symmetric monoidal categories of nets, defects and sectors
rely: the removal of a line from a tensor product of Hilbert spaces is determined by its values at
the unit vector of the line, and the composites from sectors to nets agree as symmetric monoidal
functors for every dicategory object on these categories.

## Main results

* `Checks.ConformalNetTensor.existsUnique_isRightUnitOperator`
* `Checks.ConformalNetTensor.lower_comp_eq_upper_comp`
-/

noncomputable section

namespace Checks.ConformalNetTensor

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (Hom)

/-- **Exactly one operator removes a line** spanned by a unit vector. -/
theorem existsUnique_isRightUnitOperator {H K X : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] (u : X ≃ₗᵢ[ℂ] HilbertTensor H K) {o : K}
    (ho : ‖o‖ = 1) (hK : ∀ w : K, ∃ a : ℂ, w = a • o) :
    ∃! c : X →L[ℂ] H, IsRightUnitOperator u o c := by
  obtain ⟨c, hc⟩ := exists_isRightUnitOperator (u := u) ho hK
  refine ⟨_, hc, fun d hd => ?_⟩
  have h : d ∘L (u.symm : HilbertTensor H K →L[ℂ] X) =
      c.toLinearIsometry.toContinuousLinearMap ∘L (u.symm : HilbertTensor H K →L[ℂ] X) :=
    HilbertTensor.ext fun ξ w => by
      obtain ⟨a, rfl⟩ := hK w
      rw [HilbertTensor.tensorVector_smul, map_smul, map_smul]
      exact congrArg (a • ·) ((hd ξ).trans (hc ξ).symm)
  refine ContinuousLinearMap.ext fun x => ?_
  have h' := DFunLike.congr_fun h (u x)
  change d (u.symm (u x)) = c (u.symm (u x)) at h'
  rwa [u.symm_apply_apply] at h'

/-- The upper defect of a sector, as a symmetric monoidal functor. -/
abbrev upperHom (T : SpatialTensor) : T.sectorObj ⟶ T.defectObj :=
  Hom.mk SectorObj.upperFunctor T.upperBraided

/-- The lower defect of a sector, as a symmetric monoidal functor. -/
abbrev lowerHom (T : SpatialTensor) : T.sectorObj ⟶ T.defectObj :=
  Hom.mk SectorObj.lowerFunctor T.lowerBraided

/-- The source of a defect, as a symmetric monoidal functor. -/
abbrev sourceHom (T : SpatialTensor) : T.defectObj ⟶ T.netObj :=
  Hom.mk DefectObj.srcFunctor T.srcBraided

/-- The target of a defect, as a symmetric monoidal functor. -/
abbrev targetHom (T : SpatialTensor) : T.defectObj ⟶ T.netObj :=
  Hom.mk DefectObj.tgtFunctor T.tgtBraided

/-- **The composites from sectors to nets agree** as symmetric monoidal functors, when nets, defects
and sectors are the cells of a dicategory object. -/
theorem lower_comp_eq_upper_comp {T : SpatialTensor}
    {C : Dicategory.Cells ConcreteTwoCategory.smc.{1, 0}} (h : HasNetTensorCells T C) :
    lowerHom T ≫ sourceHom T = upperHom T ≫ sourceHom T ∧
      lowerHom T ≫ targetHom T = upperHom T ≫ targetHom T := by
  obtain ⟨⟨h₀, h₁, h₂⟩, hs₀, ht₀, hs₁, ht₁⟩ := h.eq
  have h := And.intro C.target_source C.target_target
  obtain ⟨C₀, C₁, C₂, s₀, t₀, s₁, t₁⟩ := C
  subst h₀ h₁ h₂
  obtain rfl := eq_of_heq hs₀
  obtain rfl := eq_of_heq ht₀
  obtain rfl := eq_of_heq hs₁
  obtain rfl := eq_of_heq ht₁
  exact h

end Checks.ConformalNetTensor
