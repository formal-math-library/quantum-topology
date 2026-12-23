/-
Relaxed maps into vacuum sectors and induced maps of fusions, as the interchange uses them.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.PairEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Interchange

/-!
# Relaxed maps and the canonical interchange

The canonical interchange of fusions is tested on maps into vacuum sectors that commute with the
upper half, continued on one side past the gluing interval. Maps relaxed around the lower defect
point are of this kind on both sides. The maps that two maps induce on horizontal fusions are their
fused maps.

## Main results

* `FurtherTheory.ConformalNets.isBlackEndMap_of_isLowerRelaxedMap`,
  `FurtherTheory.ConformalNets.isWhiteEndMap_of_isLowerRelaxedMap`: maps relaxed around the lower
  point.
* `FurtherTheory.ConformalNets.commutesFirst_of_isUpperRelaxedMap`: maps relaxed around the upper
  point.
* `FurtherTheory.ConformalNets.isFusedMap_iff`: induced maps of horizontal fusions.
-/

open ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Relaxed

variable {A B : Net} {D E : BicolouredNet A B} {K : Sector D E}

/-- A map relaxed around the lower point commutes with the upper half continued to the black
end. -/
theorem isBlackEndMap_of_isLowerRelaxedMap {H₀ : Sector D D} {b : K.space →L[ℂ] H₀.space}
    (h : IsLowerRelaxedMap (DefectIsoOver.id D) K H₀ b) : IsBlackEndMap K H₀ b :=
  comp_upper_incl isUpper_awayFromDefect h isUpper_toBlackEnd_standard
    (show -(5 / 3 : ℝ) ≤ -1 by norm_num) le_rfl

/-- A map relaxed around the lower point commutes with the upper half continued to the white
end. -/
theorem isWhiteEndMap_of_isLowerRelaxedMap {H₀ : Sector D D} {b : K.space →L[ℂ] H₀.space}
    (h : IsLowerRelaxedMap (DefectIsoOver.id D) K H₀ b) : IsWhiteEndMap K H₀ b :=
  comp_upper_incl isUpper_awayFromDefect h isUpper_toWhiteEnd_standard le_rfl
    (show (1 : ℝ) ≤ 5 / 3 by norm_num)

/-- A map relaxed around the upper point commutes with the gluing interval in the black half. -/
theorem commutesFirst_of_isUpperRelaxedMap {H₀ : Sector E E} {a : K.space →L[ℂ] H₀.space}
    (h : IsUpperRelaxedMap (DefectIsoOver.id E) K H₀ a) : CommutesFirst K H₀ a := fun y => by
  have hh : 2 - gluingBlack.lo ≤ awayFromDefect.reverse.hi :=
    show (2 : ℝ) - 1 / 3 ≤ 5 / 3 by norm_num
  have e := h (E.black (BiInterval.BlackEmb.below isBlack_gluingBlack.2 hh) (B.map toGluingBlack y))
  exact (congrArg (a ∘L ·) (K.lower_black isBlack_gluingBlack _ hh _)).symm.trans (e.trans
    (congrArg (· ∘L a) (H₀.lower_black isBlack_gluingBlack _ hh _)))

end Relaxed

/-- **The map of horizontal fusions that two maps induce** is their fused map. -/
theorem isFusedMap_iff {A B C : Net} {D₁ E₁ D₁' E₁' : BicolouredNet A B}
    {D₂ E₂ D₂' E₂' : BicolouredNet B C} {F₁ F₂ F₁' F₂' : BicolouredNet A C}
    {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {φ' : BicolouredNet.Fusion D₁' D₂' F₁'}
    {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
    {L : Sector F₁ F₂} {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'}
    {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ' ψ' H' K' L'}
    {f : H.space →L[ℂ] H'.space} {g : K.space →L[ℂ] K'.space} {h : L.space →L[ℂ] L'.space} :
    IsFusedMap c c' f g h ↔
      CommutesFirst H H' f ∧ CommutesSecond K K' g ∧ IsPairMap c c' f g h :=
  ⟨fun t => ⟨t.first_linear, t.second_linear, fun ξ ξ' η e => t.map_tmul ξ ξ' η
      fun v => DFunLike.congr_fun e v⟩,
    fun t => ⟨Function.bijective_id, isCanonicalUnitary_id S, t.1, t.2.1, fun ξ ξ' η e =>
      t.2.2 ξ ξ' η (ContinuousLinearMap.ext e)⟩⟩

end FurtherTheory.ConformalNets

end
