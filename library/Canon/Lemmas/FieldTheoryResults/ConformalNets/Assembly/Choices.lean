/-
The choices from which the 3-category of conformal nets is built.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentitySectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwistRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.Conversion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CommutatorImplementer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Chosen
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation

/-!
# The choices of the 3-category of conformal nets

The cells of the 3-category depend on few choices: the operations, a gap shift with conversions of
its two collapses, natural gap units for the converted collapses, twists of the identity sectors
and presentations of the fused vacuum sectors that are natural and associative `1 ⊠ 1`
isomorphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.Choices`: these choices.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

/-- The choices from which the cells of the 3-category of conformal nets are made. -/
structure Choices where
  /-- The operations. -/
  op : Operations
  /-- The gap shift of the flip. -/
  gap : GapShift
  /-- The conversion of its left collapse, for the left passes. -/
  leftConversion : Conversion fun y => gap.left (y + 1 / 3)
  /-- The conversion of its right collapse, for the right passes. -/
  rightConversion : Conversion fun y => -gap.right (-(y + 1 / 3))
  /-- The left gap unit of a net. -/
  leftGapUnit : ∀ A : FiniteNet,
    (op.middle A).space ≃ₗᵢ[ℂ] (op.vacuum (Defect.identity A)).sector.space
  /-- The right gap unit of a net. -/
  rightGapUnit : ∀ A : FiniteNet,
    (op.middle A).space ≃ₗᵢ[ℂ] (op.vacuum (Defect.identity A)).sector.space
  /-- Left gap units read as the converted left collapse above and below. -/
  isGapUnit : ∀ A, IsGapUnit leftConversion.collapse leftConversion.collapse (op.middle A)
    (leftGapUnit A)
  /-- Right gap units read as the converted right collapse above and below. -/
  isGapUnitRight : ∀ A, IsGapUnitRight rightConversion.collapse rightConversion.collapse
    (op.middle A) (rightGapUnit A)
  /-- Both are natural in isomorphisms of nets. -/
  gapUnit_natural : ∀ {A A' : FiniteNet} (α : NetIso A.net A'.net)
    {W₀ : (op.middle A).space ≃ₗᵢ[ℂ] (op.middle A').space}
    {e : (op.vacuum (Defect.identity A)).sector.space →L[ℂ]
      (op.vacuum (Defect.identity A')).sector.space},
    IsCanonicalUnitary (op.middle A) (op.middle A') (α.hom gluingInterval) W₀ →
      IsVacuumMap (X := (op.vacuum (Defect.identity A)).sector.toBimodule)
        (X' := (op.vacuum (Defect.identity A')).sector.toBimodule)
        (α.hom standard.oriented) (op.vacuumIso (Defect.identity A))
        (op.vacuumIso (Defect.identity A')) e →
      (∀ w, e (leftGapUnit A w) = leftGapUnit A' (W₀ w)) ∧
        ∀ w, e (rightGapUnit A w) = rightGapUnit A' (W₀ w)
  /-- They pull the cone of the vacuum back to one cone. -/
  gapUnit_cone : ∀ A v, (op.vacuumIso (Defect.identity A)).symm (leftGapUnit A v) ∈
      (op.standard (Defect.identity A)).cone ↔
    (op.vacuumIso (Defect.identity A)).symm (rightGapUnit A v) ∈
      (op.standard (Defect.identity A)).cone
  /-- The left one is the quarter turn, followed by a canonical unitary. -/
  leftGapUnit_turn : ∀ A, ∃ (T : (op.middle A).space ≃ₗᵢ[ℂ] (op.standard (Defect.identity A)).space)
      (τ : NormalStarAlgHom ((Defect.identity A).net.alg standard).alg
        ((Defect.identity A).net.alg standard).alg)
      (G : (op.standard (Defect.identity A)).space ≃ₗᵢ[ℂ] (op.standard (Defect.identity A)).space),
    IsQuarterRotation (op.middle A) (op.standard (Defect.identity A)) T ∧
      Function.Bijective τ.toStarAlgHom ∧
        IsCanonicalUnitary (op.standard (Defect.identity A)) (op.standard (Defect.identity A)) τ
          G ∧ ∀ v, (op.vacuumIso (Defect.identity A)).symm (leftGapUnit A v) = G (T v)
  /-- The right one is the quarter turn, followed by a canonical unitary. -/
  rightGapUnit_turn : ∀ A, ∃
      (T : (op.middle A).space ≃ₗᵢ[ℂ] (op.standard (Defect.identity A)).space)
      (τ : NormalStarAlgHom ((Defect.identity A).net.alg standard).alg
        ((Defect.identity A).net.alg standard).alg)
      (G : (op.standard (Defect.identity A)).space ≃ₗᵢ[ℂ] (op.standard (Defect.identity A)).space),
    IsQuarterRotation (op.middle A) (op.standard (Defect.identity A)) T ∧
      Function.Bijective τ.toStarAlgHom ∧
        IsCanonicalUnitary (op.standard (Defect.identity A)) (op.standard (Defect.identity A)) τ
          G ∧ ∀ v, (op.vacuumIso (Defect.identity A)).symm (rightGapUnit A v) = G (T v)
  /-- The first diffeomorphism of the left conversion. -/
  leftFirst : Interval.Emb leftConversion.K leftConversion.K
  /-- The second. -/
  leftSecond : Interval.Emb leftConversion.K leftConversion.K
  /-- The inverse of the first. -/
  leftFirstInv : Interval.Emb leftConversion.K leftConversion.K
  /-- The inverse of the second. -/
  leftSecondInv : Interval.Emb leftConversion.K leftConversion.K
  /-- The inverses are inverses, and the commutator is that of the conversion. -/
  leftEmbs : leftFirst.comp leftFirstInv = Interval.Emb.id _ ∧
    leftSecond.comp leftSecondInv = Interval.Emb.id _ ∧
      ∀ x : leftConversion.K.carrier, ((((leftFirst.comp leftSecond).comp leftFirstInv).comp
        leftSecondInv).toFun x : ℝ) = leftConversion.fn x
  /-- The implementation of the left conversion in a net. -/
  leftImplementer : ∀ A : FiniteNet, (A.net.alg leftConversion.K).Elements
  /-- It is that of a commutator. -/
  isLeftImplementer : ∀ A : FiniteNet,
    IsCommutatorImplementer A.net leftFirst leftSecond (leftImplementer A)
  /-- The first diffeomorphism of the right conversion, mirrored. -/
  rightFirst : Interval.Emb rightConversion.mirrorInterval rightConversion.mirrorInterval
  /-- The second. -/
  rightSecond : Interval.Emb rightConversion.mirrorInterval rightConversion.mirrorInterval
  /-- The inverse of the first. -/
  rightFirstInv : Interval.Emb rightConversion.mirrorInterval rightConversion.mirrorInterval
  /-- The inverse of the second. -/
  rightSecondInv : Interval.Emb rightConversion.mirrorInterval rightConversion.mirrorInterval
  /-- The inverses are inverses, and the commutator is the mirrored one of the conversion. -/
  rightEmbs : rightFirst.comp rightFirstInv = Interval.Emb.id _ ∧
    rightSecond.comp rightSecondInv = Interval.Emb.id _ ∧
      ∀ x : rightConversion.mirrorInterval.carrier,
        ((((rightFirst.comp rightSecond).comp rightFirstInv).comp rightSecondInv).toFun x : ℝ) =
          -rightConversion.fn (-x)
  /-- The implementation of the right conversion in a net. -/
  rightImplementer : ∀ A : FiniteNet, (A.net.alg rightConversion.mirrorInterval).Elements
  /-- It is that of a commutator. -/
  isRightImplementer : ∀ A : FiniteNet,
    IsCommutatorImplementer A.net rightFirst rightSecond (rightImplementer A)
  /-- The twists of the left identity sectors through the left collapse of the shift. -/
  leftTwist : ∀ {A B : FiniteNet} (D : Defect A B),
    (op.standard D).space ≃ₗᵢ[ℂ] (op.leftUnit D).sector.space
  /-- They are twists. -/
  isLeftTwist : op.IsLeftTwist gap.isGapCollapse_left leftTwist
  /-- The twists of the right identity sectors through the right collapse of the shift. -/
  rightTwist : ∀ {A B : FiniteNet} (D : Defect A B),
    (op.standard D).space ≃ₗᵢ[ℂ] (op.rightUnit D).sector.space
  /-- They are twists. -/
  isRightTwist : op.IsRightTwist gap.isGapCollapse_right rightTwist
  /-- The twists of the left identity sectors through the converted collapse. -/
  leftPassTwist : ∀ {A B : FiniteNet} (D : Defect A B),
    (op.standard D).space ≃ₗᵢ[ℂ] (op.leftUnit D).sector.space
  /-- They are twists. -/
  isLeftPassTwist : op.IsLeftTwist leftConversion.isGapCollapse_collapse leftPassTwist
  /-- They are the others moved back by the implementation of the conversion. -/
  leftPassTwist_eq : ∀ {A B : FiniteNet} (D : Defect A B)
    (j : BiInterval.WhiteEmb leftConversion.K standard), (∀ t, (j.toFun t : ℝ) = t) →
      ∀ v, leftPassTwist D v =
        leftTwist D ((op.standard D).rep (D.net.white j (star (leftImplementer A))) v)
  /-- The twists of the right identity sectors through the converted collapse. -/
  rightPassTwist : ∀ {A B : FiniteNet} (D : Defect A B),
    (op.standard D).space ≃ₗᵢ[ℂ] (op.rightUnit D).sector.space
  /-- They are twists. -/
  isRightPassTwist : op.IsRightTwist rightConversion.isGapCollapse_collapse rightPassTwist
  /-- They are the others moved back by the implementation of the conversion. -/
  rightPassTwist_eq : ∀ {A B : FiniteNet} (D : Defect A B)
    (j : BiInterval.BlackEmb rightConversion.mirrorInterval standard),
      (∀ t, (j.toFun t : ℝ) = t) →
      ∀ v, rightPassTwist D v =
        rightTwist D ((op.standard D).rep (D.net.black j (star (rightImplementer B))) v)
  /-- The presentations of the fused vacuum sectors. -/
  presentation : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
    op.VacuumPresentation D E
  /-- Left gap units are real, and the presentations are positive for them. -/
  isPositive : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
    op.IsRealUnit B (leftGapUnit B) ∧ op.IsPositive (leftGapUnit B) (presentation D E)
  /-- They are natural in isomorphisms of defects. -/
  respectsVacuumMaps : ∀ {A A' B B' C C' : FiniteNet} {D : Defect A B} {D' : Defect A' B'}
    {E : Defect B C} {E' : Defect B' C'} (d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩)
    (γ : NetIso C.net C'.net) (ε : DefectIsoOver d.tgt γ E.net E'.net)
    (κ : DefectIsoOver d.src γ (op.comp D E).net (op.comp D' E').net),
    IsFusedIso (op.fusion D E) (op.fusion D' E') d.iso ε κ →
      Operations.RespectsVacuumMaps (presentation D E) (presentation D' E') d ⟨d.tgt, γ, ε⟩
        ⟨d.src, γ, κ⟩
  /-- They are associative. -/
  isAssociativeTriple : ∀ {A B C N : FiniteNet} (D : Defect A B) (E : Defect B C)
    (F : Defect C N), Operations.IsAssociativeTriple (presentation D E) (presentation E F)
      (presentation (op.comp D E) F) (presentation D (op.comp E F))

namespace Choices

variable (C : Choices) {A B : FiniteNet}

/-- A left twist, seen from the vacuum sector. -/
abbrev leftVacuumTwist (D : Defect A B) :
    (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.leftUnit D).sector.space :=
  (C.op.vacuumIso D).symm.trans (C.leftTwist D)

/-- A right twist, seen from the vacuum sector. -/
abbrev rightVacuumTwist (D : Defect A B) :
    (C.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (C.op.rightUnit D).sector.space :=
  (C.op.vacuumIso D).symm.trans (C.rightTwist D)

/-- The left twists of vacuum sectors are twists. -/
theorem isLeftTwist_leftVacuumTwist (D : Defect A B) :
    FieldTheoryResults.ConformalNets.IsLeftTwist C.op C.gap.isGapCollapse_left (C.leftVacuumTwist D) := by
  obtain ⟨α, hα, hu, hu'⟩ := C.isLeftTwist D
  exact isLeftTwist_of_standard hα hu hu'

/-- The right twists of vacuum sectors are twists. -/
theorem isRightTwist_rightVacuumTwist (D : Defect A B) :
    FieldTheoryResults.ConformalNets.IsRightTwist C.op C.gap.isGapCollapse_right
      (C.rightVacuumTwist D) := by
  obtain ⟨α, hα, hu, hu'⟩ := C.isRightTwist D
  exact isRightTwist_of_standard hα hu hu'

end Choices

end FieldTheoryResults.ConformalNets

end
