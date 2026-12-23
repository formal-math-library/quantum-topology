/-
The identity passes, identity expansions and flip of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.LeftPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.ExpansionMoved
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Flip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansionRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.SwapIso

/-!
# The cells on identities

The passes use the gap units and the twists through the converted collapses, the expansions and
the flip the twists through the collapses of the gap shift; all use the chosen presentations.

## Main definitions

* `FieldTheoryResults.ConformalNets.Choices.leftPassIso`, `FieldTheoryResults.ConformalNets.Choices.rightPassIso`:
  the identity passes.
* `FieldTheoryResults.ConformalNets.Choices.leftExpansionIso`,
  `FieldTheoryResults.ConformalNets.Choices.rightExpansionIso`: the identity expansions.
* `FieldTheoryResults.ConformalNets.Choices.flipIso`: the flip.
* `FieldTheoryResults.ConformalNets.Choices.swapIso`: the swap.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.leftPassIso_spec` and its companions: their boundaries and
  values.
* `FieldTheoryResults.ConformalNets.Choices.leftExpansionIso_pass`,
  `FieldTheoryResults.ConformalNets.Choices.rightExpansionIso_pass`: the expansions are those of the twists
  of the passes as well.
* `FieldTheoryResults.ConformalNets.Choices.isTwistMap_leftPassTwist`,
  `FieldTheoryResults.ConformalNets.Choices.isTwistMap_rightPassTwist`: so are the values of the identity
  2-cells.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (K : Choices) {A B C : FiniteNet}

/-- **The left identity pass.** -/
def leftPassIso {D E : Defect A B} (H : DefectSector D E) :
    (⟨A, B, _, _, K.op.vertical (K.op.whiskerLeft (Defect.identity A) H) (K.op.leftUnit E)⟩ :
        SectorObj) ≅
      ⟨A, B, _, _, K.op.vertical (K.op.leftUnit D) H⟩ :=
  (exists_isLeftPassIso K.leftConversion.isGapCollapse_collapse K.leftConversion.collapse_id
    K.leftConversion.collapse_id (K.isGapUnit A) K.isLeftPassTwist H
    (K.presentation (Defect.identity A) E)).choose

/-- It is the pass of the gap unit, the pass twists and the presentation. -/
theorem leftPassIso_spec {D E : Defect A B} (H : DefectSector D E) :
    IsLeftPassIso K.op H (K.leftGapUnit A) (K.presentation (Defect.identity A) E)
      (K.leftPassTwist D) (K.leftPassTwist E) (K.leftPassIso H) :=
  (exists_isLeftPassIso K.leftConversion.isGapCollapse_collapse K.leftConversion.collapse_id
    K.leftConversion.collapse_id (K.isGapUnit A) K.isLeftPassTwist H
    (K.presentation (Defect.identity A) E)).choose_spec

/-- **The right identity pass.** -/
def rightPassIso {D E : Defect A B} (H : DefectSector D E) :
    (⟨A, B, _, _, K.op.vertical (K.op.whiskerRight H (Defect.identity B)) (K.op.rightUnit E)⟩ :
        SectorObj) ≅
      ⟨A, B, _, _, K.op.vertical (K.op.rightUnit D) H⟩ :=
  (exists_isRightPassIso K.rightConversion.isGapCollapse_collapse K.rightConversion.collapse_id
    K.rightConversion.collapse_id (K.isGapUnitRight B) K.isRightPassTwist H
    (K.presentation E (Defect.identity B))).choose

/-- It is the pass of the gap unit, the pass twists and the presentation. -/
theorem rightPassIso_spec {D E : Defect A B} (H : DefectSector D E) :
    IsRightPassIso K.op H (K.rightGapUnit B) (K.presentation E (Defect.identity B))
      (K.rightPassTwist D) (K.rightPassTwist E) (K.rightPassIso H) :=
  (exists_isRightPassIso K.rightConversion.isGapCollapse_collapse K.rightConversion.collapse_id
    K.rightConversion.collapse_id (K.isGapUnitRight B) K.isRightPassTwist H
    (K.presentation E (Defect.identity B))).choose_spec

/-- **The left identity expansion.** -/
def leftExpansionIso (D : Defect A B) (E : Defect B C) :
    (⟨A, C, _, _, K.op.whiskerRight (K.op.leftUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, K.op.leftUnit (K.op.comp D E)⟩ :=
  (exists_leftIdentityExpansion (K.presentation D E) (K.isLeftTwist_leftVacuumTwist D)
    (K.isLeftTwist_leftVacuumTwist (K.op.comp D E))).choose

/-- It lies over the associator and the identity, and is the expansion of the twists. -/
theorem leftExpansionIso_spec (D : Defect A B) (E : Defect B C) :
    upperFunctor.map (K.leftExpansionIso D E).hom =
        (K.op.compAssociator (Defect.identity A) D E).hom ∧
      lowerFunctor.map (K.leftExpansionIso D E).hom =
        𝟙 (⟨A, C, K.op.comp D E⟩ : DefectObj) ∧
      IsLeftIdentityExpansion (K.presentation D E) (K.leftVacuumTwist D)
        (K.leftVacuumTwist (K.op.comp D E)) (SectorHom.toCLM (K.leftExpansionIso D E).hom) :=
  (exists_leftIdentityExpansion (K.presentation D E) (K.isLeftTwist_leftVacuumTwist D)
    (K.isLeftTwist_leftVacuumTwist (K.op.comp D E))).choose_spec

/-- **The right identity expansion.** -/
def rightExpansionIso (D : Defect A B) (E : Defect B C) :
    (⟨A, C, _, _, K.op.whiskerLeft D (K.op.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, K.op.rightUnit (K.op.comp D E)⟩ :=
  (exists_rightIdentityExpansion (K.presentation D E) (K.isRightTwist_rightVacuumTwist E)
    (K.isRightTwist_rightVacuumTwist (K.op.comp D E))).choose

/-- It lies over the inverse associator and the identity, and is the expansion of the twists. -/
theorem rightExpansionIso_spec (D : Defect A B) (E : Defect B C) :
    upperFunctor.map (K.rightExpansionIso D E).hom =
        (K.op.compAssociator D E (Defect.identity C)).inv ∧
      lowerFunctor.map (K.rightExpansionIso D E).hom =
        𝟙 (⟨A, C, K.op.comp D E⟩ : DefectObj) ∧
      IsRightIdentityExpansion (K.presentation D E) (K.rightVacuumTwist E)
        (K.rightVacuumTwist (K.op.comp D E)) (SectorHom.toCLM (K.rightExpansionIso D E).hom) :=
  (exists_rightIdentityExpansion (K.presentation D E) (K.isRightTwist_rightVacuumTwist E)
    (K.isRightTwist_rightVacuumTwist (K.op.comp D E))).choose_spec

/-- **The flip.** -/
def flipIso (D : Defect A B) (E : Defect B C) :
    (⟨A, C, _, _, K.op.whiskerRight (K.op.rightUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, K.op.whiskerLeft D (K.op.leftUnit E)⟩ :=
  (exists_flip K.gap (K.presentation D E) (K.isRightTwist_rightVacuumTwist D)
    (K.isLeftTwist_leftVacuumTwist E)).choose

/-- It lies over the associator and the identity, and is the flip of the gap shift. -/
theorem flipIso_spec (D : Defect A B) (E : Defect B C) :
    upperFunctor.map (K.flipIso D E).hom =
        (K.op.compAssociator D (Defect.identity B) E).hom ∧
      lowerFunctor.map (K.flipIso D E).hom = 𝟙 (⟨A, C, K.op.comp D E⟩ : DefectObj) ∧
      IsFlipMap K.gap (K.presentation D E) (K.rightVacuumTwist D) (K.leftVacuumTwist E)
        (SectorHom.toCLM (K.flipIso D E).hom) :=
  (exists_flip K.gap (K.presentation D E) (K.isRightTwist_rightVacuumTwist D)
    (K.isLeftTwist_leftVacuumTwist E)).choose_spec

/-- **The swap.** -/
def swapIso (A : FiniteNet) :
    (⟨A, A, _, _, K.op.leftUnit (Defect.identity A)⟩ : SectorObj) ≅
      ⟨A, A, _, _, K.op.rightUnit (Defect.identity A)⟩ :=
  (exists_swapIso K A).choose

/-- It lies over identities and is the swap of the element. -/
theorem swapIso_spec (A : FiniteNet) :
    upperFunctor.map (K.swapIso A).hom =
        𝟙 (⟨A, A, K.op.comp (Defect.identity A) (Defect.identity A)⟩ : DefectObj) ∧
      lowerFunctor.map (K.swapIso A).hom = 𝟙 (⟨A, A, Defect.identity A⟩ : DefectObj) ∧
      K.IsSwapMap A (SectorHom.toCLM (K.swapIso A).hom) :=
  (exists_swapIso K A).choose_spec

/-- A left pass twist, seen from the vacuum sector. -/
abbrev leftPassVacuumTwist (D : Defect A B) :
    (K.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (K.op.leftUnit D).sector.space :=
  (K.op.vacuumIso D).symm.trans (K.leftPassTwist D)

/-- A right pass twist, seen from the vacuum sector. -/
abbrev rightPassVacuumTwist (D : Defect A B) :
    (K.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (K.op.rightUnit D).sector.space :=
  (K.op.vacuumIso D).symm.trans (K.rightPassTwist D)

/-- The interval of the left conversion is white. -/
theorem isWhite_leftConversion : K.leftConversion.K.IsWhite :=
  ⟨by linarith [K.leftConversion.neg_one_lt], K.leftConversion.hi_lt_zero⟩

/-- The interval of the right conversion, mirrored, is black. -/
theorem isBlack_rightConversion : K.rightConversion.mirrorInterval.IsBlack :=
  ⟨show (0 : ℝ) < -K.rightConversion.K.hi by linarith [K.rightConversion.hi_lt_zero],
    show -K.rightConversion.K.lo < (2 : ℝ) by linarith [K.rightConversion.neg_one_lt]⟩

/-- The pass twist is the twist moved by the adjoint implementation of the left conversion. -/
theorem leftPassVacuumTwist_apply (D : Defect A B) (v : (K.op.vacuum D).sector.space) :
    K.leftPassVacuumTwist D v = K.leftVacuumTwist D
      ((K.op.vacuum D).sector.white _ K.isWhite_leftConversion (star (K.leftImplementer A)) v) := by
  obtain ⟨w, rfl⟩ := (K.op.vacuumIso D).surjective v
  show K.leftPassTwist D ((K.op.vacuumIso D).symm (K.op.vacuumIso D w)) = K.leftTwist D
    ((K.op.vacuumIso D).symm ((K.op.vacuum D).sector.white _ _ _ (K.op.vacuumIso D w)))
  rw [LinearIsometryEquiv.symm_apply_apply, K.leftPassTwist_eq D (BiInterval.WhiteEmb.incl
      (J := K.leftConversion.K) (I := BiInterval.standard) K.leftConversion.neg_one_lt.le
      K.leftConversion.hi_lt_zero) (fun _ => rfl),
    ← (K.op.vacuum D).sector.upper_white K.isWhite_leftConversion BiInterval.isUpper_standard
      K.leftConversion.neg_one_lt.le]
  exact congrArg (K.leftTwist D) ((LinearIsometryEquiv.symm_apply_apply _ _).symm.trans
    (congrArg (K.op.vacuumIso D).symm ((K.op.isBimoduleUnitary_vacuumIso D).1 _ w)))

/-- The pass twist is the twist moved by the adjoint implementation of the right conversion. -/
theorem rightPassVacuumTwist_apply (D : Defect A B) (v : (K.op.vacuum D).sector.space) :
    K.rightPassVacuumTwist D v = K.rightVacuumTwist D
      ((K.op.vacuum D).sector.black _ K.isBlack_rightConversion (star (K.rightImplementer B)) v) := by
  obtain ⟨w, rfl⟩ := (K.op.vacuumIso D).surjective v
  show K.rightPassTwist D ((K.op.vacuumIso D).symm (K.op.vacuumIso D w)) = K.rightTwist D
    ((K.op.vacuumIso D).symm ((K.op.vacuum D).sector.black _ _ _ (K.op.vacuumIso D w)))
  rw [LinearIsometryEquiv.symm_apply_apply, K.rightPassTwist_eq D (BiInterval.BlackEmb.incl
      (J := K.rightConversion.mirrorInterval) (I := BiInterval.standard)
      K.isBlack_rightConversion.1
      (show -K.rightConversion.K.lo ≤ (1 : ℝ) by linarith [K.rightConversion.neg_one_lt]))
      (fun _ => rfl),
    ← (K.op.vacuum D).sector.upper_black K.isBlack_rightConversion BiInterval.isUpper_standard
      (show -K.rightConversion.K.lo ≤ (1 : ℝ) by linarith [K.rightConversion.neg_one_lt])]
  exact congrArg (K.rightTwist D) ((LinearIsometryEquiv.symm_apply_apply _ _).symm.trans
    (congrArg (K.op.vacuumIso D).symm ((K.op.isBimoduleUnitary_vacuumIso D).1 _ w)))

/-- **The left identity expansion is that of the pass twists too.** -/
theorem leftExpansionIso_pass (D : Defect A B) (E : Defect B C) :
    IsLeftIdentityExpansion (K.presentation D E) (K.leftPassVacuumTwist D)
      (K.leftPassVacuumTwist (K.op.comp D E)) (SectorHom.toCLM (K.leftExpansionIso D E).hom) :=
  (K.leftExpansionIso_spec D E).2.2.moved K.isWhite_leftConversion (star (K.leftImplementer A))
    (K.leftPassVacuumTwist_apply D) (K.leftPassVacuumTwist_apply (K.op.comp D E))

/-- **The right identity expansion is that of the pass twists too.** -/
theorem rightExpansionIso_pass (D : Defect A B) (E : Defect B C) :
    IsRightIdentityExpansion (K.presentation D E) (K.rightPassVacuumTwist E)
      (K.rightPassVacuumTwist (K.op.comp D E)) (SectorHom.toCLM (K.rightExpansionIso D E).hom) :=
  (K.rightExpansionIso_spec D E).2.2.moved K.isBlack_rightConversion (star (K.rightImplementer C))
    (K.rightPassVacuumTwist_apply E) (K.rightPassVacuumTwist_apply (K.op.comp D E))

/-- The implementations of the left conversion correspond under isomorphisms of nets. -/
theorem map_leftImplementer {A A' : FiniteNet} (α : NetIso A.net A'.net) :
    α.hom _ (K.leftImplementer A) = K.leftImplementer A' :=
  ((K.isLeftImplementer A).map (α.bijective _).2 (α.natural _) (α.natural _)).eq
    (K.isLeftImplementer A')

/-- The implementations of the right conversion correspond under isomorphisms of nets. -/
theorem map_rightImplementer {A A' : FiniteNet} (α : NetIso A.net A'.net) :
    α.hom _ (K.rightImplementer A) = K.rightImplementer A' :=
  ((K.isRightImplementer A).map (α.bijective _).2 (α.natural _) (α.natural _)).eq
    (K.isRightImplementer A')

/-- **The values of the left identity 2-cell are maps of the pass twists too.** -/
theorem isTwistMap_leftPassTwist {X Y : DefectObj} (f : X ⟶ Y) :
    IsTwistMap (f.iso.hom BiInterval.standard) (K.leftPassTwist X.defect) (K.leftPassTwist Y.defect)
      (SectorHom.toCLM ((K.op.leftUnitFunctor K.isLeftTwist).map f)) := by
  intro W hW v
  have h := ((K.op.leftTwisting K.isLeftTwist).functor_map_spec f).2.2 hW
  let j : BiInterval.WhiteEmb K.leftConversion.K BiInterval.standard :=
    BiInterval.WhiteEmb.incl K.leftConversion.neg_one_lt.le K.leftConversion.hi_lt_zero
  have e : f.iso.hom BiInterval.standard (X.defect.net.white j (star (K.leftImplementer X.src))) =
      Y.defect.net.white j (star (K.leftImplementer Y.src)) :=
    (f.iso.natural_white j _).trans (congrArg _ ((map_star (f.src.hom _).toStarAlgHom _).trans
      (congrArg star (K.map_leftImplementer f.src))))
  rw [K.leftPassTwist_eq X.defect j (fun _ => rfl), K.leftPassTwist_eq Y.defect j (fun _ => rfl)]
  refine (h _).trans (congrArg (K.leftTwist Y.defect) ?_)
  exact (hW.1 _ v).trans (congrArg (fun z => (K.op.standard Y.defect).rep z (W v)) e)

/-- **The values of the right identity 2-cell are maps of the pass twists too.** -/
theorem isTwistMap_rightPassTwist {X Y : DefectObj} (f : X ⟶ Y) :
    IsTwistMap (f.iso.hom BiInterval.standard) (K.rightPassTwist X.defect)
      (K.rightPassTwist Y.defect)
      (SectorHom.toCLM ((K.op.rightUnitFunctor K.isRightTwist).map f)) := by
  intro W hW v
  have h := ((K.op.rightTwisting K.isRightTwist).functor_map_spec f).2.2 hW
  let j : BiInterval.BlackEmb K.rightConversion.mirrorInterval BiInterval.standard :=
    BiInterval.BlackEmb.incl K.isBlack_rightConversion.1
      (show -K.rightConversion.K.lo ≤ (1 : ℝ) by linarith [K.rightConversion.neg_one_lt])
  have e : f.iso.hom BiInterval.standard (X.defect.net.black j (star (K.rightImplementer X.tgt))) =
      Y.defect.net.black j (star (K.rightImplementer Y.tgt)) :=
    (f.iso.natural_black j _).trans (congrArg _ ((map_star (f.tgt.hom _).toStarAlgHom _).trans
      (congrArg star (K.map_rightImplementer f.tgt))))
  rw [K.rightPassTwist_eq X.defect j (fun _ => rfl), K.rightPassTwist_eq Y.defect j (fun _ => rfl)]
  refine (h _).trans (congrArg (K.rightTwist Y.defect) ?_)
  exact (hW.1 _ v).trans (congrArg (fun z => (K.op.standard Y.defect).rep z (W v)) e)

end Choices

end FieldTheoryResults.ConformalNets

end
