import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Zigzag
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Interchange
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.CupW
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.RotMate
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.WordPivot
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Rotation

noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The comparison `ᘁ𝟙 ≅ 𝟙` inside `unitDualDualIso` (Mathlib's `leftDualIso`) is
`PivotalUnit.unitDualIso` (`λ⁻¹ ≫ ε`). -/
theorem leftDualIso_unit_hom :
    (leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit).hom =
      (PivotalUnit.unitDualIso C).hom := by
  change (λ_ _).inv ≫ (ρ_ (𝟙_ C)).inv ▷ _ ≫ (𝟙_ C ◁ 𝟙 (𝟙_ C)) ▷ _ ≫ (α_ _ _ _).hom ≫
      𝟙_ C ◁ (LeftRigidCategory.leftDual (𝟙_ C)).exact.evaluation' ≫ (ρ_ (𝟙_ C)).hom =
    (λ_ _).inv ≫ (LeftRigidCategory.leftDual (𝟙_ C)).exact.evaluation'
  have h : (ρ_ (𝟙_ C)).inv ▷ (LeftRigidCategory.leftDual (𝟙_ C)).leftDual ≫
      (α_ _ _ _).hom ≫ (λ_ (𝟙_ C ⊗ (LeftRigidCategory.leftDual (𝟙_ C)).leftDual)).hom =
      𝟙 _ := by
    monoidal_coherence
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, ← unitors_equal,
    leftUnitor_naturality, reassoc_of% h]

variable [PivotalCategory C]

variable (C) in
/-- U, at the statement of `Isotopy.Props`: `PivotalUnit.pivotUnit`, read through
`unitDualDualIso = φ⁻¹ ≫ ᘁφ` (mates with a change of left duals, `mate_congrRight_inv`). -/
theorem pivotUnit' : PivotUnitProp C := by
  have h := PivotalUnit.pivotUnit (C := C)
  have he : leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit =
      PivotalUnit.unitDualIso C := Iso.ext leftDualIso_unit_hom
  unfold PivotalUnit.PivotUnitProp at h
  unfold PivotUnitProp
  rw [h]
  symm
  change @leftAdjointMate C _ _ _ _ (LeftRigidCategory.leftDual _)
    (hld (exactPairingCongrRight (X := 𝟙_ C) (Y' := 𝟙_ C)
      (leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit))) (𝟙 _) = _
  rw [← (leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit).hom_inv_id,
    @comp_leftAdjointMate C _ _ _ _ _ (LeftRigidCategory.leftDual _) (hld exactPairingUnit),
    mate_congrRight_inv (hld exactPairingUnit)]
  erw [Category.id_comp]
  rw [mate_conj _ _ (LeftRigidCategory.leftDual (𝟙_ C)) (hld exactPairingUnit),
    leftAdjointMate_id, Category.comp_id]
  change (leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit).inv ≫
    @leftAdjointMate C _ _ _ _ (LeftRigidCategory.leftDual _) (LeftRigidCategory.leftDual _)
      (leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit).hom = _
  rw [he]

variable (C) in
/-- H6, at the statement of `Isotopy.Props`: `PivotalUnit.pivotLeftDual` (the same statement). -/
theorem pivotLeftDual' : PivotLeftDualProp C := PivotalUnit.pivotLeftDual

variable (C) in
/-- H1: `evalWhisker_of_appendAssoc` at K. -/
theorem evalWhisker : EvalWhiskerProp.{w} C := evalWhisker_of_appendAssoc (appendAssoc C)

variable (C) in
/-- W2: `capWProp_of` at L and K. -/
theorem capW_eval : CapWProp.{w} C := capWProp_of (layEval C) (appendAssoc C)

variable (C) in
/-- W3: `cupWProp_of` at L and K. -/
theorem cupW_eval : CupWProp.{w} C := cupWProp_of (layEval C) (appendAssoc C)

variable (C) in
/-- W4: `rotMate_of` at K, K0, H1, W2, W3. -/
theorem rotMate : RotMateProp.{w} C :=
  rotMate_of (appendAssoc C) (appendNil C) (evalWhisker C) (capW_eval C) (cupW_eval C)

variable (C) in
/-- H5: the full turn of a box evaluates to the box (`rotation_of` at W4 and W5). -/
theorem rotation : RotationProp.{w} C := rotation_of (rotMate C) PivotalWord.wordPivot

end CategoryTheory.PivotalIsotopy
