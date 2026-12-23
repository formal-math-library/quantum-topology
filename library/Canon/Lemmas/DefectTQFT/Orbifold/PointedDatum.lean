/-
The special orbifold data on the lines of a pointed category.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.FurtherNotions.SpecialDatum.UnitScalars
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedLinear
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# Special orbifold data on lines

In the pointed category of a bicharacter with the twist `q(x) = b(x, x)` an object `g` is a
special orbifold datum with trivial algebra, for every surface weight `c`: then `α = 1 / (q c²)`,
`ᾱ = q / c²` and `φ = 1 / c`.

* `DefectTQFT.SpecialDatumSanity.pointedDatum`: this datum, the example of the tests.
-/

namespace DefectTQFT.SpecialDatumSanity

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat TensorCat.Pointed BraidedCategory

attribute [local instance] FrobeniusObj.instTensorUnit Pointed.fact_prime_seven

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] (b : Bicharacter G k)

theorem bichar_zero_left (y : G) : b.toFun 0 y = 1 := Pointed.Bicharacter.zero_left b y

theorem bichar_zero_right (y : G) : b.toFun y 0 = 1 := Pointed.Bicharacter.zero_right b y

/-- The bimodule structure of a line over the trivial algebra. -/
def lineBimodule (g : G) :
    BimoduleStructure (𝟙_ (Pointed b)) (𝟙_ (Pointed b) ⊗ 𝟙_ (Pointed b)) (⟨g⟩ : Pointed b) where
  actLeft := (λ_ _).hom
  actRight := ofScalar 1 (by simp)
  one_actLeft := hom_ext (by simp [MonObj.one_def])
  mul_actLeft := hom_ext (by simp [MonObj.mul_def])
  actRight_one := hom_ext (by simp [MonObj.one_def, MonObj.tensorObj.one_def])
  actRight_mul := hom_ext (by
    simp [MonObj.mul_def, MonObj.tensorObj.mul_def, tensorμ, bichar_zero_left])
  actLeft_actRight := hom_ext (by simp)

theorem scalar_unit_one : scalar η[𝟙_ (Pointed b)] = (1 : k) := rfl

theorem scalar_unit_mul : scalar μ[𝟙_ (Pointed b)] = (1 : k) := rfl

theorem scalar_unit_comul : scalar Δ[𝟙_ (Pointed b)] = (1 : k) := scalar_leftUnitor_inv _

theorem scalar_unit_counit : scalar ε[𝟙_ (Pointed b)] = (1 : k) := rfl

theorem scalar_lineBimodule_actLeft (g : G) : scalar (lineBimodule b g).actLeft = (1 : k) := rfl

theorem scalar_lineBimodule_actRight (g : G) : scalar (lineBimodule b g).actRight = (1 : k) := rfl

/-- The datum on the line `g` with surface weight `c`. -/
def pointedDatum (g : G) (c : kˣ) :
    SpecialOrbifoldDatum k (Pointed.quadraticTwist b) where
  exists_mulEquiv_end := FurtherNotions.UnitScalars.exists_mulEquiv_pointed b
  isRibbon := Pointed.isRibbon_quadraticTwist b
  A := 𝟙_ (Pointed b)
  comul_mul := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom])
  symmetric := by
    refine hom_ext ?_
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, pairingMapRight,
      pairingMapLeft, coevaluationTwisted,
      Pointed.quadraticTwist, Bicharacter.quadratic, bichar_zero_left]
  T := ⟨g⟩
  bimodule := lineBimodule b g
  alpha := ofScalar ↑((b.toFun g g * c ^ 2)⁻¹) rfl
  alphaBar := ofScalar ↑(b.toFun g g * (c ^ 2)⁻¹) rfl
  psi := isoOfUnit c rfl
  phi := c⁻¹
  psi_mul_left := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom])
  psi_mul_right := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom])
  contraction_alpha := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, contraction,
      actFactorSnd, lineBimodule])
  alpha_contraction := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, contraction,
      actFactorFst, lineBimodule])
  contraction_alphaBar := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, contraction,
      actFactorFst, lineBimodule])
  alphaBar_contraction := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, contraction,
      actFactorSnd, lineBimodule])
  alpha_left := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actFirstLeft,
      lineBimodule])
  alpha_right_first := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actFirstRight,
      actSecondRight, actFactorFst, lineBimodule, crossLeftwards, bichar_zero_right])
  alpha_right_second := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actSecondRight,
      actFactorFst, actFactorSnd, lineBimodule])
  alpha_right_third := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actFirstRight,
      actSecondRight, actFactorSnd, lineBimodule, crossLeftwards, bichar_zero_left])
  alphaBar_left := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actFirstLeft,
      lineBimodule])
  alphaBar_right_first := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actFirstRight,
      actSecondRight, actFactorFst, lineBimodule, crossLeftwards, bichar_zero_right])
  alphaBar_right_second := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actSecondRight,
      actFactorFst, actFactorSnd, lineBimodule])
  alphaBar_right_third := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actFirstRight,
      actSecondRight, actFactorSnd, lineBimodule, crossLeftwards, bichar_zero_left])
  pentagon := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, actLeftBy,
      lineBimodule]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)
  alphaBar_alpha := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, contraction,
      actLeftBy, actFactorFst, lineBimodule]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)
  alpha_alphaBar := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, contraction,
      actLeftBy, actFactorSnd, lineBimodule]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)
  crossed_alpha_alphaBar := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, Iso.trans_hom,
      Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, crossedCap, crossedCup, monoidalComp,
      MonoidalCoherence.iso, evaluationTwisted,
      dualActRight, coevaluationTwisted, contraction, actRightBy, actFactorFst, actFactorSnd,
      lineBimodule, Pointed.quadraticTwist, Bicharacter.quadratic,
      b.neg_left, b.neg_right]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)
  crossed_alphaBar_alpha := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, Iso.trans_hom,
      Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, crossedCap, crossedCup, monoidalComp,
      MonoidalCoherence.iso, evaluationTwisted,
      dualActRight, coevaluationTwisted, contraction, actRightBy, actFactorFst, actFactorSnd,
      lineBimodule, Pointed.quadraticTwist, Bicharacter.quadratic,
      b.neg_left, b.neg_right]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)
  bent_alpha_alphaBar := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, Iso.trans_hom,
      Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bentLeftTop, bentLeftBottom,
      monoidalComp, MonoidalCoherence.iso, evaluationTwisted,
      dualActLeft, coevaluationTwisted, contraction, actRightBy, actLeftBy, actFactorSnd,
      lineBimodule, Pointed.quadraticTwist, Bicharacter.quadratic,
      b.neg_left, b.neg_right]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)
  bent_alphaBar_alpha := hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, Iso.trans_hom,
      Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bentLeftTop, bentLeftBottom,
      monoidalComp, MonoidalCoherence.iso, evaluationTwisted,
      dualActRight, coevaluationTwisted, contraction, actRightBy, actLeftBy, actFactorFst,
      actFactorSnd, lineBimodule, Pointed.quadraticTwist, Bicharacter.quadratic,
      b.neg_left, b.neg_right]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)
  loop_fst_snd := Eq.trans (hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom, evaluationTwisted,
      actRightBy, actFactorFst, actFactorSnd, lineBimodule,
      Pointed.quadraticTwist, Bicharacter.quadratic, b.neg_right]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)) (comp_comp_smul_one _ _ _ _).symm
  loop_zero_fst := Eq.trans (hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom,
      coevaluationTwisted, actRightBy, actLeftBy, actFactorFst, actFactorSnd, lineBimodule,
      Pointed.quadraticTwist, Bicharacter.quadratic, b.neg_right, b.neg_left]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)) (comp_comp_smul_one _ _ _ _).symm
  loop_zero_snd := Eq.trans (hom_ext (by
    simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
      scalar_associator_hom, scalar_associator_inv, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
      scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_unit_one, scalar_unit_mul,
      scalar_unit_comul, scalar_unit_counit, scalar_lineBimodule_actLeft,
      scalar_lineBimodule_actRight, scalar_ofScalar, scalar_isoOfUnit_hom, scalar_isoOfUnit_inv,
      scalar_braiding_hom, scalar_braiding_inv, scalar_coevaluation, scalar_evaluation, scalar_smul,
      scalar_autOfUnits_hom_app, deg_tensorUnit, deg_tensorObj, deg_rightDual, _root_.one_mul,
      _root_.mul_one,
      bichar_zero_left, bichar_zero_right, inv_one, Units.val_one, Iso.symm_hom,
      coevaluationTwisted, actRightBy, actLeftBy, actFactorFst, actFactorSnd, lineBimodule,
      Pointed.quadraticTwist, Bicharacter.quadratic, b.neg_right, b.neg_left]
    have hq := (b.toFun g g).ne_zero
    have hc := c.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, smul_eq_mul, zpow_neg, inv_inv, inv_zpow']
    field_simp)) (comp_comp_smul_one _ _ _ _).symm

end DefectTQFT.SpecialDatumSanity
