/-
Tests of the preferred square root of the dimension of `C_A`.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory.Sanity
import Canon.DefectTQFT.Orbifold.CrossingDimension
import Canon.Lemmas.FurtherTheory.Orbifold.MatrixFusion
import Canon.Lemmas.FurtherTheory.Orbifold.Modular
import Canon.Lemmas.FurtherTheory.Orbifold.Rescaling

/-!
# Tests of `FurtherTheory.crossingSqrtDim`

For every simple datum in a modular category it is a square root of the dimension of `C_A`.  For
the datum of `ℤ/2`, in which the algebra has rank two, it is `± 2`, and `C_A` has dimension `4`.
-/

namespace FurtherTheory.CrossingDimensionSanity

universe v u

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

section General

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  (r : { r : k // r ^ 2 = TensorCat.premodularDim k θ })

/-- It is the quotient `SpecialOrbifoldDatum.sqrtDim`, at a square root of the dimension. -/
theorem crossingSqrtDim_eq_sqrtDim : crossingSqrtDim D r = D.sqrtDim r := rfl

/-- The other square root of the dimension of `C` gives the other one of that of `C_A`. -/
theorem crossingSqrtDim_neg :
    crossingSqrtDim D ⟨-r, (neg_sq r.1).trans r.2⟩ = -crossingSqrtDim D r :=
  neg_div _ _

/-- It does not change when the weights `ψ`, `φ` of the datum become `c ψ`, `c⁻¹ φ`. -/
theorem crossingSqrtDim_rescaledDatum [TensorCat.IsFusion k C] (c : kˣ) :
    crossingSqrtDim (rescaledDatum D c) r = crossingSqrtDim D r := by
  have h : TensorCat.endScalar k (TensorCat.ribbonTrace θ
      (((c : k) • D.psi.hom) ≫ ((c : k) • D.psi.hom) ≫ ((c : k) • D.psi.hom) ≫
        ((c : k) • D.psi.hom))) = (c : k) ^ 4 * TensorCat.endScalar k (TensorCat.ribbonTrace θ
          (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) := by
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [TensorCat.ribbonTrace_smul, TensorCat.endScalar_smul TensorCat.IsFusion.unit_end]
    ring
  refine (congrArg (fun t => r.1 / ((((c⁻¹ * D.phi) ^ 4 : kˣ) : k) * t)) h).trans ?_
  rw [crossingSqrtDim, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_pow,
    mul_right_comm, ← mul_pow, inv_mul_cancel, one_pow, one_mul]

variable [IsAlgClosed k] [CharZero k] {D}

/-- For a simple datum in a modular category, `C_A` with the structure of the bubble diagrams is
modular, and this is a square root of its dimension. -/
theorem exists_modular_crossingSqrtDim_sq_eq (hC : TensorCat.IsModular k θ) (hD : D.IsSimple) :
    ∃ (_ : MonoidalCategory D.CrossingObject) (_ : BraidedCategory D.CrossingObject)
      (_ : RightRigidCategory D.CrossingObject) (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
      (L : (CrossingObject.forget D).LaxMonoidal), D.IsCanonicalStructure θ' L ∧
        TensorCat.IsModular k θ' ∧
          crossingSqrtDim D r ^ 2 = TensorCat.premodularDim k θ' :=
  Orbifold.exists_isCanonicalStructure_isModular hC hD r.2

end General

section GroupTwo

open DefectTQFT.RelationModel

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- For the datum of `ℤ/2` it is twice the square root `± 1` of the dimension of the category of
vector spaces. -/
theorem crossingSqrtDim_two
    (r : { r : ℂ // r ^ 2 = TensorCat.premodularDim ℂ (Iso.refl (𝟭 HMat)) }) :
    crossingSqrtDim twoDatum r = 2 * r :=
  CrossingCategorySanity.sqrtDim_two r

/-- So its square is `4`, the dimension of the centre of the vector spaces graded by `ℤ/2`. -/
theorem crossingSqrtDim_two_sq
    (r : { r : ℂ // r ^ 2 = TensorCat.premodularDim ℂ (Iso.refl (𝟭 HMat)) }) :
    crossingSqrtDim twoDatum r ^ 2 = 4 := by
  rw [crossingSqrtDim_two, mul_pow, r.2, premodularDim_hMat]
  norm_num

/-- For the direct sum of two trivial data, which is not simple, the formula gives `r / 2`. -/
theorem crossingSqrtDim_points
    (r : { r : ℂ // r ^ 2 = TensorCat.premodularDim ℂ (Iso.refl (𝟭 HMat)) }) :
    crossingSqrtDim pointDatum r = r / 2 := by
  have h : TensorCat.endScalar ℂ (TensorCat.ribbonTrace (Iso.refl (𝟭 HMat))
      (𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg ≫ 𝟙 twoAlg)) = 2 := by
    simp only [Category.comp_id]
    rw [endScalar_ribbonTrace_hMat]
    simp [SLnSkein.RMat.id_apply]
  refine (congrArg (fun t => r.1 / ((((1 : ℂˣ) ^ 4 : ℂˣ) : ℂ) * t)) h).trans ?_
  simp

end GroupTwo

end FurtherTheory.CrossingDimensionSanity
