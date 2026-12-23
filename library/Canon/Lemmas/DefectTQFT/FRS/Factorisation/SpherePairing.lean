/-
The multiples of the value of the two-point sphere as a pairing of bulk fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.BulkLoop
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkPairing
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Premodular

/-!
# The pairing of bulk fields on the sphere

The value of two bulk fields, each with the unit in the middle, through two copairings and the
form of the algebra is a multiple of the identity of the unit.  Up to a number other than zero
the multiples are a perfect pairing of the fields.

## Main results

* `DefectTQFT.bulkFieldsEquivCentral_eq_bareField`: a central morphism is a field with the unit
  in the middle.
* `DefectTQFT.exists_spherePairing`: the pairing of the multiples.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A]

/-- The central morphism of a bulk field is the field with the unit in the middle. -/
theorem bulkFieldsEquivCentral_eq_bareField {U V : C} (φ : bulkFields k A U V) :
    (bulkFieldsEquivCentral k U V φ).1 = bareField A φ.1 := by
  change ((ρ_ U).inv ≫ U ◁ η[A]) ▷ V ≫ φ.1 = _
  rw [bareField]
  monoidal

variable [RightRigidCategory C] [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
  {U U' V V' : C} [ExactPairing U U'] [ExactPairing V V']

variable (k) in
/-- **The multiples of the value of the two-point sphere pair the bulk fields perfectly.** -/
theorem exists_spherePairing (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A)
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {r : k} (hr : r ≠ 0) :
    ∃ P : bulkFields k A U V →ₗ[k] bulkFields k A U' V' →ₗ[k] k,
      (∀ φ φ', copairedValue (bareField A φ.1) (bareField A φ'.1) =
        (r * P φ φ') • 𝟙 (𝟙_ C)) ∧ P.IsPerfPair := by
  have hC := TensorCat.IsTensor.unit_end (k := k) (C := C)
  let Q : (U ⊗ V ⟶ A) →ₗ[k] (U' ⊗ V' ⟶ A) →ₗ[k] k :=
    LinearMap.mk₂ k (fun f g => r⁻¹ * TensorCat.endScalar k (copairedValue f g))
      (fun f f' g => by
        simp [copairedValue, MonoidalPreadditive.add_tensor, TensorCat.endScalar_add hC, mul_add])
      (fun c f g => by
        simp [copairedValue, TensorCat.endScalar_smul hC, MonoidalLinear.smul_whiskerRight,
          MonoidalCategory.tensorHom_def, mul_left_comm])
      (fun f g g' => by
        simp [copairedValue, MonoidalPreadditive.tensor_add, TensorCat.endScalar_add hC, mul_add])
      (fun c f g => by
        simp [copairedValue, TensorCat.endScalar_smul hC,
          MonoidalCategory.tensorHom_def, mul_left_comm])
  have hQ : ∀ f g, copairedValue f g = (r * Q f g) • 𝟙 (𝟙_ C) := fun f g => by
    change _ = (r * (r⁻¹ * _)) • _
    rw [← _root_.mul_assoc, mul_inv_cancel₀ hr, _root_.one_mul,
      TensorCat.endScalar_smul_id_eq hC]
  refine ⟨_, fun φ φ' => ?_, isPerfPair_bulkFields hμΔ hA Q hr hQ⟩
  rw [← bulkFieldsEquivCentral_eq_bareField, ← bulkFieldsEquivCentral_eq_bareField]
  exact hQ _ _

end DefectTQFT

end
