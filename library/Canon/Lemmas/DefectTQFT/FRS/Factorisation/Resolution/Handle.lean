/-
Dual bases of bulk fields joined through the coupons of the handles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Bulk
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Premodular

/-!
# The resolution by bulk fields in a family of simple objects

An identification of `U` with the right dual of `U'` makes `U'` a dual of `U`, the twist closing
the loop on the other side.  For representatives of the simple classes, identified in this way
with duals, dual bases of bulk fields at the arch give the cap inside one ring, and the cap is the
identification followed by the evaluation.

## Main definitions

* `DefectTQFT.handlePairing`: the duality of an identification with a right dual.

## Main results

* `DefectTQFT.backEval_handlePairing`: its evaluation from the other side.
* `DefectTQFT.sum_bulk_fieldArch_eq_ringArch_handlePairing`: the resolution by bulk fields.
-/

universe w' w v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The duality which an identification of `U` with the right dual of `U'` gives. -/
@[instance_reducible]
def handlePairing (θ : 𝟭 C ≅ 𝟭 C) {U U' : C} (e : U ≅ (U'ᘁ : C)) : ExactPairing U U' :=
  letI := TensorCat.twistedPairing θ U'
  exactPairingCongrLeft e

/-- **The evaluation from the other side is the identification and the evaluation.** -/
theorem backEval_handlePairing (θ : 𝟭 C ≅ 𝟭 C) {U U' : C} (e : U ≅ (U'ᘁ : C)) :
    letI := handlePairing θ e
    backEval θ U U' = e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) := by
  change U ◁ θ.inv.app U' ≫ (β_ U' U).inv ≫ U' ◁ e.hom ≫
    θ.hom.app U' ▷ (U'ᘁ : C) ≫ (β_ U' (U'ᘁ : C)).hom ≫ ε_ U' (U'ᘁ : C) = _
  obtain ⟨t, ht⟩ : ∃ t : U' ⟶ U', θ.inv.app U' = t := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : U' ⟶ U', θ.hom.app U' = s := ⟨_, rfl⟩
  have hts : t ≫ s = 𝟙 U' := by
    rw [← ht, ← hs]
    exact θ.inv_hom_id_app U'
  rw [ht, hs]
  dsimp only [Functor.id_obj]
  rw [← braiding_inv_naturality_left_assoc, ← braiding_inv_naturality_right_assoc,
    Iso.inv_hom_id_assoc, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hts,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [TensorCat.IsFusion k C] {A : C} [FrobeniusObj A]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- **Bulk fields of simple types at the arch give the cap inside one ring.** -/
theorem sum_bulk_fieldArch_eq_ringArch_handlePairing (hθ : TensorCat.IsRibbon θ)
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A)
    {I : Type w'} [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ ((U (bar i))ᘁ : C))
    (hU : ∀ i, Simple (U i)) (huniq : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i))
    (j : I) {r : I → k} (hr : ∀ i, r i ≠ 0)
    (P : ∀ i, bulkFields k A (U i) (U j) →ₗ[k] bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] k)
    (hP : letI := fun i => handlePairing θ (e i)
      ∀ i φ φ', copairedValue (bulkFieldsEquivCentral k (U i) (U j) φ).1
        (bulkFieldsEquivCentral k (U (bar i)) (U (bar j)) φ').1 =
          (r i * P i φ φ') • 𝟙 (𝟙_ C))
    {K : I → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (b : ∀ i, Module.Basis (K i) k (bulkFields k A (U i) (U j)))
    (b' : ∀ i, K i → bulkFields k A (U (bar i)) (U (bar j)))
    (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : K i → k) a') :
    letI := fun i => handlePairing θ (e i)
    ∑ i, (TensorCat.ribbonScalarDim k θ (U i) / r i) •
        ∑ a, fieldArch A (bulkFieldsEquivCentral k (U i) (U j) (b i a)).1
          (bulkFieldsEquivCentral k (U (bar i)) (U (bar j)) (b' i a)).1 =
      ringArch A ((e j).hom ▷ U (bar j) ≫ ε_ (U (bar j)) ((U (bar j))ᘁ : C)) := by
  let := fun i => handlePairing θ (e i)
  have hC := TensorCat.IsTensor.unit_end (k := k) (C := C)
  have hid := TensorCat.id_ne_zero_of_bijective_algebraMap hC
  let Q : ∀ i, (U i ⊗ U j ⟶ A) →ₗ[k] (U (bar i) ⊗ U (bar j) ⟶ A) →ₗ[k] k := fun i =>
    LinearMap.mk₂ k (fun f g => (r i)⁻¹ * TensorCat.endScalar k (copairedValue f g))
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
  obtain ⟨D⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) U
    (fun S hS => (huniq S hS).exists) (A ⊗ U (bar j))
  have o : HomOrthogonal U := FSymbol.homOrthogonal_of_simple (k := k) U hU fun s t h =>
    (huniq (U s) (hU s)).unique ⟨Iso.refl _⟩ h
  rw [← backEval_handlePairing θ (e j)]
  refine sum_bulk_fieldArch_eq_ringArch hμΔ hA hθ D o
    (fun i f => have := hU i; FSymbol.exists_eq_smul_id_of_simple (U i) f)
    (fun i => have := hU i; TensorCat.ribbonScalarDim_ne_zero k θ (U i))
    (fun i => (TensorCat.endScalar_smul_id_eq hC _).symm) hr Q (fun i f g => ?_) b b'
    (fun i a a' => ?_)
  · change _ = (r i * ((r i)⁻¹ * _)) • _
    rw [← _root_.mul_assoc, mul_inv_cancel₀ (hr i), _root_.one_mul,
      TensorCat.endScalar_smul_id_eq hC]
  · change (r i)⁻¹ * TensorCat.endScalar k _ = _
    rw [hP, TensorCat.endScalar_smul_id k hid, ← _root_.mul_assoc,
      inv_mul_cancel₀ (hr i), _root_.one_mul, hb]

end DefectTQFT

end
