/-
The values of the drawings at one colour of the new core cancel.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkFields
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Handle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Column
import Canon.Lemmas.FrobeniusSchur.Bantay

/-!
# The values of the drawings at one colour

At one colour of the core the arches of the dual bases of bulk fields, weighted by the dimensions,
sum to a multiple of the arch of the ring, in the boundaries of the drawings in the column.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.sum_fieldValues_eq_ringValue`: the sum.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open RibbonDiagramB (boundary rowEval)
open DefectTQFT.FrobeniusNetwork.Standard (up)

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {A : C} [FrobeniusObj A]

/-- **The drawings of the fields have the value of that of the ring.** -/
theorem sum_fieldValues_eq_ringValue (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) {I : Type} [Fintype I] (U : I → C)
    (bar : I → I) (e : ∀ i, U i ≅ (U (bar i))ᘁ) (hU : ∀ i, Simple (U i))
    (hall : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i)) (j : I)
    (P : ∀ i, bulkFields k A (U i) (U j) →ₗ[k] bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] k)
    (hP : letI := fun i => handlePairing θ (e i)
      ∀ i φ φ', copairedValue (bulkFieldsEquivCentral k (U i) (U j) φ).1
        (bulkFieldsEquivCentral k (U (bar i)) (U (bar j)) φ').1 =
          (TensorCat.ribbonScalarDim k θ (U i) * TensorCat.ribbonScalarDim k θ (U j) / D *
            P i φ φ') • 𝟙 (𝟙_ C))
    {n : I → ℕ} (b : ∀ i, Module.Basis (Fin (n i)) k (bulkFields k A (U i) (U j)))
    (b' : ∀ i, Fin (n i) → bulkFields k A (U (bar i)) (U (bar j)))
    (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : _ → k) a') :
    letI := fun i => handlePairing θ (e i)
    ∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ a,
        (TensorCat.ribbonScalarDim k θ (U i))⁻¹ • ((rowEval (up (U j) ⊗ up (U (bar j)))).hom ≫
          fieldArch A (bulkFieldsEquivCentral k (U i) (U j) (b i a)).1
            (bulkFieldsEquivCentral k (U (bar i)) (U (bar j)) (b' i a)).1 ≫
          (rowEval (up A ⊗ up A)).inv) =
      (TensorCat.ribbonScalarDim k θ (U j) / D) • ((rowEval (up (U j) ⊗ up (U (bar j)))).hom ≫
        ringArch A ((e j).hom ▷ U (bar j) ≫ ε_ (U (bar j)) ((U (bar j))ᘁ : C)) ≫
          (rowEval (up A ⊗ up A)).inv) := by
  let := fun i => handlePairing θ (e i)
  obtain ⟨_, _⟩ := hθ.1
  have := hθ.1.1
  have hD0 : D ≠ 0 := fun h =>
    TensorCat.IsModular.premodularDim_ne_zero k hθ (by rw [← hD, h, zero_pow two_ne_zero])
  have hd0 : ∀ i, TensorCat.ribbonScalarDim k θ (U i) ≠ 0 := fun i =>
    have := hU i
    TensorCat.ribbonScalarDim_ne_zero k θ (U i)
  have key := sum_bulk_fieldArch_eq_ringArch_handlePairing hθ.1.2 hμΔ hA U bar e hU hall j
    (r := fun i => TensorCat.ribbonScalarDim k θ (U i) * TensorCat.ribbonScalarDim k θ (U j) / D)
    (fun i => div_ne_zero (mul_ne_zero (hd0 i) (hd0 j)) hD0) P hP b b' hb
  let Φ : (U j ⊗ U (bar j) ⟶ A ⊗ A) →ₗ[k] _ :=
    (Linear.leftComp k _ (rowEval (up (U j) ⊗ up (U (bar j)))).hom).comp
      (Linear.rightComp k _ (rowEval (up A ⊗ up A)).inv)
  change ∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ a,
      (TensorCat.ribbonScalarDim k θ (U i))⁻¹ • Φ (fieldArch A _ _) = _ • Φ _
  refine Eq.trans ?_ (congrArg (fun x => (TensorCat.ribbonScalarDim k θ (U j) / D) • Φ x) key)
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => congrArg (· • _) ?_
  field_simp [hd0 i, hd0 j]

end DefectTQFT.FRS

end
