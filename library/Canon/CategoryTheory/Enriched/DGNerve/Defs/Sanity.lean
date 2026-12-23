import Canon.CategoryTheory.Enriched.DGNerve.Defs
import Mathlib.Algebra.Algebra.Bilinear

namespace DGNerveDataSanity

open CategoryTheory DGNerve

/-- The unit of the built lax structure of `τ≥0` is the identity of `ℤ` in degree `0`. -/
theorem truncData_epsPin_row : TruncEpsPin truncData := truncData_epsPin

/-- The product of the built lax structure of `τ≥0` is `ιτ ⊗ ιτ` on every summand. -/
theorem truncData_muPin_row : TruncMuPin truncData := truncData_muPin

/-- The vertex map `Z_0(K) → (Γ τ≥0 K)_⦋0⦌` is split by the splitting's inverse. -/
theorem cycleToVertex_vertexToCycle_row (K : ChainComplex A ℤ) :
    cycleToVertex K ≫ vertexToCycle K = 𝟙 _ :=
  cycleToVertex_vertexToCycle K

/-- The dg composition on one summand sends `g ⊗ f` to `g ∘ f`: Lurie's order, no sign. -/
theorem dgCompSummand_tmul_row (C : Type) [EnrichedDGCategory.{0} ℤ C] (X Y Z : C) (p q n : ℤ)
    (h : p + q = n) (g : (homZ ℤ C Y Z).X p) (f : (homZ ℤ C X Y).X q) :
    dgCompSummand ℤ X Y Z p q n h (g ⊗ₜ f) = EnrichedDGCategory.comp (k := ℤ) p q n h g f :=
  dgCompSummand_tmul ℤ X Y Z p q n h g f

/-- The complex of the graded ring `ℤ[t, t⁻¹]`, `|t| = 1`, with zero differential: `ℤ` in every
degree. -/
@[reducible] noncomputable def laurentFlat : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- The one-object dg category of `ℤ[t, t⁻¹]` with zero differential: composition is the
product of `ℤ`, the identity is `1`. -/
@[instance_reducible]
noncomputable def laurentFlatDG : EnrichedDGCategory.{0} ℤ PUnit.{1} where
  hom _ _ := laurentFlat
  comp _ _ _ _ := LinearMap.mul ℤ ℤ
  id _ := (1 : ℤ)
  leibniz _ _ _ _ _ _ _ _ _ _ g f := by simp
  id_comp _ f := one_mul f
  comp_id _ g := mul_one g
  assoc _ _ _ _ _ _ _ _ _ _ h g f := mul_assoc h g f

/-- In the model, the summand composition sends `1 ⊗ 1` in degree `(1, 1)` to `1 ≠ 0`. -/
theorem laurentFlat_comp_one :
    @dgCompSummand ℤ _ PUnit.{1} laurentFlatDG PUnit.unit PUnit.unit PUnit.unit 1 1 2 rfl
      ((1 : ℤ) ⊗ₜ (1 : ℤ)) = (1 : ℤ) :=
  (@dgCompSummand_tmul ℤ _ PUnit.{1} laurentFlatDG PUnit.unit PUnit.unit PUnit.unit 1 1 2 rfl
    (1 : ℤ) (1 : ℤ)).trans (mul_one (1 : ℤ))

end DGNerveDataSanity

