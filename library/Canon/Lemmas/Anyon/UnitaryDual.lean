/-
Unitary duals of simple charges.
-/
import Canon.Anyon.MeasurementOnly.Charge
import Canon.Lemmas.TensorCat.CStar.NormalizedPairing

/-!
# Unitary duals of simple charges

* `Anyon.nonempty_unitaryDual`: every simple object has a unitary dual.
* `Anyon.UnitaryDual.exactPairing`, `Anyon.UnitaryDual.dim_pos`: what a unitary dual gives.
* `Anyon.UnitaryDual.unitPair`, `Anyon.UnitaryDual.unitPair'`: the normalised pairs, which are
  unit states with snake `1/d`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped ComplexOrder

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- Every simple object has a unitary dual. -/
theorem nonempty_unitaryDual (a : C) [Simple a] : Nonempty (UnitaryDual a) := by
  obtain ⟨T, ⟨p⟩⟩ := IsMultitensor.exists_rightDual ℂ a
  obtain ⟨q, d, -, h₁, h₂⟩ := exists_exactPairing_normalized p
  exact ⟨{
    dual := T
    coev := q.coevaluation'
    coev' := dagger q.evaluation'
    zigzag := by rw [dagger_dagger]; exact q.evaluation_coevaluation'
    zigzag_dual := by rw [dagger_dagger]; exact q.coevaluation_evaluation'
    balanced := by rw [h₁, dagger_dagger, h₂] }⟩

namespace UnitaryDual

variable {a : C} [Simple a] (p : UnitaryDual a)

/-- The exact pairing of a simple object with its unitary dual. -/
@[instance_reducible] noncomputable def exactPairing : ExactPairing a p.dual where
  coevaluation' := p.coev
  evaluation' := dagger p.coev'
  coevaluation_evaluation' := p.zigzag_dual
  evaluation_coevaluation' := p.zigzag

/-- The coevaluation of a unitary dual is not zero. -/
theorem coev_ne_zero : p.coev ≠ 0 :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  letI := p.exactPairing
  CategoryTheory.Semisimple.coevaluation_ne_zero a p.dual (id_nonzero a)

/-- The loop of a unitary dual is its dimension. -/
theorem coev_comp_dagger : p.coev ≫ dagger p.coev = (p.dim : ℂ) • 𝟙 (𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  rw [comp_dagger_eq_daggerInner_smul]
  congr 1
  exact Complex.ext rfl (Complex.nonneg_iff.1 (daggerInner_self_nonneg p.coev)).2.symm

/-- The dimension of a unitary dual is positive. -/
theorem dim_pos : 0 < p.dim := by
  have := IsFusion.simple_unit ℂ C
  refine lt_of_le_of_ne (Complex.nonneg_iff.1 (daggerInner_self_nonneg p.coev)).1 fun h => ?_
  refine p.coev_ne_zero (IsCStarCat.eq_zero_of_comp_dagger_self _ ?_)
  rw [p.coev_comp_dagger, show p.dim = 0 from h.symm, Complex.ofReal_zero, zero_smul]

/-- The normalised state of a pair `(a, a*)`. -/
noncomputable def unitPair : 𝟙_ C ⟶ a ⊗ p.dual :=
  (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev

/-- The normalised state of a pair `(a*, a)`. -/
noncomputable def unitPair' : 𝟙_ C ⟶ p.dual ⊗ a :=
  (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev'

/-- The factor that normalises the coevaluations. -/
theorem inv_sqrt_mul_self :
    (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) * (p.dim : ℂ) =
      1 := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt p.dim_pos.le, inv_mul_cancel₀ p.dim_pos.ne', Complex.ofReal_one]

/-- The normalised pair is a unit state. -/
theorem unitPair_isometry : p.unitPair ≫ dagger p.unitPair = 𝟙 (𝟙_ C) := by
  rw [unitPair, dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, p.coev_comp_dagger,
    smul_smul, p.inv_sqrt_mul_self, one_smul]

/-- The normalised pair in the other order is a unit state. -/
theorem unitPair'_isometry : p.unitPair' ≫ dagger p.unitPair' = 𝟙 (𝟙_ C) := by
  rw [unitPair', dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, ← p.balanced,
    p.coev_comp_dagger, smul_smul, p.inv_sqrt_mul_self, one_smul]

/-- The snake of the two normalised pairs is the inverse of the dimension. -/
theorem unitPair_snake :
    (λ_ a).inv ≫ p.unitPair ▷ a ≫ (α_ a p.dual a).hom ≫ a ◁ dagger p.unitPair' ≫ (ρ_ a).hom =
      ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  rw [unitPair, unitPair', dagger_smul, Complex.conj_ofReal]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt p.dim_pos.le]
  rw [reassoc_of% p.zigzag]
  simp

end UnitaryDual

end Anyon
