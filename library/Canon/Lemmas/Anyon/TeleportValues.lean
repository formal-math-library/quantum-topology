/-
The values of the states and of the vacuum projection in anyonic teleportation.
-/
import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.ProtocolProbability
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.TensorCat.Measurement.Reach

/-!
# The values in anyonic teleportation

The states before and after teleportation are unit states, and projecting the first onto the
vacuum of the pair `A B` gives `1/d` times the second, by the zigzag identity. So this outcome
has probability `1/d²` and leaves the second state.

## Main results

* `Anyon.isUnitState_teleportState_false`, `Anyon.isUnitState_teleportState_true`.
* `Anyon.teleportPairProj_input_vacuum`: the projection of `φ_in` is `d⁻¹ • φ_out`.
* `Anyon.outcomeProbability_teleportState_false`, `Anyon.postMeasurement_teleportState_false`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)
  {t y : C}

/-- An isometry stays one beside further factors. -/
theorem whiskerLeft_isometry {X Y : C} {f : X ⟶ Y}
    (hf : f ≫ dagger f = 𝟙 X) (y : C) : (y ◁ f) ≫ dagger (y ◁ f) = 𝟙 (y ⊗ X) := by
  rw [IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, hf,
    MonoidalCategory.whiskerLeft_id]

section Simple

variable [Simple t] {ψ : t ⟶ y ⊗ a}

/-- The state before teleportation is a unit state. -/
theorem isUnitState_teleportState_false (hψ : IsUnitState ψ) : IsUnitState (teleportState p false ψ) :=
  (stateNormSq_comp_isometry ψ
    (whiskerLeft_isometry (pairBehind_isometry p.unitPair'_isometry a) y)).trans hψ

/-- The state after teleportation is a unit state. -/
theorem isUnitState_teleportState_true (hψ : IsUnitState ψ) : IsUnitState (teleportState p true ψ) :=
  (stateNormSq_comp_isometry ψ
    (whiskerLeft_isometry (pairFirst_isometry p.unitPair_isometry a) y)).trans hψ

end Simple

/-- The vacuum projection of `A B` is the projection onto the normalised pair. -/
theorem atFirst_chargeProj_unit :
    atFirst (chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual)) a =
      dagger (pairFirst p.unitPair a) ≫ pairFirst p.unitPair a := by
  rw [dagger_pairFirst_comp, chargeProj_unit_eq p.exactPairing p.unitPair_isometry]

/-- Projecting `φ_in` onto the vacuum of the pair `A B` gives `d⁻¹ • φ_out`. -/
theorem teleportPairProj_input_vacuum (ψ : t ⟶ y ⊗ a) :
    teleportPairProj p true (SimpleClass.unit ℂ C) (teleportState p false ψ) =
      ((p.dim⁻¹ : ℝ) : ℂ) • teleportState p true ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  change (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair')) ≫
      y ◁ atFirst (chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual)) a =
    ((p.dim⁻¹ : ℝ) : ℂ) • (ψ ≫ y ◁ pairFirst p.unitPair a)
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, atFirst_chargeProj_unit p,
    ← Category.assoc ((ρ_ a).inv ≫ a ◁ p.unitPair')]
  have h := congrArg dagger
    ((pairFirst_comp_dagger_pairBehind p.unitPair p.unitPair').trans p.unitPair_snake)
  rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_ofReal] at h
  rw [h, Linear.smul_comp, Category.id_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

variable [Simple t] {ψ : t ⟶ y ⊗ a}

/-- The effect of an outcome of a measurement of a pair is an orthogonal projection: its
expectation is the squared norm of the projected state. -/
theorem re_stateInner_teleportPairProj (b : Bool) (c : SimpleClass C)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    (stateInner φ (teleportPairProj p b c φ)).re = stateNormSq (teleportPairProj p b c φ) := by
  have hw : ∀ {P : a ⊗ (p.dual ⊗ a) ⟶ a ⊗ (p.dual ⊗ a)}, dagger P = P ∧ P ≫ P = P →
      dagger (y ◁ P) = y ◁ P ∧ y ◁ P ≫ y ◁ P = y ◁ P := fun h =>
    ⟨by rw [IsUnitaryFusion.dagger_whiskerLeft, h.1],
      by rw [← MonoidalCategory.whiskerLeft_comp, h.2]⟩
  cases b
  · exact re_stateInner_comp_projection φ (hw
      ⟨by rw [IsUnitaryFusion.dagger_whiskerLeft, dagger_chargeProj],
        by rw [← MonoidalCategory.whiskerLeft_comp, chargeProj_comp_self]⟩)
  · exact re_stateInner_comp_projection φ (hw
      ⟨by simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
          IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv,
          dagger_chargeProj, Category.assoc],
        by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
          chargeProj_comp_self]⟩)

/-- In `φ_in` the vacuum outcome of `A B` has probability `1/d²`. -/
theorem outcomeProbability_teleportState_false (hψ : IsUnitState ψ) :
    outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
      (teleportState p false ψ) = 1 / p.dim ^ 2 := by
  rw [outcomeProbability, re_stateInner_teleportPairProj, teleportPairProj_input_vacuum,
    stateNormSq_smul,
    isUnitState_teleportState_true p hψ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    inv_pow, one_div]

/-- A vacuum outcome of `A B` in `φ_in` leaves `φ_out`. -/
theorem postMeasurement_teleportState_false (hψ : IsUnitState ψ) :
    postMeasurement stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
      (teleportState p false ψ) = teleportState p true ψ := by
  rw [postMeasurement, outcomeProbability, re_stateInner_teleportPairProj,
    teleportPairProj_input_vacuum, stateNormSq_smul,
    isUnitState_teleportState_true p hψ, mul_one, Real.sqrt_sq (norm_nonneg _), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 p.dim_pos), inv_inv, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ p.dim_pos.ne', Complex.ofReal_one, one_smul]

end Anyon
