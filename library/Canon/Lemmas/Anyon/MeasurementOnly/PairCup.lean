/-
The ancillary pair between two computational anyons as a normalised cup.
-/
import Canon.Lemmas.Anyon.MeasurementOnly.ThreeProjections

/-!
# The ancillary pair as a cup

The state of an ancillary pair created between two computational anyons is the coevaluation of the
charge, divided by the square root of its quantum dimension.

## Main result

* `Anyon.createPair_two_eq_smul_coev`
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]
  {t y z : C}

/-- **A pair created between two computational anyons** is the cup of its charge between them,
divided by `√d_a`. -/
theorem createPair_two_eq_smul_coev (p : UnitaryDual a)
    (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    createPair p 2 ψ = (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • (ψ ≫ y ◁ ((a ◁ ((λ_ (a ⊗ 𝟙_ C)).inv ≫
      p.coev' ▷ (a ⊗ 𝟙_ C) ≫ (α_ p.dual a (a ⊗ 𝟙_ C)).hom)) ▷ z)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have key {X Y : C} (c : ℂ) (f : X ⟶ Y) (ψ : t ⟶ y ⊗ (X ⊗ z)) :
      ψ ≫ y ◁ ((c • f) ▷ z) = c • (ψ ≫ y ◁ (f ▷ z)) := by
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  rw [createPair, (pairInRow_values p).2.1, Measurement.pairFirst, UnitaryDual.unitPair',
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    MonoidalLinear.whiskerLeft_smul]
  exact key _ _ ψ

end Anyon
