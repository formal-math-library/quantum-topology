import Canon.Lemmas.Anyon.TeleportValues

/-!
# The two directions of anyonic teleportation

* `Anyon.teleportPairProj_unit_teleportState_not`: the vacuum projection of either pair carries the
  state with the other pair in the vacuum to `1/d` times its own.
* `Anyon.dim_smul_teleportPairProj_leftVacuumPairState`: the teleported state is the state left by
  the measurement, with no further phase.
* `Anyon.exists_phase_teleportState_false`: with a unit vector chosen for the second pair the phase
  `ϰ_a` appears, which is `d` times an F-symbol.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (pairFirst)

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)
  {t y : C}

/-- **Teleportation in both directions**: with the other pair in the vacuum, the vacuum outcome of a
pair gives `1/d` times the state with this pair in the vacuum. -/
theorem teleportPairProj_unit_teleportState_not (i : Bool) (ψ : t ⟶ y ⊗ a) :
    teleportPairProj p i (SimpleClass.unit ℂ C) (teleportState p (!i) ψ) =
      ((p.dim⁻¹ : ℝ) : ℂ) • teleportState p i ψ := by
  cases i with
  | true => exact teleportPairProj_input_vacuum p ψ
  | false =>
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    let : ExactPairing a p.dual := p.exactPairing
    have : Simple p.dual := IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
    have h : pairFirst p.unitPair a ≫ a ◁ dagger p.unitPair' ≫ (ρ_ a).hom =
        ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 a := by
      simpa only [pairFirst, Category.assoc] using p.unitPair_snake
    have key : pairFirst p.unitPair a ≫ a ◁ chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a) =
        ((p.dim⁻¹ : ℝ) : ℂ) • ((ρ_ a).inv ≫ a ◁ p.unitPair') := by
      rw [chargeProj_unit_eq (daggerExactPairing a p.dual) p.unitPair'_isometry,
        MonoidalCategory.whiskerLeft_comp, ← Category.id_comp ((ρ_ a).inv ≫ _), ← Linear.smul_comp,
        ← h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change (ψ ≫ y ◁ pairFirst p.unitPair a) ≫ y ◁ (a ◁ chargeProj (SimpleClass.unit ℂ C) _) =
      _ • (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair'))
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, key, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]

/-- **The teleported state is the state left by the measurement**: the vacuum projection of `B C`,
renormalised by the factor `d`, takes the state before teleportation to it, with no further
phase. -/
theorem dim_smul_teleportPairProj_leftVacuumPairState (ψ : t ⟶ y ⊗ a) :
    (p.dim : ℂ) • teleportPairProj p false (SimpleClass.unit ℂ C) (leftVacuumPairState p ψ) =
      rightVacuumPairState p ψ := by
  rw [show teleportPairProj p false _ (leftVacuumPairState p ψ) =
      ((p.dim⁻¹ : ℝ) : ℂ) • rightVacuumPairState p ψ from
        teleportPairProj_unit_teleportState_not p false ψ, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ p.dim_pos.ne', Complex.ofReal_one, one_smul]

/-- **The phase `ϰ_a`**: where the pair `B C` in the vacuum is described by a unit vector `κ` chosen
for it, the teleported state is `ϰ` times the state with `ψ` on `A` and `κ` at `B C`. The phase `ϰ`
is `d` times the overlap of the two pairs, the F-symbol `[F_a^(aāa)]₀₀`. -/
theorem exists_phase_teleportState_false {κ : 𝟙_ C ⟶ p.dual ⊗ a} (hκ : κ ≫ dagger κ = 𝟙 (𝟙_ C)) :
    ∃ ϰ : ℂ, ‖ϰ‖ = 1 ∧
      (λ_ a).inv ≫ ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) ▷ a ≫ (α_ a p.dual a).hom ≫
        a ◁ dagger κ ≫ (ρ_ a).hom = (ϰ / p.dim) • 𝟙 a ∧
      ∀ {t y : C} (ψ : t ⟶ y ⊗ a),
        teleportState p false ψ = ϰ • (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ κ)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  let : ExactPairing a p.dual := p.exactPairing
  have : Simple p.dual := IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  obtain ⟨c, hc⟩ := Measurement.exists_eq_smul_of_ne_zero (daggerExactPairing a p.dual)
    (Measurement.ne_zero_of_isometry hκ) p.unitPair'
  have h1 : c * starRingEnd ℂ c = 1 := by
    have h := p.unitPair'_isometry
    rw [hc, dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, hκ] at h
    exact smul_left_injective ℂ (id_nonzero (𝟙_ C)) (h.trans (one_smul ℂ _).symm)
  refine ⟨c, ?_, ?_, fun {t y} ψ => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg c) zero_le_one, one_pow, ← Complex.ofReal_inj, Complex.ofReal_pow,
      ← Complex.mul_conj', h1, Complex.ofReal_one]
  · have h2 : dagger κ = c • dagger p.unitPair' := by
      rw [hc, dagger_smul, smul_smul, h1, one_smul]
    rw [h2, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    simp only [Linear.comp_smul]
    refine (congrArg (c • ·) p.unitPair_snake).trans ?_
    rw [smul_smul, Complex.ofReal_inv, div_eq_mul_inv]
  · change ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair') = _
    rw [hc]
    simp [MonoidalLinear.whiskerLeft_smul]

end Anyon
