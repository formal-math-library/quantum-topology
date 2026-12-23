import Canon.Lemmas.Anyon.MeasurementOnly.RowExchange
import Canon.Lemmas.Anyon.MeasurementOnly.ThreeProjections
import Canon.Lemmas.Anyon.TeleportValues
import Canon.Lemmas.Checks.Anyon.ProjectiveMeasurement

/-!
# States with a pair of anyons in the vacuum

The states that the source writes down with a pair created from the vacuum are exactly those in
which a measurement of that pair is sure to find the vacuum.

## Main results

* `Anyon.existsUnique_leftVacuumPairState_iff`, `Anyon.existsUnique_rightVacuumPairState_iff`: the
  two states of teleportation.
* `Anyon.existsUnique_createPair_iff`: the ancillary pair beside two computational anyons.
* `Anyon.exchange_eq_conj_braiding`: the exchange of the computational anyons is the braiding.
* `Anyon.fourCharges_place`: the charges of four points in convex position.
* `Anyon.segmentEffect_isProjective`: the measurement of two anyons is projective.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] {t y z : C}

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- The states fixed by the projection of an isometry are its values, each taken once. -/
theorem comp_projection_eq_iff {X Y : C} {E : X ⟶ Y} (hE : E ≫ dagger E = 𝟙 X) (φ : t ⟶ Y) :
    φ ≫ dagger E ≫ E = φ ↔ ∃! ψ : t ⟶ X, φ = ψ ≫ E := by
  refine ⟨fun h => ⟨φ ≫ dagger E, ((Category.assoc _ _ _).trans h).symm, fun ψ hψ => ?_⟩, ?_⟩
  · rw [hψ, Category.assoc, hE, Category.comp_id]
  · rintro ⟨ψ, rfl, -⟩
    rw [Category.assoc, reassoc_of% hE]

/-- **The pair `A B` is in the vacuum** exactly in the states that have a vacuum pair there and some
state, which they determine, on the anyon `C`. -/
theorem existsUnique_leftVacuumPairState_iff (p : UnitaryDual a)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    teleportPairProj p true (SimpleClass.unit ℂ C) φ = φ ↔
      ∃! ψ : t ⟶ y ⊗ a, φ = leftVacuumPairState p ψ := by
  refine Iff.trans ?_ (comp_projection_eq_iff
    (whiskerLeft_isometry (pairFirst_isometry p.unitPair_isometry a) y) φ)
  rw [IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
    ← atFirst_chargeProj_unit p]
  rfl

/-- **The pair `B C` is in the vacuum** exactly in the states that have a vacuum pair there and some
state, which they determine, on the anyon `A`. -/
theorem existsUnique_rightVacuumPairState_iff (p : UnitaryDual a)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    teleportPairProj p false (SimpleClass.unit ℂ C) φ = φ ↔
      ∃! ψ : t ⟶ y ⊗ a, φ = rightVacuumPairState p ψ := by
  have hdual : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  have h : a ◁ chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a) =
      dagger ((ρ_ a).inv ≫ a ◁ p.unitPair') ≫ (ρ_ a).inv ≫ a ◁ p.unitPair' := by
    rw [dagger_pairBehind_comp, chargeProj_unit_eq
      (letI := p.exactPairing; daggerExactPairing a p.dual) p.unitPair'_isometry]
  refine Iff.trans ?_ (comp_projection_eq_iff
    (whiskerLeft_isometry (pairBehind_isometry p.unitPair'_isometry a) y) φ)
  rw [IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, ← h]
  rfl

/-- **The charges of four points in convex position**: whatever their order, the point `p₃` carries
`ā` and the three others carry `a`. -/
theorem fourCharges_place (p : UnitaryDual a) (e : ConvexArrangement) (i : Fin 4) :
    fourCharges p (e.place i - 1) = if i = 2 then p.dual else a := by
  have h : e.place i - 1 = 0 ↔ i = 2 := by
    rw [sub_eq_zero, ← e.place_two, e.place.injective.eq_iff]
  simp only [fourCharges, h]

section Braided

variable [BraidedCategory C]

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [Simple a] in
/-- **The exchange of the two computational anyons is the braiding** of their charges: `R` for
`true` and `R⁻¹` for `false`. -/
theorem exchange_eq_conj_braiding (a : C) :
    exchange a true = a ◁ (ρ_ a).hom ≫ (β_ a a).hom ≫ a ◁ (ρ_ a).inv ∧
      exchange a false = a ◁ (ρ_ a).hom ≫ (β_ a a).inv ≫ a ◁ (ρ_ a).inv := by
  have h (f : a ⊗ a ⟶ a ⊗ a) :
      atFirst f (𝟙_ C) = a ◁ (ρ_ a).hom ≫ f ≫ a ◁ (ρ_ a).inv := by
    rw [atFirst, ← cancel_mono (a ◁ (ρ_ a).hom)]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, ← rightUnitor_tensor_hom,
      rightUnitor_naturality]
    rw [rightUnitor_tensor_hom, Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨h₁, h₂⟩ := exchange_values a
  exact ⟨h₁.trans (h _), h₂.trans (h _)⟩

variable [IsUnitaryBraidedFusion C]

/-- **The pair at the places `1` and `j` is in the vacuum** exactly in the states in which it was
created there beside two computational anyons, whose state is determined. -/
theorem existsUnique_createPair_iff (p : UnitaryDual a) {j : Fin 4} (hj : j ≠ 1)
    (φ : t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z)) :
    segmentEffect (SimpleClass.unit ℂ C) (rowCharges p) 1 j φ = φ ↔
      ∃! ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z), φ = createPair p j ψ := by
  have h : pairInRow p j ▷ z ≫ dagger (pairInRow p j ▷ z) = 𝟙 _ := by
    rw [IsUnitaryFusion.dagger_whiskerRight, ← comp_whiskerRight, pairInRow_isometry,
      id_whiskerRight]
  refine Iff.trans ?_ (comp_projection_eq_iff (whiskerLeft_isometry h y) φ)
  rw [IsUnitaryFusion.dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
    IsUnitaryFusion.dagger_whiskerRight, ← comp_whiskerRight, ← segmentProj_eq p hj]
  rfl

/-- **The measurement of two anyons is projective**: the effects of its outcomes are orthogonal
projections onto mutually orthogonal spaces, and they add up to the identity. -/
theorem segmentEffect_isProjective [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] {N : ℕ}
    (x : Fin N → C) {i j : Fin N} (hij : i ≠ j) :
    (∀ φ : t ⟶ y ⊗ (chargeObj x ⊗ z), ∑ c, segmentEffect c x i j φ = φ) ∧
      (∀ c d (φ : t ⟶ y ⊗ (chargeObj x ⊗ z)), segmentEffect d x i j (segmentEffect c x i j φ) =
        if d = c then segmentEffect c x i j φ else 0) ∧
      ∀ c (φ χ : t ⟶ y ⊗ (chargeObj x ⊗ z)),
        stateInner (segmentEffect c x i j φ) χ = stateInner φ (segmentEffect c x i j χ) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hsum : ∑ c, segmentProj c x i j = 𝟙 (chargeObj x) := by
    simp only [segmentProj, dif_neg hij]
    exact (isMeasurement_curveProj x).sum_eq _
  have hne (c d : SimpleClass C) (h : d ≠ c) : segmentProj c x i j ≫ segmentProj d x i j = 0 := by
    simp only [segmentProj, dif_neg hij, curveProj, Category.assoc]
    rw [reassoc_of% braidMor_comp_inv _ _ x (fun _ => rfl) (fun i => by simp [map_inv]),
      reassoc_of% Checks.adjacentProj_comp_of_ne h.symm, Limits.zero_comp, Limits.comp_zero]
  refine ⟨fun φ => ?_, fun c d φ => ?_, fun c φ χ => ?_⟩
  · simp only [segmentEffect]
    rw [← Preadditive.comp_sum, ← CategoryTheory.whiskerLeft_sum,
      ← CategoryTheory.sum_whiskerRight, hsum, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  · simp only [segmentEffect, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_whiskerRight]
    split_ifs with h
    · rw [h, segmentProj_comp_self]
    · rw [hne c d h, MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero]
  · simp only [segmentEffect, stateInner, daggerInner, dagger_comp,
      IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight, dagger_segmentProj,
      Category.assoc]

end Braided

end Anyon
