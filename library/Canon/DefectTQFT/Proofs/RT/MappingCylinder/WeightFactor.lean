/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightShift
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory

/-!
# The weight in a Reshetikhin–Turaev theory

Raising the weight of a cobordism by `j` multiplies its map by `(D / Δ₋) ^ j`; so the weight does
not matter when `Δ₋ = D`.

## Main results

* `DefectTQFT.RT.map_reweight`: the factor of a change of weight.
* `DefectTQFT.RT.map_reweight_of_anomalyFree`: no factor when `Δ₋ = D`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The weight**: raising it by `j` multiplies the map by `(D / Δ₋) ^ j`. -/
theorem map_reweight (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ D) {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (n : ℤ) :
    Z.map (MappingCylinder.reweight M n) =
      (D / TensorCat.gaussSum k θ (-1)) ^ (n - M.weight) • Z.map M := by
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  have hΔ : D / TensorCat.gaussSum k θ (-1) ≠ 0 :=
    div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))
  obtain ⟨c, hc⟩ := MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
  suffices h : (c : k) = D / TensorCat.gaussSum k θ (-1) by
    rw [hc, ← h, Units.val_zpow_eq_zpow_val]
  obtain ⟨X, hX, h0⟩ := exists_connected_map_ne_zero hθ hD Z
  obtain ⟨T₁, hT₁, ⟨z, hz⟩, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  let X' := MappingCylinder.reweight X (X.weight + 1)
  obtain ⟨T₂, hT₂, -, hval'⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X' hX
  obtain rfl : T₂ = T₁ := RibbonGraphB.InManifold.ext_figure (Eq.trans hT₂ hT₁.symm)
  have h1 : Z.unit.hom ≫ Z.map (MappingCylinder.reweight X (X.weight + 1)) ≫ Z.unit.inv =
      (ReshetikhinTuraev.anomalyFactor k θ D X'.weight * z) • 𝟙 (𝟙_ (ModuleCat.{v} k)) :=
    hval' z hz
  have h0' : Z.unit.hom ≫ Z.map X ≫ Z.unit.inv =
      (ReshetikhinTuraev.anomalyFactor k θ D X.weight * z) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := hval z hz
  rw [hc, add_sub_cancel_left, zpow_one, Linear.smul_comp, Linear.comp_smul, h0', smul_smul] at h1
  rw [h0'] at h0
  have h2 : (c : k) * (ReshetikhinTuraev.anomalyFactor k θ D X.weight * z) =
      ReshetikhinTuraev.anomalyFactor k θ D X'.weight * z := by
    by_contra hne
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
    obtain h1 | h1 := h1
    · exact hne (sub_eq_zero.1 h1)
    · exact h0 (by rw [h1, smul_zero])
  have hz0 : ReshetikhinTuraev.anomalyFactor k θ D X.weight * z ≠ 0 := fun h =>
    h0 (by rw [h, zero_smul])
  refine mul_right_cancel₀ hz0 (h2.trans ?_)
  rw [show X'.weight = X.weight + 1 from rfl]
  simp only [ReshetikhinTuraev.anomalyFactor]
  rw [zpow_add_one₀ hΔ]
  ring

/-- Without anomaly the weight does not matter. -/
theorem map_reweight_of_anomalyFree (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (hΔ : TensorCat.gaussSum k θ (-1) = D)
    (Z : RTTheory k θ D) {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (n : ℤ) :
    Z.map (MappingCylinder.reweight M n) = Z.map M := by
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  rw [map_reweight hθ hD Z, hΔ, div_self (d.ne_zero hD), one_zpow, one_smul]

end DefectTQFT.RT

end
