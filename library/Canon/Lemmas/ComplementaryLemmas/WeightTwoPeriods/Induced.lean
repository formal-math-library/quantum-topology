import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.TraceTranslate
import Canon.NumberTheory.ModularForms.HeckeAlgebra.SelfDual

/-!
# Maps between modular curves and their action on homology

A matrix `g` with `g Γ₀(M) g⁻¹ ⊆ Γ₀(N)` gives a map `X₀(M) → X₀(N)`, `τ ↦ g τ`. The pull-back of
cusp forms of weight two is `f ↦ f ∣[2] g`, and its transpose maps the periods of level `M` to
periods of level `N`.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.exists_isInducedBy`
* `ComplementaryLemmas.WeightTwoPeriods.isInducedBy_unique`
* `ComplementaryLemmas.IsInducedBy.comp`
-/

noncomputable section

open CongruenceSubgroup TensorProduct Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

namespace ComplementaryLemmas.WeightTwoPeriods

variable {N M : ℕ} [NeZero N] [NeZero M] {g : GL (Fin 2) ℚ}

variable {O : Type*} [CommRing O]

/-- Every matrix `g` with `g Γ₀(M) g⁻¹ ⊆ Γ₀(N)` induces a map on homology. -/
theorem exists_isInducedBy (O : Type*) [CommRing O] (hg : 0 < (g.map (Rat.castHom ℝ)).det.val)
    (hΓ : ∀ γ : Gamma0 M, ∃ δ : Gamma0 N, g.map (Rat.castHom ℝ) * mapGL ℝ (γ : SL(2, ℤ)) =
      mapGL ℝ (δ : SL(2, ℤ)) * g.map (Rat.castHom ℝ)) :
    ∃ u : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice M →ₗ[O]
      O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N, IsInducedBy g u := by
  have hmem (φ : ModularCurve.jacobianPeriodLattice M) :
      (φ : Module.Dual ℂ (CuspForm (Gamma0 M) 2)) ∘ₗ CuspForm.traceTranslate N M g hg ∈
        ModularCurve.jacobianPeriodLattice N :=
    comp_mem_jacobianPeriodLattice hg (coe_traceTranslate hg hΓ) hΓ φ.2
  let v : ModularCurve.jacobianPeriodLattice M →+ ModularCurve.jacobianPeriodLattice N :=
    { toFun φ := ⟨_, hmem φ⟩
      map_zero' := Subtype.ext (LinearMap.zero_comp _)
      map_add' φ ψ := Subtype.ext (LinearMap.add_comp _ _ _) }
  exact ⟨v.toIntLinearMap.baseChange O, hg, fun φ => ⟨v φ, rfl, by simp⟩⟩

/-- A matrix induces at most one map on homology. -/
theorem isInducedBy_unique {u v : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice M →ₗ[O]
    O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N} (hu : IsInducedBy g u) (hv : IsInducedBy g v) :
    u = v := by
  obtain ⟨hg, hu⟩ := hu
  obtain ⟨_, hv⟩ := hv
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
  ext φ : 1
  obtain ⟨ψ, hψ, h⟩ := hu φ
  obtain ⟨ψ', hψ', h'⟩ := hv φ
  have he : ψ = ψ' := Subtype.ext (hψ.trans hψ'.symm)
  exact h.trans (he ▸ h'.symm)

/-- The composite of two induced maps is induced by every matrix proportional to the product. -/
theorem _root_.ComplementaryLemmas.IsInducedBy.comp {L : ℕ} [NeZero L] {h k : GL (Fin 2) ℚ} {c : ℚ}
    {u : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice M →ₗ[O]
      O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N}
    {v : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice L →ₗ[O]
      O ⊗[ℤ] ModularCurve.jacobianPeriodLattice M}
    (hu : IsInducedBy g u) (hv : IsInducedBy h v)
    (hg : ∀ γ : Gamma0 M, ∃ δ : Gamma0 N, g.map (Rat.castHom ℝ) * mapGL ℝ (γ : SL(2, ℤ)) =
      mapGL ℝ (δ : SL(2, ℤ)) * g.map (Rat.castHom ℝ))
    (hh : ∀ γ : Gamma0 L, ∃ δ : Gamma0 M, h.map (Rat.castHom ℝ) * mapGL ℝ (γ : SL(2, ℤ)) =
      mapGL ℝ (δ : SL(2, ℤ)) * h.map (Rat.castHom ℝ))
    (hc : g.val * h.val = c • k.val) (hk : 0 < (k.map (Rat.castHom ℝ)).det.val) :
    IsInducedBy k (u ∘ₗ v) := by
  obtain ⟨hg0, hu⟩ := hu
  obtain ⟨hh0, hv⟩ := hv
  refine ⟨hk, fun φ => ?_⟩
  obtain ⟨ψ, hψ, h1⟩ := hv φ
  obtain ⟨χ, hχ, h2⟩ := hu ψ
  refine ⟨χ, ?_, by rw [LinearMap.comp_apply, h1, h2]⟩
  have hc' : (g.map (Rat.castHom ℝ) * h.map (Rat.castHom ℝ)).val =
      (c : ℝ) • (k.map (Rat.castHom ℝ)).val := by
    have h := congrArg (Rat.castHom ℝ).mapMatrix hc
    rw [map_mul] at h
    refine h.trans (Matrix.ext fun i j => ?_)
    simp
  have hc0 : (c : ℝ) ≠ 0 := fun h0 => (g.map (Rat.castHom ℝ) * h.map (Rat.castHom ℝ)).ne_zero
    (hc'.trans (by rw [h0, zero_smul]))
  rw [hχ, hψ, LinearMap.comp_assoc]
  refine congrArg _ (LinearMap.ext fun f => DFunLike.coe_injective ?_)
  rw [LinearMap.comp_apply, coe_traceTranslate hh0 hh, coe_traceTranslate hg0 hg,
    coe_traceTranslate hk]
  · rw [← SlashAction.slash_mul]
    exact slash_eq_of_smul hc' f
  · intro γ
    obtain ⟨δ, hδ⟩ := hh γ
    obtain ⟨ε, hε⟩ := hg δ
    refine ⟨ε, Units.ext (smul_right_injective _ hc0 ?_)⟩
    simp only [Units.val_mul] at hc' ⊢
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hc', ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, mul_assoc, hδ, ← mul_assoc, hε, mul_assoc]

end ComplementaryLemmas.WeightTwoPeriods
