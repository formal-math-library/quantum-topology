import Canon.Lemmas.DrinfeldCategory.AssociatorBridge

/-!
# The equations of a Drinfeld associator

A Drinfeld associator makes the topologically free modules a braided monoidal category.  This is to
say that it satisfies the pentagon relation and the hexagon relations with `exp(ℏ t / 2)` in the
tensor powers of `U(g)`, so that `U(g)[[ℏ]]` is a quasitriangular quasi-Hopf algebra.

## Main results

* `LieAlgebra.isDrinfeldAssociator_iff_hexagon`
-/

universe u

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

open UniversalEnvelopingAlgebra PowerSeries

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]
  [Module.Free k (UniversalEnvelopingAlgebra k g)] {t : g ⊗[k] g}
  {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}

/-- **Drinfeld associators by their equations**: `Φ` is invariant, it is `1 + (ℏ² / 24) [t₁₂, t₂₃]`
modulo `ℏ³`, the counit in the middle factor sends it to `1`, and it satisfies the pentagon
relation, `Φ · Φ^{321} = 1` and the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for `R = exp(ℏ t / 2)`. -/
theorem isDrinfeldAssociator_iff_hexagon :
    IsDrinfeldAssociator k g t Φ ↔ IsSymmInvariantTensor k t ∧
      (∀ n, coeff n Φ ∈ invariants k g 3) ∧ (coeff 0 Φ = 1 ∧ coeff 1 Φ = 0 ∧
        coeff 2 Φ = algebraMap ℚ k (1 / 24) • ⁅legPair k g 3 0 1 t, legPair k g 3 1 2 t⁆) ∧
      map (counitAt k g 1).toRingHom Φ = 1 ∧
      map (legs k g (Fin.succEmb 3)).toRingHom Φ * map (comulAt k g 1).toRingHom Φ *
          map (legs k g Fin.castSuccEmb).toRingHom Φ =
        map (comulAt k g 2).toRingHom Φ * map (comulAt k g 0).toRingHom Φ ∧
      Φ * map (tensorPowerMap k g ![some 2, some 1, some 0]).toRingHom Φ = 1 ∧
      map (tensorPowerMap k g ![some 2, some 0, some 1]).toRingHom Φ *
          map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
        map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          map (tensorPowerMap k g ![some 1, some 0, some 2]).toRingHom Φ *
          map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  constructor
  · intro h
    have h' := h.isAlgAssociator h.symmInvariant
    exact ⟨h.symmInvariant, h.invariant, ⟨h.coeff_zero, h.coeff_one, h.coeff_two⟩, h'.counit 1,
      h.pentagon, h'.mul_swap, h'.hexagon⟩
  · rintro ⟨ht, hi, ⟨h0, h1, h2⟩, hc, hp, hs, hh⟩
    have hu : IsUnit Φ := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, h0]
      exact isUnit_one
    refine IsAlgAssociator.isDrinfeldAssociator ht ⟨hi, h0, fun i => ?_, hs,
      hu.mul_left_cancel ?_, hp, hh⟩ h1 h2
    · fin_cases i
      exacts [map_counitAt_zero_of_pentagon hu hc hp, hc, map_counitAt_two_of_pentagon hu hc hp]
    · rw [← mul_assoc, hs, one_mul, mul_one]

end LieAlgebra
