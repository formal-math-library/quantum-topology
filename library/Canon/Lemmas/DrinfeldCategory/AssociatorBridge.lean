import Canon.DrinfeldCategory.Associator
import Canon.Lemmas.DrinfeldCategory.Constraint
import Canon.Lemmas.DrinfeldCategory.Pentagon
import Canon.Lemmas.DrinfeldCategory.Hexagon
import Canon.Lemmas.DrinfeldCategory.Regular
import Canon.Lemmas.DrinfeldCategory.Structures
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lie.InvariantTensor

/-!
# Drinfeld associators and the axioms of an associator in the tensor powers of `U(g)`

A Drinfeld associator of a Lie algebra `g` with a symmetric invariant tensor `t` is defined by
the braided monoidal category that it gives on the topologically free modules.  This file
compares that definition with the axioms written in the tensor powers of `U(g)`
(`LieAlgebra.IsAlgAssociator`): invariance, the counits, `Φ⁻¹ = Φ^{321}`, the pentagon relation
and the hexagon relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for `R = exp(ℏ t / 2)`.

A series that satisfies these axioms gives a braided monoidal category, so that it is a Drinfeld
associator once it starts with `1 + (ℏ² / 24) [t₁₂, t₂₃]`.  Conversely, when `U(g)` is free over
the ground ring, the regular module `U(g)[[ℏ]]` is an object of the category whose tensor powers
are faithful, and the triangle and hexagon identities for it give the axioms.

## Main results

* `LieAlgebra.IsAlgAssociator.isDrinfeldAssociator`
* `LieAlgebra.IsDrinfeldAssociator.isAlgAssociator`
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

open UniversalEnvelopingAlgebra TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]

omit [Algebra ℚ k] in
private theorem isUnit_of_coeff_zero
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : PowerSeries.coeff 0 Φ = 1) : IsUnit Φ := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  exact isUnit_one

/-- A series that satisfies the axioms of an associator of `(g, t)` in the tensor powers of
`U(g)` and that is `1 + (ℏ² / 24) [t₁₂, t₂₃]` modulo `ℏ³` is a Drinfeld associator of `(g, t)`,
for a symmetric invariant tensor `t`. -/
theorem IsAlgAssociator.isDrinfeldAssociator {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsAlgAssociator k g t Φ) (h1 : PowerSeries.coeff 1 Φ = 0)
    (h2 : PowerSeries.coeff 2 Φ = algebraMap ℚ k (1 / 24) •
      (legPair k g 3 0 1 t * legPair k g 3 1 2 t - legPair k g 3 1 2 t * legPair k g 3 0 1 t)) :
    IsDrinfeldAssociator k g t Φ where
  symmInvariant := ht
  invariant := h.invariant
  coeff_zero := h.coeff_zero
  coeff_one := h1
  coeff_two := h2
  pentagon := h.pentagon
  braided :=
    ⟨monoidalOfPentagon (isUnit_of_coeff_zero h.coeff_zero) h.invariant h.pentagon (h.counit 1),
      braidedOfHexagon ht.2 (isUnit_of_coeff_zero h.coeff_zero) h.invariant h.pentagon
        (h.counit 1) h.mul_swap h.swap_mul h.hexagon
        (hexagon_reverse_of_hexagon ht.1 h.hexagon),
      ⟨h.invariant, h.pentagon, h.counit 1, isUnit_of_coeff_zero h.coeff_zero, rfl⟩,
      fun _ _ => HEq.rfl⟩

/-- A Drinfeld associator of `(g, t)` satisfies the axioms of an associator of `(g, t)` in the
tensor powers of `U(g)`, when `t` is symmetric and invariant and `U(g)` is free over `k`. -/
theorem IsDrinfeldAssociator.isAlgAssociator [Module.Free k (UniversalEnvelopingAlgebra k g)]
    {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) : IsAlgAssociator k g t Φ := by
  have hu : IsUnit Φ := isUnit_of_coeff_zero h.coeff_zero
  obtain ⟨M, B, hM, hB⟩ := h.braided
  have hc := hM.map_counitAt
  have hM := hM.struct
  obtain ⟨_, _⟩ := M
  subst hM
  have hβ : ∀ X Y : TopologicallyFreeLieModule k g,
      (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ _ B X Y).hom =
        braidHom k g t X Y := fun X Y => eq_of_heq (hB X Y)
  -- the first hexagon relation
  have hf : PowerSeries.map
        (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
    have h3 := B.hexagon_forward (regular k g) (regular k g) (regular k g)
    simp only [hβ] at h3
    have h4 := congrArg Subtype.val h3
    change FormalHom.comp
        (FormalHom.comp (assocSeries Φ (regular k g) (regular k g) (regular k g))
          (braidSeries t (regular k g) (tensorObj (regular k g) (regular k g))))
        (assocSeries Φ (regular k g) (regular k g) (regular k g)) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor (regular k g).V
          (braidSeries t (regular k g) (regular k g)))
          (assocSeries Φ (regular k g) (regular k g) (regular k g)))
        (FormalHom.rTensor (regular k g).V (braidSeries t (regular k g) (regular k g))) at h4
    exact actSeries₃_regular_injective k g
      ((hexagon_forward_iff ht.2 hu h.invariant _ _ _).1 h4)
  -- the second hexagon relation, for the inverse of `Φ`
  have hr : PowerSeries.map
        (tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
          ((hu.unit⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
        PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) *
          ((hu.unit⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          ((hu.unit⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) := by
    have h3 := B.hexagon_reverse (regular k g) (regular k g) (regular k g)
    simp only [hβ] at h3
    have h4 := congrArg Subtype.val h3
    change FormalHom.comp
        (FormalHom.comp (assocInvSeries Φ (regular k g) (regular k g) (regular k g))
          (braidSeries t (tensorObj (regular k g) (regular k g)) (regular k g)))
        (assocInvSeries Φ (regular k g) (regular k g) (regular k g)) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.rTensor (regular k g).V
          (braidSeries t (regular k g) (regular k g)))
          (assocInvSeries Φ (regular k g) (regular k g) (regular k g)))
        (FormalHom.lTensor (regular k g).V (braidSeries t (regular k g) (regular k g))) at h4
    exact actSeries₃_regular_injective k g
      ((hexagon_reverse_iff ht.2 h.invariant (hu.mul_val_inv) (hu.val_inv_mul) _ _ _).1 h4)
  have hsw := eq_map_swap_of_hexagons ht.1 h.coeff_zero hu.mul_val_inv hu.val_inv_mul hf hr
  refine ⟨h.invariant, h.coeff_zero, fun i => ?_, ?_, ?_, h.pentagon, hf⟩
  · fin_cases i
    · exact map_counitAt_zero_of_pentagon hu hc h.pentagon
    · exact hc
    · exact map_counitAt_two_of_pentagon hu hc h.pentagon
  · rw [← hsw]
    exact hu.mul_val_inv
  · rw [← hsw]
    exact hu.val_inv_mul

end LieAlgebra
