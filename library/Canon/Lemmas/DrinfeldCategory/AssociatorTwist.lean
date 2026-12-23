import Canon.Lemmas.DrinfeldCategory.AssociatorTwistCounit
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistPentagon
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistHexagon

/-!
# Twisting an associator of a Lie algebra with a symmetric invariant tensor

For a Lie algebra `g` with a symmetric invariant tensor `t`, the twist of an associator of
`(g, t)` by an invertible series of the tensor square of `U(g)` that has invariant coefficients
and constant term `1`, is symmetric, and is sent to `1` by the counit applied in either factor,
is again an associator of `(g, t)`.
-/

open scoped TensorProduct

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The twist of an associator of `(g, t)` by an invertible series `F` of the tensor square of
`U(g)` with invariant coefficients and constant term `1` that is symmetric and that the counit
applied in either factor sends to `1` is an associator of `(g, t)`. -/
theorem IsAlgAssociator.twistedAssociator {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : IsAlgAssociator k g t Φ)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hinv : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (h0 : PowerSeries.coeff 0
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hsym : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F)
    (hcounit : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) :
    IsAlgAssociator k g t (UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹ Φ) where
  invariant := coeff_twistedAssociator_mem_invariants k g hinv hΦ.invariant
  coeff_zero := coeff_zero_twistedAssociator k g F h0 hΦ.coeff_zero
  counit := map_counitAt_twistedAssociator k g F hcounit hΦ.counit
  mul_swap := twistedAssociator_mul_map_swap_twistedAssociator k g F hsym hΦ.mul_swap
  swap_mul := map_swap_twistedAssociator_mul_twistedAssociator k g F hsym hΦ.swap_mul
  pentagon := pentagon_twistedAssociator k g F hinv hΦ.invariant hΦ.pentagon
  hexagon := hexagon_twistedAssociator k g ht F hinv hsym hΦ.hexagon

end LieAlgebra
