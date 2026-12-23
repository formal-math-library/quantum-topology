import Canon.AlgebraicTopology.Spectrum.BousfieldLocalization
import Mathlib.Data.Nat.Prime.Int
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange

open CategoryTheory MonoidalCategory

namespace HT.Witnesses.AlgebraicTopology.Spectrum.BousfieldLocalization

/-- The prime ideal `(2)` of `ℤ`. -/
instance twoIsPrime : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two

/-- The `2`-local integers `ℤ_(2)`, the integers with the odd primes inverted. -/
abbrev IntAtTwo : Type := Localization.AtPrime (Ideal.span {(2 : ℤ)})

/-- `ℤ_(2)` as an object of `ModuleCat ℤ`, with the `ℤ`-module structure of its
`ℤ`-algebra structure (`Algebra.toModule`, not `AddCommGroup.toIntModule`). -/
abbrev intAtTwoMod : ModuleCat.{0} ℤ := @ModuleCat.of ℤ _ IntAtTwo _ Algebra.toModule

/-- `ℤ_(2)` as a monoid object (a ring) in `(ModuleCat ℤ, ⊗_ℤ, ℤ)`: unit `ℤ → ℤ_(2)`,
multiplication `ℤ_(2) ⊗_ℤ ℤ_(2) → ℤ_(2)`. -/
noncomputable instance intAtTwoMonObj : MonObj intAtTwoMod :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ IntAtTwo)

/-- The `2`-local integers `ℤ_(2)`, a ring in `(ModuleCat ℤ, ⊗_ℤ, ℤ)`, are smash idempotent: the
multiplication `ℤ_(2) ⊗_ℤ ℤ_(2) ⟶ ℤ_(2)` is an isomorphism since `ℤ_(2)` is a localization of `ℤ`
(at the complement of `(2)`). The unit `ℤ ⟶ ℤ_(2)` is not an isomorphism, so this is not the unit
case. Algebraic (`π₀`, `Hℤ`-module) form of the source's model, the sphere localized at a set of
primes; not a monoid in `SHC`.
See more: Schwede, Symmetric spectra, Example 9.22, unnumbered. -/
theorem isSmashIdempotent_intAtTwo : MonObj.IsSmashIdempotent intAtTwoMod where
  isIso_mul := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact IsLocalization.bijective_linearMap_mul' (Ideal.span {(2 : ℤ)}).primeCompl IntAtTwo

/-- Nondegeneracy: the unit `ℤ ⟶ ℤ_(2)` of the model is not surjective (`1/3` is not hit), so
`ℤ_(2)` is not the monoidal unit with its canonical ring structure. -/
theorem not_surjective_algebraMap_intAtTwo :
    ¬ Function.Surjective (algebraMap ℤ IntAtTwo) := by
  intro h
  have h3 : (3 : ℤ) ∈ (Ideal.span {(2 : ℤ)}).primeCompl := by
    change (3 : ℤ) ∉ Ideal.span {(2 : ℤ)}
    rw [Ideal.mem_span_singleton]
    omega
  obtain ⟨u, hu⟩ := IsLocalization.map_units IntAtTwo (⟨3, h3⟩ : (Ideal.span {(2 : ℤ)}).primeCompl)
  obtain ⟨n, hn⟩ := h ↑u⁻¹
  have h1 : algebraMap ℤ IntAtTwo (3 * n) = algebraMap ℤ IntAtTwo 1 := by
    rw [map_mul, hn, map_one, ← hu]
    exact Units.mul_inv u
  have := IsLocalization.injective IntAtTwo
    (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(2 : ℤ)})) h1
  omega

end HT.Witnesses.AlgebraicTopology.Spectrum.BousfieldLocalization
