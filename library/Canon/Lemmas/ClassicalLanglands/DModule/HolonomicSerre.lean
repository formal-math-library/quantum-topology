/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure

/-!
# Submodules, quotients and extensions of holonomic D-modules

On a smooth scheme over a field of characteristic zero the middle term of a short exact sequence
of quasi-coherent D-modules is holonomic exactly when both ends are; on a quasi-compact one
holonomic modules have finite length.

## Main results

* `ClassicalLanglands.isHolonomicDModule_iff_of_shortExact`.
* `ClassicalLanglands.IsHolonomicDModule.hasFiniteLengthDModule`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- In a short exact sequence with quasi-coherent ends the middle term is holonomic if and only if
both ends are. -/
theorem isHolonomicDModule_iff_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (h1 : isQuasicoherentDModule X S.X₁)
    (h3 : isQuasicoherentDModule X S.X₃) :
    IsHolonomicDModule S.X₂ ↔ IsHolonomicDModule S.X₁ ∧ IsHolonomicDModule S.X₃ := by
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨fun h => ⟨h.of_mono S.f h1, h.of_epi S.g h3⟩, fun h => ?_⟩
  exact isHolonomicDModule_of_shortExact hS h.1 h.2

/-- On a quasi-compact smooth scheme a holonomic module has finite length. -/
theorem IsHolonomicDModule.hasFiniteLengthDModule [CompactSpace X.left]
    (hM : IsHolonomicDModule M) : HasFiniteLengthDModule M := by
  rw [isHolonomicDModule_iff] at hM
  exact hasFiniteLengthDModule_of_hasCharDimLE hM.1.1 fun U hU n c => hM.2 ⟨U, hU⟩ n c

end ClassicalLanglands
