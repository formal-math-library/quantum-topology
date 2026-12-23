/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Mathlib.RingTheory.Flat.Basic

/-!
# The inclusion of an algebra in its extension to holomorphic functions

A reduced algebra of finite type over the complex numbers is an algebra of holomorphic functions on
its points, and a flat algebra over it is contained in its extension to holomorphic functions.

## Main results

* `Algebra.injective_toHolomorphic_iff`: an element is determined by its holomorphic function
  exactly if the algebra is reduced.
* `Algebra.HolomorphicExtension.injective_includeRight`: the extension contains the algebra.
-/

open TensorProduct

namespace Algebra

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteType ℂ A]

/-- The elements of an algebra of finite type are functions on its points exactly if the algebra is
reduced. -/
theorem injective_toHolomorphic_iff : Function.Injective (toHolomorphic A) ↔ IsReduced A := by
  refine ⟨fun h => ⟨fun a ha => h (Subtype.ext (funext fun χ => ?_))⟩,
    fun _ => (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
  · exact (ha.map χ).eq_zero.trans (map_zero χ).symm
  · exact (FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun χ =>
      congrFun (congrArg Subtype.val ha) χ).eq_zero

/-- **The extension to holomorphic functions contains the algebra.**  For a reduced algebra `A` of
finite type and a flat `A`-algebra `U` the map from `U` to its extension is injective. -/
theorem HolomorphicExtension.injective_includeRight [IsReduced A] (U : Type*) [Ring U]
    [Algebra A U] [Module.Flat A U] :
    Function.Injective (TensorProduct.includeRight : U →ₐ[A] HolomorphicExtension A U) :=
  TensorProduct.includeRight_injective (injective_toHolomorphic_iff.2 ‹_›)

end Algebra
