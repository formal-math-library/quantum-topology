/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Birational morphisms of schemes

A morphism is birational if over a dense open of the target it is an isomorphism from a dense open
of the source.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsBirational`: the morphism is birational.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A morphism `f : X ⟶ Y` is birational if there is a dense open `V ⊆ Y` such that `f⁻¹V` is
dense in `X` and `f` restricts to an isomorphism `f⁻¹V ≅ V`.

See more: standard textbooks -/
def Scheme.Hom.IsBirational {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ V : Y.Opens, Dense (V : Set Y) ∧ Dense ((f ⁻¹ᵁ V : X.Opens) : Set X) ∧ IsIso (f ∣_ V)

end AlgebraicGeometry
