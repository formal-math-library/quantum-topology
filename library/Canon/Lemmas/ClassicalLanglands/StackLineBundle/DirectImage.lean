/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Frames

/-!
# Direct images of modules on a stack

A cocone `M` over a stack is a scheme `M.pt` with compatible maps from the bases of all families.
The direct image of a module on the stack is the module on `M.pt` whose sections over an open set
are those of the module over the part of the stack above it.

## Main definitions

* `AlgebraicGeometry.StackModule.IsDirectImage c`: the direct image, by the map `c` from its inverse
  image.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry.StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {M : Cocone π}

variable (M) in
/-- The map from the base of a family to the scheme under the stack. -/
abbrev toPoint (y : Y) : (π.obj y).left ⟶ M.pt.left :=
  (M.ι.app y).left

/-- The maps to the scheme are compatible with the maps of families. -/
theorem map_toPoint {a b : Y} (f : a ⟶ b) : (π.map f).left ≫ toPoint M b = toPoint M a :=
  congrArg CommaMorphism.left (M.w f)

/-- The part of the base of a family above an open set. -/
theorem preimage_toPoint_le (V : M.pt.left.Opens) {a b : Y} (f : a ⟶ b) :
    toPoint M a ⁻¹ᵁ V ≤ (π.map f).left ⁻¹ᵁ toPoint M b ⁻¹ᵁ V := by
  rw [← map_toPoint f]
  rfl

variable {N : M.pt.left.Modules} [N.IsQuasicoherent] {L : StackModule π}

/-- The module `N` on the scheme `M.pt` under a stack is the **direct image** of the module `L` on
the stack, by the map `c` from its inverse image: sections of `L` over the part of the stack above
an open set `V`, one for each family and compatible with the maps of families, come from exactly one
section of `N` over `V`. -/
def IsDirectImage (c : ofQuasicoherent M.ι.app M.w N ⟶ L) : Prop :=
  ∀ (V : M.pt.left.Opens) (σ : ∀ y, Γ(L.obj y, toPoint M y ⁻¹ᵁ V)),
    (∀ ⦃a b : Y⦄ (f : a ⟶ b), L.pullSection f (preimage_toPoint_le V f) (σ b) = σ a) →
      ∃! s : Γ(N, V), ∀ y, (c.app y).app _ (pullbackSectionHom (toPoint M y) N le_rfl s) = σ y

end AlgebraicGeometry.StackModule
