/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Canon.Lemmas.Checks.GreenJulg

/-!
# The twisted `K`-group of a finite group and the crossed product

For a finite group `G` the theorem of Green and Julg takes the twisted equivariant `K`-group of a
bundle `τ` of algebras of compact operators to the kernel of the homomorphism from `K_0` of the
skew group algebra `Γ₀⁺ ⋊ G` to `K_0` of `ℂ ⋊ G = ℂ[G]` that the augmentation `z + f ↦ z` of the
algebra `Γ₀⁺` of sections induces.  The crossed product `Γ₀ ⋊ G` is the kernel of
`Γ₀⁺ ⋊ G → ℂ[G]`, a split surjection, so this is `K_0` of the crossed product.

## Main results

* `Checks.GreenJulg.map_twistedK`: the image of the twisted `K`-group.
-/

open KTheory

namespace Checks.GreenJulg

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  [MulSemiringAction G (Unitization ℂ τ.sectionAlgebra)] (hτ : ∀ g a, τ.action g a = g • a)
  [MulSemiringAction G ℂ] (h : ∀ (g : G) (z : ℂ), z = g • z)

/-- The augmentation `z + f ↦ z` of the algebra `Γ₀⁺`. -/
def counit : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] ℂ :=
  Unitization.fstHom ℂ τ.sectionAlgebra

include hτ h in
/-- The augmentation commutes with the action of the group, trivial on `ℂ`. -/
theorem counit_smul (g : G) (a : Unitization ℂ τ.sectionAlgebra) :
    counit τ (g • a) = g • counit τ a :=
  (congrArg (counit τ) (hτ g a).symm).trans ((τ.fstHom_action g a).trans (h g _))

variable [Fintype G] [DecidableEq G] [DiscreteTopology G]
  [SMulCommClass G ℂ (Unitization ℂ τ.sectionAlgebra)] [SMulCommClass G ℂ ℂ]

/-- For a finite group the isomorphism from the equivariant `K_0` of `Γ₀⁺` to `K_0` of the skew
group algebra takes the twisted `K`-group to `K_0` of the crossed product `Γ₀ ⋊ G`, the kernel
of the homomorphism to `K_0` of the group algebra. -/
theorem map_twistedK :
    τ.twistedK.map (addEquiv hτ).toAddMonoidHom =
      (equivariantK0.map (β := (1 : Unit →* _)) (skewMap (counit τ) (counit_smul τ hτ h))
        fun _ _ => rfl).ker :=
  map_ker hτ (β := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) h (counit τ) (counit_smul τ hτ h) τ.fstHom_action

end Checks.GreenJulg
