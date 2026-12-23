/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CharacterVariety.IdealPoint

/-!
# The tautological representation at the closed points

Hara and Kitayama describe the tautological representation of a group `G` by its values: every
closed point `y` of the variety `R_n(G)` belongs to a representation `ρ_y`, and the value of the
tautological representation at `y` is `ρ_y`. Here a closed point is a homomorphism of the algebra of
regular functions to `ℂ`, and taking the value at it is a bijection of the closed points with the
representations.

## Main results

* `Checks.TautologicalRep.eq_tautologicalRep_iff`: the values at the closed points determine the
  tautological representation.
* `Checks.TautologicalRep.pointEquiv`: the bijection, given by the values of the tautological
  representation.
-/

namespace Checks.TautologicalRep

open CharacterVariety Matrix

variable (n : ℕ) (G : Type*) [Group G]

/-- The value of a regular function at a representation. -/
def evalAt (ρ : G →* SpecialLinearGroup (Fin n) ℂ) : coordinateRingSL n G →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ ρ).comp (coordinateRingSL n G).val

/-- **The closed points of `R_n(G)` are the representations**: the value of the tautological
representation at a closed point is its representation. -/
def pointEquiv :
    (coordinateRingSL n G →ₐ[ℂ] ℂ) ≃ (G →* SpecialLinearGroup (Fin n) ℂ) where
  toFun y := (SpecialLinearGroup.map (y : coordinateRingSL n G →+* ℂ)).comp (tautologicalRep n G)
  invFun ρ := evalAt n G ρ
  left_inv y := by
    refine AlgHom.adjoin_ext ?_
    rintro _ ⟨⟨γ, i, j⟩, rfl⟩
    rfl
  right_inv ρ := by
    ext γ i j
    rfl

/-- The value of the tautological representation at the closed point of `ρ` is `ρ`. -/
theorem map_evalAt_tautologicalRep (ρ : G →* SpecialLinearGroup (Fin n) ℂ) (γ : G) :
    SpecialLinearGroup.map (evalAt n G ρ : coordinateRingSL n G →+* ℂ) (tautologicalRep n G γ) =
      ρ γ :=
  DFunLike.congr_fun ((pointEquiv n G).apply_symm_apply ρ) γ

/-- **The tautological representation is given by its values at the closed points**: no other
representation over the ring of regular functions has the value `ρ` at the closed point of `ρ`. -/
theorem eq_tautologicalRep_iff (τ : G →* SpecialLinearGroup (Fin n) (coordinateRingSL n G)) :
    τ = tautologicalRep n G ↔ ∀ (ρ : G →* SpecialLinearGroup (Fin n) ℂ) (γ : G),
      SpecialLinearGroup.map (evalAt n G ρ : coordinateRingSL n G →+* ℂ) (τ γ) = ρ γ := by
  refine ⟨fun h => h ▸ map_evalAt_tautologicalRep n G, fun h => ?_⟩
  ext γ i j ρ
  exact congrFun (congrFun (congrArg Subtype.val (h ρ γ)) i) j

end Checks.TautologicalRep
