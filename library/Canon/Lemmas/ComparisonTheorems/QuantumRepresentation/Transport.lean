/-
Homomorphisms to the automorphisms of a vector space modulo scalars, read on an isomorphic space.
-/
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Projective representations on isomorphic spaces

A homomorphism to the automorphisms of a vector space modulo their centre can be read on every
isomorphic space.

## Main result

* `ComparisonTheorems.QuantumRepresentation.exists_monoidHom_conj`
-/

namespace ComparisonTheorems.QuantumRepresentation

variable {G k V W : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A homomorphism `ρ` to the automorphisms of `V` modulo their centre, read on a space `W` which
`Θ` identifies with `V`: an automorphism `T` of `W` represents the image of `φ` exactly when
`Θ ∘ T ∘ Θ⁻¹` represents `ρ φ`. -/
theorem exists_monoidHom_conj (Θ : W ≃ₗ[k] V)
    (ρ : G →* (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V)) :
    ∃ ρ' : G →* (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W),
      ∀ φ T, ρ' φ = QuotientGroup.mk T ↔ ρ φ = QuotientGroup.mk (Θ.symm.trans (T.trans Θ)) := by
  let c : (V ≃ₗ[k] V) ≃* (W ≃ₗ[k] W) :=
    { toFun := fun T => Θ.trans (T.trans Θ.symm)
      invFun := fun T => Θ.symm.trans (T.trans Θ)
      left_inv := fun T => LinearEquiv.ext fun x => by simp
      right_inv := fun T => LinearEquiv.ext fun x => by simp
      map_mul' := fun T U => LinearEquiv.ext fun x => by simp }
  have hc : ∀ T, T ∈ Subgroup.center (V ≃ₗ[k] V) ↔ c T ∈ Subgroup.center (W ≃ₗ[k] W) := fun T => by
    rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff, c.surjective.forall]
    simp only [← map_mul, c.injective.eq_iff]
  refine ⟨(QuotientGroup.map _ (Subgroup.center (W ≃ₗ[k] W)) c.toMonoidHom fun T hT =>
    (hc T).1 hT).comp ρ, fun φ T => ?_⟩
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (ρ φ)
  rw [MonoidHom.comp_apply, ← hU]
  refine QuotientGroup.eq.trans (Iff.trans ?_ QuotientGroup.eq.symm)
  rw [hc, map_mul, map_inv]
  exact iff_of_eq (congrArg (fun X => (c U)⁻¹ * X ∈ Subgroup.center (W ≃ₗ[k] W))
    (c.apply_symm_apply T).symm)

end ComparisonTheorems.QuantumRepresentation
