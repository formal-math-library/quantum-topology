/-
An intertwiner of a change of variable is unique up to a scalar.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Intertwiner

/-!
# Uniqueness of intertwiners

On an irreducible highest weight module whose vectors killed by the positive loops and by the
given subspace of `g` are the multiples of the generator, two intertwiners of one change of
variable differ by a scalar.  So the changes of variable act projectively on such a module.

## Main results

* `LieAlgebra.AffineLaurent.exists_eq_smul_of_intertwiner`.
* `LieAlgebra.AffineLaurent.exists_comp_eq_smul_of_intertwiner`: the action is projective.
-/

open scoped TensorProduct
open LaurentSeries

noncomputable section

namespace LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g M : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} [AddCommGroup M] [Module ℂ M]
  {ρ : LevelModule hκ hκs ℓ M} {v : M} {np : Submodule ℂ g}
  (hv : v ≠ 0) (hv0 : ∀ x ∈ np, loopAction ρ 1 x v = 0)
  (hvpos : ∀ f ∈ orderFrom ℂ 1, ∀ x, loopAction ρ f x v = 0)
  (hsing : ∀ w, (∀ x ∈ np, loopAction ρ 1 x w = 0) →
    (∀ f ∈ orderFrom ℂ 1, ∀ x, loopAction ρ f x w = 0) → ∃ a : ℂ, w = a • v)
  (hirr : ∀ T : Submodule ℂ M, (∀ u, ∀ w ∈ T, ρ.toLieHom u w ∈ T) → T = ⊥ ∨ T = ⊤)

include hv hv0 hvpos hsing hirr

/-- A map commuting with all loops is a scalar. -/
theorem exists_eq_smul_one_of_commute (T : Module.End ℂ M)
    (hT : ∀ f x w, T (loopAction ρ f x w) = loopAction ρ f x (T w)) : ∃ a : ℂ, T = a • 1 := by
  obtain ⟨a, ha⟩ := hsing (T v) (fun x hx => by rw [← hT, hv0 x hx, map_zero])
    fun f hf x => by rw [← hT, hvpos f hf x, map_zero]
  refine ⟨a, LinearMap.ext fun w => ?_⟩
  suffices h : LinearMap.ker (T - a • 1) = ⊤ from
    sub_eq_zero.1 (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : w ∈ LinearMap.ker (T - a • 1)))
  refine (hirr _ fun u w hw => ?_).resolve_left fun h => hv ?_
  · have hw' : T w = a • w := sub_eq_zero.1 (LinearMap.mem_ker.1 hw)
    obtain ⟨l, b, rfl⟩ := exists_eq_loop_add u
    have hl : T (ρ.toLieHom (loop hκ hκs l) w) = a • ρ.toLieHom (loop hκ hκs l) w := by
      induction l using TensorProduct.induction_on with
      | zero => simp
      | tmul f x => rw [← loopAction_apply, hT, hw', map_smul]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, smul_add]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, map_add, map_smul,
      LevelModule.map_center]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul,
      hl, hw']
  · refine (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_ker.2 ?_)
    rw [LinearMap.sub_apply, ha, LinearMap.smul_apply, Module.End.one_apply, sub_self]

/-- **Two intertwiners of one change of variable differ by a scalar.** -/
theorem exists_eq_smul_of_intertwiner {σ : LaurentSeries ℂ → LaurentSeries ℂ} (G G' : M ≃ₗ[ℂ] M)
    (hG : ∀ f x w, G (loopAction ρ f x w) = loopAction ρ (σ f) x (G w))
    (hG' : ∀ f x w, G' (loopAction ρ f x w) = loopAction ρ (σ f) x (G' w)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ w, G' w = a • G w := by
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_commute hv hv0 hvpos hsing hirr
    (G.symm.toLinearMap ∘ₗ G'.toLinearMap) fun f x w => by
      apply G.injective
      simp [hG, hG']
  have h : ∀ w, G' w = a • G w := fun w => by
    have h := congrArg G (LinearMap.congr_fun ha w)
    simpa using h
  refine ⟨a, fun h0 => hv (G'.injective ?_), h⟩
  rw [h, h0, zero_smul, map_zero]

/-- **Changes of variable act projectively**: intertwiners of `σ` and of `τ` compose to a multiple
of an intertwiner of their composition. -/
theorem exists_comp_eq_smul_of_intertwiner {σ τ : LaurentSeries ℂ → LaurentSeries ℂ}
    (G G' G'' : M ≃ₗ[ℂ] M)
    (hG : ∀ f x w, G (loopAction ρ f x w) = loopAction ρ (σ f) x (G w))
    (hG' : ∀ f x w, G' (loopAction ρ f x w) = loopAction ρ (τ f) x (G' w))
    (hG'' : ∀ f x w, G'' (loopAction ρ f x w) = loopAction ρ (σ (τ f)) x (G'' w)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ w, G (G' w) = a • G'' w :=
  exists_eq_smul_of_intertwiner hv hv0 hvpos hsing hirr G'' (G'.trans G) (σ := σ ∘ τ) hG''
    fun f x w => by simp [hG, hG']

end LieAlgebra.AffineLaurent
