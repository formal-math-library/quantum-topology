/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Sewing.LevelModule

/-!
# Smooth currents are smooth modules of the affine Lie algebra

## Main results

* `LieAlgebra.Currents.bijective_currents`: a space with smooth currents of level `ℓ` is the same
  as a smooth module of level `ℓ` over the affine Lie algebra, the currents being its modes.
-/

namespace LieAlgebra.Currents

open AffineLaurent
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The smooth currents `LieAlgebra.Currents` of level `ℓ` on `M` are the smooth modules of level
`ℓ` over the affine Lie algebra**, the central extension of `g((t))` by the form `κ`: every family
of currents consists of the modes `x ⊗ t ^ m` of exactly one such module structure on `M`. -/
theorem bijective_currents (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) :
    Function.Bijective fun ρ : {ρ : LevelModule hκ hκs ℓ M // IsSmoothModule ρ} =>
      (currents ρ.1 ρ.2 : Currents κ ℓ M) := by
  refine ⟨fun ρ ρ' h => Subtype.ext (Subtype.ext (LieHom.ext fun z => LinearMap.ext fun v => ?_)),
    fun J => ?_⟩
  · obtain ⟨l, a, rfl⟩ := exists_eq_loop_add z
    rw [map_add, map_add, map_smul, map_smul, ρ.1.2, ρ'.1.2, LinearMap.add_apply,
      LinearMap.add_apply]
    refine congrArg (· + _) ?_
    induction l with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | tmul c x =>
      obtain ⟨N, hN⟩ := ρ.2 v
      obtain ⟨N', hN'⟩ := ρ'.2 v
      have hsum : ∀ ρ : {ρ : LevelModule hκ hκs ℓ M // IsSmoothModule ρ},
          (∃ n ≤ max N N', ∀ d : LaurentSeries ℂ, (∀ k < n, d.coeff k = 0) →
            ρ.1.toLieHom (loop hκ hκs (d ⊗ₜ x)) v = 0) →
          ρ.1.toLieHom (loop hκ hκs (c ⊗ₜ x)) v = ∑ k ∈ Finset.Icc c.order (max N N'),
            c.coeff k • (currents ρ.1 ρ.2).mode k x v := fun ρ ⟨n, hn, hd⟩ =>
        loop_apply_eq_sum ρ.1 hd (fun k => HahnSeries.coeff_eq_zero_of_lt_order) (by omega)
      exact (hsum ρ ⟨N, le_max_left _ _, fun d => hN d x⟩).trans ((Finset.sum_congr rfl fun k _ =>
        congrArg (fun J : Currents κ ℓ M => c.coeff k • J.mode k x v) h).trans
          (hsum ρ' ⟨N', le_max_right _ _, fun d => hN' d x⟩).symm)
  · have hJ : ∀ J J' : Currents κ ℓ M, J.mode = J'.mode → J = J' := by
      rintro ⟨⟩ ⟨⟩ rfl
      rfl
    obtain ⟨ρ, hρ, -, hm⟩ := J.exists_levelModule hκ hκs
    exact ⟨⟨ρ, hρ⟩, hJ _ _ (funext hm)⟩

end LieAlgebra.Currents
