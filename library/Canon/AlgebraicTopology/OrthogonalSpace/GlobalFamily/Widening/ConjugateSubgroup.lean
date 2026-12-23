import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily

namespace GlobalFamily.Widening.ConjugateSubgroup

/-- The group of all permutations of `ℤ`, with the discrete topology, is not a compact Lie group:
it is infinite and discrete, so not compact. -/
theorem not_isCompactLieGroup_perm_int :
    (letI : TopologicalSpace (Equiv.Perm ℤ) := ⊥; ¬ IsCompactLieGroup (Equiv.Perm ℤ)) := by
  let _ : TopologicalSpace (Equiv.Perm ℤ) := ⊥
  have : DiscreteTopology (Equiv.Perm ℤ) := ⟨rfl⟩
  rintro ⟨hc, -⟩
  have hfin : Finite (Equiv.Perm ℤ) := finite_of_compact_of_discrete
  have hinj : Function.Injective (fun n : ℤ => Equiv.addRight n) := by
    intro a b h
    have h0 := congrArg (fun e : Equiv.Perm ℤ => e 0) h
    simpa using h0
  exact (Infinite.of_injective _ hinj).not_finite hfin

/-- In the permutations of `ℤ`, the shift `g = (x ↦ x + 1)` conjugates the transposition `(0 1)`
to `g⁻¹ (0 1) g = (-1 0)`. -/
theorem inv_shift_mul_swap_mul_shift :
    (Equiv.addRight (1 : ℤ))⁻¹ * Equiv.swap 0 1 * Equiv.addRight 1 = Equiv.swap (-1) 0 := by
  have h := Equiv.swap_apply_apply (Equiv.addRight (1 : ℤ))⁻¹ 0 1
  rw [inv_inv] at h
  rw [← h]
  rfl

/-- `H^g` at `G = Equiv.Perm ℤ`, `H = ⟨(0 1)⟩` and the shift `g = (x ↦ x + 1)`:
`⟨(0 1)⟩^g = ⟨(-1 0)⟩`. -/
theorem conjugate_swap_shift :
    (Subgroup.zpowers (Equiv.swap (0 : ℤ) 1)).conjugate (Equiv.addRight 1) =
      Subgroup.zpowers (Equiv.swap (-1) 0) := by
  rw [Subgroup.conjugate, MonoidHom.map_zpowers, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv,
    inv_shift_mul_swap_mul_shift]

/-- The conjugation isomorphism `c_g = MulEquiv.subgroupMap (MulAut.conj g⁻¹) H : H ≃* H^g` at
the same group, subgroup and shift sends `(0 1)` to `(-1 0)`. -/
theorem subgroupMap_conj_swap_shift :
    ((MulEquiv.subgroupMap (MulAut.conj (Equiv.addRight (1 : ℤ))⁻¹)
        (Subgroup.zpowers (Equiv.swap (0 : ℤ) 1)) :
        Subgroup.zpowers (Equiv.swap (0 : ℤ) 1) ≃*
          (Subgroup.zpowers (Equiv.swap (0 : ℤ) 1)).conjugate (Equiv.addRight 1))
        ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩ : Equiv.Perm ℤ) = Equiv.swap (-1) 0 := by
  rw [MulEquiv.coe_subgroupMap_apply, MulAut.conj_apply, inv_inv, inv_shift_mul_swap_mul_shift]

end GlobalFamily.Widening.ConjugateSubgroup
