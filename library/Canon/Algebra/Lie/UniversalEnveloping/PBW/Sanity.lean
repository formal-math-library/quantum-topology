import Canon.Algebra.Lie.UniversalEnveloping.PBW

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra.reesAlgebra

section General

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Characterisation: `Uℏ` contains the deformation parameter `ℏ` (as `1 ∈ U_{≤ 1}`) and the
generators `x ℏ` of the source's presentation (as `ι x ∈ U_{≤ 1}`). -/
theorem X_mem_and_C_ι_mul_X_mem :
    X ∈ reesAlgebra R L ∧ ∀ x : L, C (ι R x) * X ∈ reesAlgebra R L := by
  refine ⟨fun n => ?_, fun x n => ?_⟩
  · show (X : (UniversalEnvelopingAlgebra R L)[X]).coeff n ∈ _
    rw [coeff_X]
    split_ifs with h
    · subst h; rw [pow_one]; exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
    · exact zero_mem _
  · show (C (ι R x) * X).coeff n ∈ _
    rw [coeff_C_mul_X]
    split_ifs with h
    · subst h; rw [pow_one]; exact Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
    · exact zero_mem _

/-- Test (the source's relation): in `Uℏ`, the generators `x̃ = x ℏ` satisfy
`x̃ ỹ - ỹ x̃ = ℏ · [x, y]~`, i.e. `xy - yx = ℏ[x, y]` (sign `+`, one power of `ℏ`). -/
theorem lie_relation (x y : L) :
    (⟨C (ι R x) * X, (X_mem_and_C_ι_mul_X_mem R L).2 x⟩ : reesAlgebra R L) *
        ⟨C (ι R y) * X, (X_mem_and_C_ι_mul_X_mem R L).2 y⟩ -
      ⟨C (ι R y) * X, (X_mem_and_C_ι_mul_X_mem R L).2 y⟩ *
        ⟨C (ι R x) * X, (X_mem_and_C_ι_mul_X_mem R L).2 x⟩ =
      ⟨X, (X_mem_and_C_ι_mul_X_mem R L).1⟩ *
        ⟨C (ι R ⁅x, y⁆) * X, (X_mem_and_C_ι_mul_X_mem R L).2 ⁅x, y⁆⟩ := by
  have key : ∀ a b : UniversalEnvelopingAlgebra R L,
      C a * X * (C b * X) = C (a * b) * X * X := by
    intro a b
    rw [C_mul, mul_assoc (C a) X, ← mul_assoc X, (commute_X (C b)).eq]
    simp only [mul_assoc]
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, key, LieHom.map_lie,
    LieRing.of_associative_ring_bracket]
  rw [← sub_mul, ← sub_mul, ← C_sub, ← mul_assoc, (commute_X _).eq]

end General

section Line

variable (R : Type u) [CommRing R]

/-- The Lie homomorphism `R → R[X]`, `r ↦ r X`, from the one-dimensional abelian Lie
algebra `R` into the commutative algebra `R[X]`. -/
noncomputable def lineToPoly : R →ₗ⁅R⁆ R[X] :=
  { LinearMap.toSpanSingleton R R[X] X with
    map_lie' := by
      intro a b
      simp only [LieRing.of_associative_ring_bracket]
      rw [mul_comm a b, sub_self, mul_comm, sub_self]
      exact map_zero (LinearMap.toSpanSingleton R R[X] X) }

/-- `U(R) → R[X]` induced by `lineToPoly` sends `ι r` to `r X`. -/
theorem lift_lineToPoly_ι (r : R) : lift R (lineToPoly R) (ι R r) = r • X := by
  rw [lift_ι_apply]; rfl

/-- Non-instance: `ι 1 = 1 ℏ⁰` is not in `Uℏ` for the line `L = R` (`ι 1 ∉ U_{≤ 0} = R · 1`):
`Uℏ` is not all of `U[ℏ]`, and its degree-`0` part is the scalars only. -/
theorem C_ι_not_mem [Nontrivial R] : C (ι R (1 : R)) ∉ reesAlgebra R R := by
  intro h
  have h0 : (C (ι R (1 : R))).coeff 0 ∈
      (1 ⊔ LinearMap.range (ι R (L := R)).toLinearMap) ^ 0 := h 0
  rw [coeff_C_zero, pow_zero] at h0
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 h0
  have h1 := congrArg (fun u => (lift R (lineToPoly R) u).coeff 1) hr
  simp only [AlgHom.commutes, lift_lineToPoly_ι, one_smul, algebraMap_eq, coeff_C,
    coeff_X_one] at h1
  exact zero_ne_one h1

/-- Non-instance: `(ι 1)² ℏ` is not in `Uℏ` for the line `L = R` (`(ι 1)² ∈ U_{≤ 2}` but
`∉ U_{≤ 1}`): the `n`-th coefficient is constrained by `U_{≤ n}`, not by a larger term. -/
theorem C_ι_sq_mul_X_not_mem [Nontrivial R] :
    C (ι R (1 : R) ^ 2) * X ∉ reesAlgebra R R := by
  intro h
  have h1 : (C (ι R (1 : R) ^ 2) * X).coeff 1 ∈
      (1 ⊔ LinearMap.range (ι R (L := R)).toLinearMap) ^ 1 := h 1
  rw [coeff_C_mul_X, if_pos rfl, pow_one] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ha
  obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hb
  have h2 := congrArg (fun u => (lift R (lineToPoly R) u).coeff 2) hab
  simp only [map_add, map_pow, AlgHom.commutes, LieHom.coe_toLinearMap, lift_lineToPoly_ι,
    one_smul, algebraMap_eq, coeff_add, coeff_C, coeff_smul, coeff_X, coeff_X_pow] at h2
  norm_num at h2

end Line

end UniversalEnvelopingAlgebra.reesAlgebra
