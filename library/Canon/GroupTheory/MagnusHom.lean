/-
The Magnus expansion of a free group of finite rank, with integer coefficients.
-/
import Canon.GroupTheory.MagnusExpansion

/-!
# The Magnus expansion of the free group on `m` generators

The Magnus expansion of the free group `F_m` on the generators `x_0, …, x_{m-1}` is the
homomorphism from `F_m` to the units of the ring of power series with integer coefficients in
`m` variables that do not commute, determined by `x_i ↦ 1 + X_i`.

## Main definitions

* `FreeGroup.magnusHom m`: the Magnus expansion of the free group on `m` generators, with integer
  coefficients.  It is the case of the integers and of the index set `Fin m` of
  `FreeGroup.magnus`, which allows any commutative ring of coefficients and any set of
  generators.
-/

/-- The Magnus expansion of the free group `F_m` on the generators `x_0, …, x_{m-1}`: the group
homomorphism `M` from `F_m` to the group of units of the ring `ℤ⟨⟨X_0, …, X_{m-1}⟩⟩` of formal
power series with integer coefficients in `m` variables that do not commute with one another,
determined by `M(x_i) = 1 + X_i` for every `i`.  Hence `M(x_i⁻¹) = 1 - X_i + X_i ^ 2 - ⋯`, the
inverse of the series `1 + X_i`.

See more: cdm-vassiliev-book p.355
See more: cdm-vassiliev-book p.355
Convention: generators and variables are indexed by `Fin m`, that is from `0` to `m - 1`; the ring of power series in non-commuting variables is the graded completion of the free ring `FreeAlgebra ℤ (Fin m)` for the grading by degree. -/
noncomputable def FreeGroup.magnusHom (m : ℕ) :
    FreeGroup (Fin m) →* (GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m)))ˣ :=
  FreeGroup.lift fun i =>
    GradedCompletion.onePlus (FreeAlgebra.gradedPart ℤ (Fin m)) (FreeAlgebra.ι ℤ i) <| by
      rw [FreeAlgebra.gradedPart, pow_one]
      exact Submodule.subset_span ⟨i, rfl⟩
