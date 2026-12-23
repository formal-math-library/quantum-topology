import Canon.RingTheory.GradedCompletion
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The Magnus expansion of a free group

The Magnus expansion embeds the free group on a set `X` of generators into the units of the
algebra of formal power series in non-commuting variables indexed by `X`: the generator `x`
goes to `1 + X_x`, hence its inverse to `1 - X_x + X_x ^ 2 - ⋯`. The algebra of such power
series is the graded completion of the free algebra on `X` for the grading by degree.

## Main definitions

* `GradedCompletion.onePlus`: the unit `1 + a` of a graded completion, for `a` of degree one.
* `FreeGroup.magnus R X`: the Magnus expansion of the free group on `X` with coefficients in `R`.
-/

open PowerSeries

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The unit `1 + a` of the graded completion, for an element `a` of degree one. Its inverse is
the alternating geometric series `1 - a + a ^ 2 - a ^ 3 + ⋯`, whose term of degree `d` is
`(-a) ^ d`. -/
noncomputable def onePlus (a : A) (ha : a ∈ 𝒜 1) : (GradedCompletion 𝒜)ˣ where
  val := ⟨1 + monomial 1 a, fun d => by
    rw [map_add, coeff_one, coeff_monomial]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with h
      · exact h ▸ SetLike.GradedOne.one_mem
      · exact Submodule.zero_mem _
    · split_ifs with h
      · exact h ▸ ha
      · exact Submodule.zero_mem _⟩
  inv := ⟨mk fun d => (-a) ^ d, fun d => by
    rw [coeff_mk]
    have h := SetLike.pow_mem_graded d (Submodule.neg_mem _ ha)
    rwa [smul_eq_mul, mul_one] at h⟩
  val_inv := Subtype.ext <| by
    change (1 + monomial 1 a) * (mk fun d => (-a) ^ d) = (1 : PowerSeries A)
    have hm : monomial 1 a = C a * X := by
      rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
    ext d
    rw [add_mul, one_mul, map_add, coeff_mk, hm, mul_assoc]
    cases d with
    | zero => simp
    | succ d => rw [coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one, pow_succ']; simp
  inv_val := Subtype.ext <| by
    change (mk fun d => (-a) ^ d) * (1 + monomial 1 a) = (1 : PowerSeries A)
    have hm : monomial 1 a = X * C a := by
      rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]
    ext d
    rw [mul_add, mul_one, map_add, coeff_mk, hm, ← mul_assoc]
    cases d with
    | zero => simp
    | succ d => rw [coeff_mul_C, coeff_succ_mul_X, coeff_mk, coeff_one, pow_succ]; simp

end GradedCompletion

/-- The Magnus expansion of the free group on `X`: the homomorphism into the group of units of
the algebra of formal power series in non-commuting variables `X_x`, `x ∈ X`, that sends each
generator `x` to `1 + X_x`. The inverse of a generator therefore goes to
`1 - X_x + X_x ^ 2 - X_x ^ 3 + ⋯`.

See more: cdm-vassiliev-book p.355
Convention: coefficients lie in any commutative ring `R` and generators are indexed by any type `X`, where the source takes the integers and `x_1, …, x_m`; the power series algebra is the graded completion of `FreeAlgebra R X` for the grading by degree. -/
noncomputable def FreeGroup.magnus (R : Type*) [CommRing R] (X : Type*) :
    FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ :=
  FreeGroup.lift fun x =>
    GradedCompletion.onePlus (FreeAlgebra.gradedPart R X) (FreeAlgebra.ι R x) <| by
      rw [FreeAlgebra.gradedPart, pow_one]
      exact Submodule.subset_span ⟨x, rfl⟩
