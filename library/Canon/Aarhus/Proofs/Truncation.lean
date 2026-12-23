import Canon.LMO.Universal
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Series of trivalent graphs in the truncated algebras

The terms of degree at most `n` of a series give its class in the algebra of trivalent graphs
modulo those of degree greater than `n`. This is a homomorphism of rings, and the part of degree
`n` of the class is the term of degree `n` of the series.

## Main definitions

* `Jacobi.Space.Completed.toTruncated R n`: the homomorphism.

## Main results

* `LMO.omegaSeries.topPart_toTruncated`: the part of degree `n` of the class.
* `Jacobi.Space.Completed.toTruncated_inverse`: inverses of units.
-/

noncomputable section

namespace Jacobi.Space.Completed

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The class of the sum of the terms of degree at most `n`. -/
def toTruncatedLinear : Space.Completed R →ₗ[R] Space.Truncated R n :=
  (Space.Truncated.mk R n).toLinearMap ∘ₗ
    ∑ j ∈ Finset.range (n + 1), GradedCompletion.component (Space.degreePart R) j

theorem toTruncatedLinear_apply (x : Space.Completed R) :
    toTruncatedLinear R n x = Space.Truncated.mk R n
      (∑ j ∈ Finset.range (n + 1), GradedCompletion.component (Space.degreePart R) j x) := by
  simp [toTruncatedLinear]

theorem toTruncatedLinear_one : toTruncatedLinear R n 1 = 1 := by
  rw [toTruncatedLinear_apply, Finset.sum_eq_single 0, GradedCompletion.component_zero_one,
    map_one]
  · intro j _ hj
    rw [GradedCompletion.component_one, if_neg hj]
  · simp

theorem toTruncatedLinear_mul (x y : Space.Completed R) :
    toTruncatedLinear R n (x * y) = toTruncatedLinear R n x * toTruncatedLinear R n y := by
  simp only [toTruncatedLinear_apply, GradedCompletion.component_mul, map_sum, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have h : ∀ (F : ℕ × ℕ → Space.Truncated R n), ∀ j ∈ Finset.range (n + 1),
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, F p =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) with p.1 + p.2 = j, F p := fun F j hj =>
    Finset.sum_congr (by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal] at hj ⊢
      omega) fun _ _ => rfl
  rw [Finset.sum_congr rfl (h _), Finset.sum_fiberwise_eq_sum_filter, Finset.sum_filter_of_ne]
  intro p _ hp
  by_contra hlt
  rw [Finset.mem_range, not_lt] at hlt
  refine hp ?_
  rw [← map_mul]
  have hx : GradedCompletion.component (Space.degreePart R) p.1 x ∈
      Space.trivalentPart R Empty (2 * p.1) :=
    GradedCompletion.component_mem (𝒜 := Space.degreePart R) p.1 x
  have hy : GradedCompletion.component (Space.degreePart R) p.2 y ∈
      Space.trivalentPart R Empty (2 * p.2) :=
    GradedCompletion.component_mem (𝒜 := Space.degreePart R) p.2 y
  exact Space.Truncated.mk_eq_zero_of_mem R (by omega) (Space.mul_mem_trivalentPart R hx hy)

/-- The class of a series in the algebra of trivalent graphs modulo those of degree greater
than `n`. -/
def toTruncated : Space.Completed R →ₐ[R] Space.Truncated R n :=
  AlgHom.ofLinearMap (toTruncatedLinear R n) (toTruncatedLinear_one R n)
    (toTruncatedLinear_mul R n)

theorem toTruncated_apply (x : Space.Completed R) :
    toTruncated R n x = Space.Truncated.mk R n
      (∑ j ∈ Finset.range (n + 1), GradedCompletion.component (Space.degreePart R) j x) :=
  toTruncatedLinear_apply R n x

/-- The homomorphism carries the inverse of a unit to the inverse. -/
theorem toTruncated_inverse {x : Space.Completed R} (hx : IsUnit x) :
    toTruncated R n (Ring.inverse x) = Ring.inverse (toTruncated R n x) := by
  have h := (Ring.inverse_mul_eq_iff_eq_mul (toTruncated R n x) 1
    (toTruncated R n (Ring.inverse x)) (hx.map (toTruncated R n))).2
    (by rw [← map_mul, Ring.mul_inverse_cancel _ hx, map_one])
  rw [mul_one] at h
  exact h.symm

end Jacobi.Space.Completed

namespace LMO

open Jacobi

/-- The part of degree `n` of the class of a series is its term of degree `n`. -/
theorem omegaSeries.topPart_toTruncated {R : Type*} [CommRing R] (n : ℕ) (x : Space.Completed R) :
    omegaSeries.topPart R n (Space.Completed.toTruncated R n x) =
      GradedCompletion.component (Space.degreePart R) n x := by
  rw [Space.Completed.toTruncated_apply, omegaSeries.topPart_mk, map_sum,
    Finset.sum_eq_single n]
  · exact Space.vertexProj_of_mem R _ (GradedCompletion.component_mem n x)
  · intro j _ hj
    exact Space.vertexProj_of_mem_ne R (by omega) (GradedCompletion.component_mem j x)
  · simp

end LMO

end
