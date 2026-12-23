/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/Instances/Sphere.lean
  Copyright (c) 2021 Heather Macbeth. Authors: Heather Macbeth
-/
import Canon.Lemmas.ComplementaryLemmas.Automorphic.IdempotentFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A smooth function on the circle that is not `K`-finite

The circle `G = K` acts on its smooth functions by rotation, and so does its Hecke algebra. The
smooth functions that are fixed by an element of the Hecke algebra are `K`-finite
(`ComplementaryLemmas.finiteDimensional_span_translateRight`). But `z ↦ (2 - z)⁻¹` has infinitely many
linearly independent rotations, so no element of the Hecke algebra fixes it.

## Main results

* `ComplementaryLemmas.not_finiteDimensional_circleFunction`: `z ↦ (2 - z)⁻¹` is not `K`-finite.
* `ComplementaryLemmas.regularAct_circleFunction_ne`: no element of the Hecke algebra fixes it.
-/

open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- On the circle `z w` is not two. -/
theorem two_sub_mul_ne_zero (z w : Circle) : 2 - (z * w : ℂ) ≠ 0 := fun h => by
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [← Circle.coe_mul, Circle.norm_coe, Complex.norm_ofNat] at h1
  norm_num at h1

instance infinite_circle : Infinite Circle := by
  have := (Set.Ioc_infinite (neg_lt_self Real.pi_pos)).to_subtype
  exact Infinite.of_injective _ Circle.argEquiv.symm.injective

/-- The functions `z ↦ (2 - z w)⁻¹` on the circle, for `w` on the circle, are linearly
independent. -/
theorem linearIndependent_inv_two_sub :
    LinearIndependent ℂ fun (w z : Circle) => (2 - (z * w : ℂ))⁻¹ := by
  classical
  refine linearIndependent_iff'.2 fun s g hg w₀ hw₀ => ?_
  let P : Polynomial ℂ := ∑ w ∈ s, .C (g w) * ∏ v ∈ s.erase w, (2 - .X * .C (v : ℂ))
  have hev : ∀ z : ℂ, P.eval z = ∑ w ∈ s, g w * ∏ v ∈ s.erase w, (2 - z * v) := fun z => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_X]
  have hP : P = 0 := by
    refine P.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
      (f := fun z : Circle => (z : ℂ)) Circle.coe_injective).mono ?_)
    rintro _ ⟨z, rfl⟩
    refine (hev z).trans ?_
    have h1 : (∏ v ∈ s, (2 - (z * v : ℂ))) * ∑ w ∈ s, g w * (2 - (z * w : ℂ))⁻¹ = 0 := by
      have h2 := congrFun hg z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      rw [h2, mul_zero]
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.mul_prod_erase s _ hw]
    field_simp [two_sub_mul_ne_zero z w]
  have h2 := hev (2 * (w₀ : ℂ)⁻¹)
  rw [hP, Polynomial.eval_zero, Finset.sum_eq_single_of_mem w₀ hw₀] at h2
  · refine (mul_eq_zero.1 h2.symm).resolve_right (Finset.prod_ne_zero_iff.2 fun v hv h3 => ?_)
    refine Finset.ne_of_mem_erase hv (Circle.coe_injective ?_)
    have h4 : (w₀ : ℂ) ≠ 0 := Circle.coe_ne_zero w₀
    field_simp at h3
    linear_combination -h3 / 2
  · intro w _ hw
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hw.symm, hw₀⟩), mul_zero]
    rw [mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero w₀), mul_one, sub_self]

/-- Local instance to help the typeclass system to figure out `1 + 1 = 2`. -/
theorem fact_finrank_real_complex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

attribute [local instance] fact_finrank_real_complex

/-- The smooth function `z ↦ (2 - z)⁻¹` on the circle. -/
def circleFunction : smoothComplexFunctions (𝓡 1) Circle :=
  ⟨fun z => (2 - (z : ℂ))⁻¹, fun z => by
    have h1 : (2 : ℂ) - z ≠ 0 := by simpa using two_sub_mul_ne_zero z 1
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => (2 - w)⁻¹) (z : ℂ) :=
      (contDiffAt_const.sub contDiffAt_id).inv h1
    exact h2.contMDiffAt.comp z (contMDiff_coe_sphere (n := 1) (E := ℂ) z)⟩

/-- The whole group is a compact subgroup of the circle. -/
theorem compactSpace_top_circle : CompactSpace (⊤ : Subgroup Circle) :=
  isCompact_iff_compactSpace.1 isCompact_univ

attribute [local instance] compactSpace_top_circle

/-- The smooth function `z ↦ (2 - z)⁻¹` on the circle is not finite under rotations. -/
theorem not_finiteDimensional_circleFunction : ¬ FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun k : (⊤ : Subgroup Circle) =>
      smoothComplexFunctions.translateRight (k : Circle) circleFunction)) := fun h => by
  have h1 : LinearIndependent ℂ fun k : (⊤ : Subgroup Circle) =>
      smoothComplexFunctions.translateRight (k : Circle) circleFunction :=
    LinearIndependent.of_comp (smoothComplexFunctions (𝓡 1) Circle).subtype
      (linearIndependent_inv_two_sub.comp Subtype.val Subtype.val_injective)
  have h2 : Infinite (⊤ : Subgroup Circle) := Subgroup.topEquiv.toEquiv.infinite_iff.2 inferInstance
  exact h2.not_finite (linearIndependent_span h1).finite

/-- No element of the Hecke algebra of the circle fixes `z ↦ (2 - z)⁻¹`. -/
theorem regularAct_circleFunction_ne (S : archimedeanHeckeAlgebra (𝓡 1) Circle ⊤) :
    regularAct (𝓡 1) Circle ⊤ S circleFunction ≠ circleFunction := fun h =>
  not_finiteDimensional_circleFunction (finiteDimensional_span_translateRight h)

end ComplementaryLemmas
