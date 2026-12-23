/-
A closed observable of the theory of the plane.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.ClosedObservables
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Plane
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Theory

/-!
# A closed observable of the theory of the plane

The value of four fields at points of a ball, two of them in the components of degree `-1` and two
in a component that the linear bracket does not meet, begins a closed observable on the ball.

## Main results

* `BVTheory.InnerTranslations.toFieldOp_bracket_apply`: the linear bracket in coordinates.
* `BVTheory.InnerTranslations.exists_closed_pointValue`
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential

namespace BVTheory.InnerTranslations

/-- The linear bracket in components. -/
theorem toFieldOp_bracket_apply {u : Rn 2 → Fin 24 → ℝ} (hu : ContDiff ℝ ∞ u) (x : Rn 2)
    (a : Fin 24) : (planeAlgebra.bracket 1).toFieldOp u x a =
      ∑ i, ∑ b, (linearConst i b a : ℝ) *
        fderiv ℝ (fun y => u y b) x (EuclideanSpace.single i 1) := by
  rw [planeAlgebra.toFieldOp_bracket, firstOrder_apply _ _ hu, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => (planeAlgebra.genMul_apply _ _ _).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [linearConst_planeAlgebra, fderiv_apply (hu.differentiable (by simp) x)]
  rfl

/-- The values of four fields at points of a ball, in the two components of degree `-1` and twice in
the component `8`, begin a closed observable on the ball. -/
theorem exists_closed_pointValue {r : ℝ} {p : Fin 4 → Rn 2} (hp : ∀ i, p i ∈ Metric.ball 0 r) :
    ∃ O, IsClassicalObservable (Metric.ball 0 r) 2 O ∧ planeAlgebra.theory.ceDifferential O = 0 ∧
      ∀ w : Kernel planeAlgebra.fields 4, IsSmoothKernel w →
        O 4 w = ∑ π, reindex π w p ![0, 1, 8, 8] := by
  let L (a : Fin 24) (i : Fin 2) (b : Fin 24) : ℤ :=
    if (a, i, b) ∈ [(0, 0, 2), (1, 0, 3), (0, 1, 4), (1, 1, 5), (1, 1, 2)] then 1
    else if (a, i, b) = (0, 1, 3) then -1 else 0
  have hL0 : ∀ a i b, planeAlgebra.fields.degree b ≠ 0 → L a i b = 0 := by decide +kernel
  have hL : ∀ a, planeAlgebra.fields.degree a = -1 → ∀ i j c, ∑ b, L a i b * linearConst j c b =
      if j = i ∧ c = a then 1 else 0 := by decide +kernel
  have hα : ∀ i j b, linearConst j b (![0, 1, 8, 8] i) = 0 := by decide +kernel
  refine planeAlgebra.theory.exists_closed_pointValue (fun _ => rfl) (by decide +kernel)
    (L := fun a i b => L a i b) (fun a i b h => Int.cast_eq_zero.2 (hL0 a i b h))
    (fun u hu (a : Fin 24) ha i y => ?_) hp (by decide +kernel) (by decide +kernel)
    fun u hu x i => ?_
  · calc ∑ b, (L a i b : ℝ) * (planeAlgebra.bracket 1).toFieldOp u y b
        = ∑ j, ∑ c, ((∑ b, L a i b * linearConst j c b : ℤ) : ℝ) *
            fderiv ℝ (fun z => u z c) y (EuclideanSpace.single j 1) := by
          simp_rw [toFieldOp_bracket_apply (contMDiff_iff_contDiff.1 hu), Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
      _ = _ := by
          simp_rw [hL a ha, ite_and]
          simp
  · refine (toFieldOp_bracket_apply (contMDiff_iff_contDiff.1 hu) x _).trans ?_
    simp [hα]

end BVTheory.InnerTranslations
