import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.ArmCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarAdjunction

/-!
# The function of the walk of the unit

The function of the walk of the unit of the planar steps falls up to the middle and then rises.

## Main results

* `HigherFusion.Arm.walkFn_unit`, `HigherFusion.Arm.deriv_walkFn_unit`
-/

open CategoryTheory Bundle Simplicial Opposite Set
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Arm

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold Canon Canon.Bordism BdryChart
open Real (smoothTransition)

/-- The function of the walk of the unit. -/
theorem walkFn_unit (t : ℝ) : walkFn (Bordism.seq [2, 1, 2]) 2 t =
    3 / 2 - smoothTransition (2 * t - 1 / 2) + smoothTransition (2 * (t - 1) - 1 / 2) := by
  simp [walkFn, heightFn, Finset.sum_range_succ, walkHeight, Bordism.seq]
  ring

/-- Up to the middle the function of the walk of the unit falls, and then it rises. -/
theorem deriv_walkFn_unit (t : ℝ) :
    (t ≤ 1 → deriv (walkFn (Bordism.seq [2, 1, 2]) 2) t ≤ 0) ∧
      (1 ≤ t → 0 ≤ deriv (walkFn (Bordism.seq [2, 1, 2]) 2) t) := by
  have hσ : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
  have hd : HasDerivAt (walkFn (Bordism.seq [2, 1, 2]) 2)
      (-(deriv smoothTransition (2 * t - 1 / 2) * 2) +
        deriv smoothTransition (2 * (t - 1) - 1 / 2) * 2) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall walkFn_unit)
    exact (((hσ _).hasDerivAt.comp t ((((hasDerivAt_id' t).const_mul 2).sub_const _).congr_deriv
      (by ring))).const_sub _).add ((hσ _).hasDerivAt.comp t
        (((((hasDerivAt_id' t).sub_const 1).const_mul 2).sub_const _).congr_deriv (by ring)))
  have hnn : ∀ x, 0 ≤ deriv smoothTransition x := fun x ↦ smoothTransition.monotone.deriv_nonneg
  have hlo : ∀ x < 0, deriv smoothTransition x = 0 := fun x hx ↦ by
    have e : smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
        smoothTransition.zero_of_nonpos hy.le
    rw [e.deriv_eq, deriv_const]
  have hhi : ∀ x, 1 < x → deriv smoothTransition x = 0 := fun x hx ↦ by
    have e : smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
        smoothTransition.one_of_one_le (le_of_lt hy)
    rw [e.deriv_eq, deriv_const]
  rw [hd.deriv]
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [hlo (2 * (t - 1) - 1 / 2) (by linarith)]
    linarith [hnn (2 * t - 1 / 2)]
  · rw [hhi (2 * t - 1 / 2) (by linarith)]
    linarith [hnn (2 * (t - 1) - 1 / 2)]

end HigherFusion.Arm

end
