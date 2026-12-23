/-
Faces of seminorm balls as exposed subsets.
-/
import Canon.Analysis.Convex.SeminormFace
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Faces of seminorm balls and exposed subsets

* `Seminorm.isUnitBallFace_iff_isExposed`: in finite dimension a face of the unit ball of a
  seminorm is a nonempty exposed subset of the ball other than the ball itself.
-/

open Set

namespace Seminorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- A face of the unit ball of a seminorm is a nonempty exposed subset of the ball other than the
ball itself. -/
theorem isUnitBallFace_iff_isExposed {p : Seminorm ℝ V} {F : Set V} :
    p.IsUnitBallFace F ↔
      F.Nonempty ∧ F ≠ p.closedBall 0 1 ∧ IsExposed ℝ (p.closedBall 0 1) F := by
  constructor
  · rintro ⟨hne, ℓ, hℓ, rfl⟩
    refine ⟨hne, fun h => ?_, fun _ => ⟨LinearMap.toContinuousLinearMap ℓ, ?_⟩⟩
    · have h0 : (0 : V) ∈ p.closedBall 0 1 ∩ {v | ℓ v = 1} := by
        rw [h]
        simp
      simpa using h0.2
    · ext x
      refine ⟨fun hx => ⟨hx.1, fun y hy => (hℓ y hy).trans_eq hx.2.symm⟩, fun hx => ⟨hx.1, ?_⟩⟩
      obtain ⟨w, hw⟩ := hne
      exact (hℓ x hx.1).antisymm (hw.2.symm.trans_le (hx.2 w hw.1))
  · rintro ⟨hne, hF, hexp⟩
    obtain ⟨l, rfl⟩ := hexp hne
    obtain ⟨w, hw, hmax⟩ := hne
    have hc0 : 0 ≤ l w := by simpa using hmax 0 (by simp)
    have hc : 0 < l w := hc0.lt_of_ne fun h0 => hF (Subset.antisymm (sep_subset _ _) fun x hx =>
      ⟨hx, fun y hy => by
        have h1 := hmax (-x) (by simpa [mem_closedBall_zero] using hx)
        have h2 := hmax y hy
        rw [map_neg] at h1
        linarith⟩)
    refine ⟨⟨w, hw, hmax⟩, (l w)⁻¹ • l.toLinearMap, fun v hv => ?_, ?_⟩
    · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hc, mul_one]
      exact hmax v hv
    · ext x
      simp only [mem_ofPred_eq, mem_inter_iff, LinearMap.smul_apply, smul_eq_mul,
        inv_mul_eq_iff_eq_mul₀ hc.ne', mul_one, ContinuousLinearMap.coe_coe]
      exact ⟨fun hx => ⟨hx.1, (hmax x hx.1).antisymm (hx.2 w hw)⟩,
        fun hx => ⟨hx.1, fun y hy => (hmax y hy).trans_eq hx.2.symm⟩⟩

end Seminorm
