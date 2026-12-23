import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPaths

/-!
# Lifts of frames to smoothed frames

Forgetting the smoothing identifies smoothings of one frame.

## Main results

* `CobordismSingularities.SimpleData.exists_ne_forgetSmoothing_eq`: two smoothed frames of one
  frame, the point moved to two places.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities.SimpleData

/-- The point moved to the origin and moved to `1` on the free coordinate `4` are two smoothed
frames of one frame. -/
theorem exists_ne_forgetSmoothing_eq :
    ∃ p q : pointDatum.smoothFrames _⦋0⦌,
      p ≠ q ∧ pointDatum.forgetSmoothing.app _ p = pointDatum.forgetSmoothing.app _ q := by
  let a : Fin 5 → ℝ := Pi.single 4 1
  have hfree : ∀ (c : ℝ) q, extendZero 5 (c • a) (bodySlot 0 q) = 0 := fun c q => by
    have h4 : bodySlot 0 q ≠ 4 := by simp [bodySlot]; omega
    by_cases hi : bodySlot 0 q < 5
    · simp [extendZero, hi, a, Fin.ext_iff, h4]
    · simp [extendZero, hi]
  let p : ℝ → pointDatum.smoothFrames _⦋0⦌ := fun c =>
    ⟨(ContinuousMap.const _ onlyFrame, pointPath fun _ => c • a),
      isSmoothing_pointPath _ contDiff_const ⟨‖c • a‖, fun _ => le_rfl⟩ fun _ => hfree c⟩
  refine ⟨p 0, p 1, fun h => ?_, rfl⟩
  have h0 : ((ExtSimplex.vertex (0 : Fin (0 + 1)), (0 : PointVector)),
      (extendZero 5 ((0 : ℝ) • a), (0 : ℕ → ℝ))) ∈ (p 0).1.2 0 := ⟨rfl, rfl⟩
  rw [h] at h0
  have h4 := congrFun (congrArg Prod.fst h0.2) 4
  simp [extendZero, a] at h4

end CobordismSingularities.SimpleData
