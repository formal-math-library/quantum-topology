/-
Orientation of composites with charts; discs with holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation

/-!
# Maps of the plane followed by charts

## Main results

* `BordismPresentation.preservesOrientationAt_comp_iff`: the sign of a composite with a chart.
* `BordismPresentation.isCompact_holedDisc`: a closed disc with holes is compact.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Set Module Filter

noncomputable section

namespace BordismPresentation

/-! ### Charts of a surface -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- After an orientation-preserving chart a map of the plane preserves orientation exactly when
its local degree is one. -/
theorem preservesOrientationAt_comp_iff {φ : ℂ → S} {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hφ : Surface.PreservesOrientationAt o φ (f z)) (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : InjOn f U) (hz : z ∈ U) :
    Surface.PreservesOrientationAt o (φ ∘ f) z ↔ IsOrientationPreservingAt f z := by
  refine ⟨fun h => ?_, hφ.comp_right⟩
  rcases Complex.isOrientationPreservingAt_or_conj hU hc hi hz with h' | h'
  · exact h'
  · refine absurd ?_ (not_preservesOrientationAt_conj h)
    have e : f (conj (conj z)) = f z := by rw [Complex.conj_conj]
    refine Surface.PreservesOrientationAt.comp_right (g := fun w => f (conj w)) (e ▸ hφ)
      ((h'.conj Complex.conjCLE).congr (Eventually.of_forall fun w => ?_))
    simp [Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm]

/-! ### Discs with holes -/

open Surface

/-- A closed disc with holes is compact. -/
theorem isCompact_holedDisc (R : ℝ) (a : Finset ℂ) : IsCompact (Planar.holedDisc R a) :=
  (isCompact_closedBall 0 R).diff (isOpen_biUnion fun _ _ => isOpen_ball)

end BordismPresentation
