/-
The change between two complex frames of rank three with the first vector in common.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.BlockTransition
import Canon.Lemmas.Gauge.CheegerChernSimons.PeriodLattice

/-!
# The change between two frames with one vector in common

Two frames `(s, t₀, t₁)` and `(s, t₀', t₁')` of rank three with the same determinant differ by a map
`g` to `SL(3, ℂ)` with the first column `(1, 0, 0)`.  The integral of `Re trace (g⁻¹ dg)³` over a
cycle is twelve times the integral of the volume form of the three-sphere along the direction of the
last two entries of the second column, the coefficients of `t₀'` at `t₀` and `t₁`.

## Main results

* `ComparisonTheorems.FramingNumber.chainIntegral_realCubicForm_of_column`.
-/

open Gauge Manifold
open scoped ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

namespace ComparisonTheorems.FramingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The periods of a change of frame that keeps the first vector** are those of the three-sphere
along the direction of the last two entries of the second column. -/
theorem chainIntegral_realCubicForm_of_column
    (g : GaugeTransformation I M (specialLinearMker 3))
    (h : ∀ x i, g x i 0 = if i = 0 then 1 else 0) {z : SmoothSimplex I M 3 →₀ ℤ}
    (hz : chainBoundary 2 z = 0) :
    chainIntegral I (realCubicForm Complex.reCLM g) z =
      12 * chainIntegral I (pullback I 𝓘(ℝ, Fin 4 → ℝ)
        (fun x => sphereDirection ![g x 1 1, g x 2 1]) (coordForm RadialCone.sphereForm)) z := by
  obtain ⟨g', hg', hp⟩ := exists_cubicPeriod_eq_submatrix g h hz
  let a : GaugeTransformation I M (specialLinearMker 2) :=
    .ofDet (fun _ => !![0, 1; -1, 0]) contMDiff_const fun _ => by simp [Matrix.det_fin_two]
  refine (congrArg Complex.re hp).trans ?_
  show chainIntegral I (realCubicForm Complex.reCLM g') z = _
  rw [← realCubicForm_congr _ (maurerCartan_const_mulSL (a := a) (g := g') (b := a.mulSL g')
    (fun _ => rfl) fun _ => rfl), chainIntegral_realCubicForm_eq_direction _ hz]
  have h1 : ∀ x, -(a.mulSL g') x 1 0 = g x 1 1 := fun x => by
    simp [a, hg', Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : ∀ x, (a.mulSL g') x 0 0 = g x 2 1 := fun x => by
    simp [a, hg', Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h1, h2]

end ComparisonTheorems.FramingNumber
