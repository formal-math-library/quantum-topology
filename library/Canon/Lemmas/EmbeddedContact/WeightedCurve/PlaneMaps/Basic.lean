/-
Definitions and first lemmas: holomorphic maps of the plane.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.CriticalPoints

/-!
# Holomorphic maps of the plane: definitions and first lemmas
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {U V : Set ℂ} {φ ψ : ℂ → ℝ × M}
  {x₀ : M} {a b z : ℂ}

/-- The map `φ` of the plane read in the chart at `x₀`. -/
def chartMap (x₀ : M) (φ : ℂ → ℝ × M) (z : ℂ) : ℝ × Space :=
  ((φ z).1, extChartAt (𝓡 3) x₀ (φ z).2)

theorem chartStructure_extChartAt {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (w : ℝ × Space) : chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  rw [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx]
  exact congrArg (fun v => lineChange x x₀ x (X x v))
    (DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source x) hx) w)

theorem chartStructure_chartStructure (hX : IsInvariantStructure X) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (w : ℝ × Space) :
    chartStructure X x₀ y (chartStructure X x₀ y w) = -w := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x = y :=
    ⟨_, (extChartAt (𝓡 3) x₀).map_target hy, (extChartAt (𝓡 3) x₀).right_inv hy⟩
  have h1 := DFunLike.congr_fun (lineChange_comp hx (mem_extChartAt_source x)) w
  change lineChange x x₀ x (lineChange x₀ x x w) = w at h1
  rw [← h1, chartStructure_extChartAt hx, chartStructure_extChartAt hx, hX.apply_apply, map_neg]

/-- The differential in a chart. -/
theorem fderiv_chartMap (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ z)
    (hz : (φ z).2 ∈ (extChartAt (𝓡 3) x₀).source) : fderiv ℝ (chartMap x₀ φ) z =
      (lineChange (φ z).2 x₀ (φ z).2).comp (curveDeriv (planeMap ∅ φ) z) := by
  have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (φ z').1) z ((planeMap ∅ φ).heightDeriv z) :=
    (mdifferentiableAt_fst.comp z hφ).hasMFDerivAt
  have hp : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (φ z').2) z ((planeMap ∅ φ).projDeriv z) :=
    (mdifferentiableAt_snd.comp z hφ).hasMFDerivAt
  rw [extChartAt_source] at hz
  have hx := hasMFDerivAt_extChartAt (I := 𝓡 3) hz
  rw [mfderiv_chartAt_eq_tangentCoordChange hz] at hx
  exact ((hasMFDerivAt_iff_hasFDerivAt.1 hf).prodMk
    (hasMFDerivAt_iff_hasFDerivAt.1 (hx.comp z hp))).fderiv

end EmbeddedContact
