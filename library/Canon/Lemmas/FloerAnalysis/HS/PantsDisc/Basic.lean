/-
First lemmas: the pants of a handleslide as a disc.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.RingTheory.Complex

/-!
# The pants of a handleslide as a disc: first lemmas
-/

noncomputable section

open Set Filter Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Multiplication by a complex number scales areas by its squared norm. -/
theorem det_of_forall_eq_mul {L : ℂ →L[ℝ] ℂ} {c : ℂ} (h : ∀ v, L v = v * c) :
    L.det = Complex.normSq c := by
  rw [ContinuousLinearMap.det, ← Algebra.norm_complex_apply, Algebra.norm_apply]
  congr 1
  ext v
  simp [h, mul_comm]

end FloerAnalysis.HS
