/-
Intervals of both orientations with spaces of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.Manifold.OrientedBoundaryReverse
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# Intervals of both orientations

* `FieldTheoryResults.BVBFV.BulkFaceExample.exists_chartSign_eq`: at interior points of manifolds with
  residual fields there are charts of both signs.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.BulkFaceExample

open _root_.BVBFV _root_.BVBFV.IntervalModel

/-- Every polarised manifold has a space of residual fields with gauge-fixing data. -/
theorem nonempty_residualSpace {n : ℕ} (P : PolarisedManifold n) : Nonempty (ResidualSpace P) := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨r, eA, eB, h⟩ := P.exists_dualBases gf.classA_repA gf.classB_repB
  exact ⟨ResidualSpace.ofBases (gf := gf) ⟨r, eA, eB, h⟩⟩

/-- The interval with the opposite orientation. -/
def reversed : PolarisedManifold 0 where
  __ := interval ∅
  orientation := -(interval ∅).orientation
  boundaryOrientation := -(interval ∅).boundaryOrientation
  isBoundary := (interval ∅).isBoundary.reverse

/-- **Charts of both signs** at interior points of manifolds with residual fields. -/
theorem exists_chartSign_eq {r : ℝ} (hr : r = 1 ∨ r = -1) :
    ∃ (P : PolarisedManifold 0) (_ : ResidualSpace P) (x : P.M),
      (𝓡∂ (0 + 1)).IsInteriorPoint x ∧ chartSign P x = r := by
  let x : (interval ∅).M := (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
  have hx : (𝓡∂ (0 + 1)).IsInteriorPoint x :=
    Icc_isInteriorPoint_interior ⟨by norm_num, by norm_num⟩
  have h1 : chartSign (interval ∅) x = 1 := IntervalPropagator.chartSign_eq_one hx
  rcases hr with rfl | rfl
  · exact ⟨_, (nonempty_residualSpace (interval ∅)).some, x, hx, h1⟩
  · refine ⟨_, (nonempty_residualSpace reversed).some, x, hx, Eq.trans ?_ (congrArg Neg.neg h1)⟩
    let b := (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0 + 1)).symm)
    have hb : (fun i => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (0 + 1)))) = ⇑b := by
      funext i
      simp [b]
    exact ((congrArg _ hb).trans (Manifold.frameSign_neg_basis _ b)).trans
      (congrArg (fun v => -Manifold.frameSign ((interval ∅).orientation.toFun x) v) hb.symm)

end FieldTheoryResults.BVBFV.BulkFaceExample
