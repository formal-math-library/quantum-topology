/-
Metrics of the 3-sphere with a knot: one with cone angle π along the knot, and the round one.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonFloer.BrokenProduct
import Canon.Lemmas.InstantonFloer.CubeExample.Orbifold

/-!
# Metrics of the 3-sphere with a knot

## Main definitions

* `ComplementaryLemmas.exampleKnot j`: a closed curve in the 3-sphere.
* `ComplementaryLemmas.knotMetric j`: a metric on its complement with cone angle `π` along the curve.
* `ComplementaryLemmas.roundForm`, `ComplementaryLemmas.roundMetric j`: the round metric, and its restriction to
  the complement.
-/

open Set
open Manifold (IsConeAnglePiMetric inducedForm dotForm)
open InstantonFloer InstantonFloer.CubeExample
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas

/-- The link `j` of the example in the 3-sphere. -/
def exampleKnot (j : ZMod 3) : Set S₃ := Knot.stereoInv '' exampleSet j

/-- The link is closed. -/
theorem isClosed_exampleKnot (j : ZMod 3) : IsClosed (exampleKnot j) :=
  ((Metric.isCompact_of_isClosed_isBounded (isClosed_exampleSet j) (isBounded_iff_forall_norm_le.2
    ⟨2, fun _ hx => norm_le_two_of_mem_exampleSet hx⟩)).image
      Knot.contMDiff_stereoInv.continuous).isClosed

/-- The link is not empty. -/
theorem nonempty_exampleKnot (j : ZMod 3) : (exampleKnot j).Nonempty :=
  (nonempty_exampleSet j).image _

/-- The metric `dt² + a` of the cylinder over the 3-sphere, for the metric `a` with cone angle `π`
along the link, has cone angle `π` along the cylinder over the link. -/
theorem isConeAnglePiMetric_lineForm_sphere (j : ZMod 3) :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (univ ×ˢ exampleKnot j)
      fun x : ℝ × S₃ => (lineForm (fun _ => 1) (sphereVertexForm j) x :) := by
  have e : (fun x : ℝ × S₃ => lineForm (fun _ => 1) (sphereVertexForm j) x) =
      cylinderForm (M := threeSphere) (sphereVertexForm j) :=
    funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      congrArg (· + (sphereVertexForm j x.2 v.2 w.2 : ℝ)) (one_mul (v.1 * w.1))
  exact e ▸ isConeAnglePiMetric_cylinderForm_sphere j

/-- The metric with cone angle `π` along the link, on the complement of the link. -/
def knotMetric (j : ZMod 3) : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E₃
    (fun y : offSlice (isClosed_exampleKnot j) => TangentSpace (𝓡 3) y) :=
  sliceMetric _ (isConeAnglePiMetric_sphereVertexForm j) subset_rfl

/-- The round metric of the 3-sphere. -/
def roundForm : ∀ y : S₃, TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ :=
  inducedForm (𝓡 3) ((↑) : S₃ → E₄) fun _ => dotForm E₄

/-- The round metric is a smooth metric, with no singular points. -/
theorem isConeAnglePiMetric_roundForm (k : ℕ) : IsConeAnglePiMetric k (𝓡 3) ∅ roundForm := by
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun y _ => (Manifold.contMDiffAt_inducedForm (contMDiff_coe_sphere y)
    contDiffAt_const).contMDiffWithinAt, fun y _ v w => ?_, fun y _ v hv => ?_,
    fun p hp => hp.2.elim⟩
  · exact real_inner_comm (sphereDiff y w) (sphereDiff y v)
  · exact real_inner_self_pos.2 (sphereDiff_ne_zero y hv)

/-- The round metric on the complement of the link. -/
def roundMetric (j : ZMod 3) : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E₃
    (fun y : offSlice (isClosed_exampleKnot j) => TangentSpace (𝓡 3) y) :=
  sliceMetric _ (isConeAnglePiMetric_roundForm 1) (empty_subset _)

end ComplementaryLemmas
