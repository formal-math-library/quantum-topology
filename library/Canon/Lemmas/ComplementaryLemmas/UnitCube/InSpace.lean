import Canon.Lemmas.ComplementaryLemmas.UnitCube.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The unit cube in Euclidean space

The inclusion of the cube `[0,1]^k` in `ℝᵐ × ℝᵏ` is a smooth embedding, and at each point of the
cube the differential of any set of coordinates is onto.

## Main results

* `ComplementaryLemmas.UnitCube.isSmoothEmbedding_inSpace`: the inclusion is a smooth embedding.
* `ComplementaryLemmas.UnitCube.surjective_mfderiv_coord`: the coordinates are independent.
-/

open Set Topology Manifold
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- A translation is a chart of the smooth structure of a vector space. -/
theorem addRight_mem_maximalAtlas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact contMDiffOn_iff_contDiffOn.2 (contDiff_id.add contDiff_const).contDiffOn
  · exact contMDiffOn_iff_contDiffOn.2 (contDiff_id.add contDiff_const).contDiffOn

namespace UnitCube

variable {k : ℕ}

/-- The inclusion of the cube `[0,1]^k` in `ℝᵐ × ℝᵏ`. -/
def inSpace (m : ℕ) (x : UnitCube k) : EuclideanSpace ℝ (Fin m) × (Fin k → ℝ) := (0, x.coord)

/-- The coordinates of the cube up to signs: the sign is `-1` where the coordinate is counted from
the end `1`. -/
def signs (s : Fin k → Bool) : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
  (EuclideanSpace.equiv (Fin k) ℝ).trans
    (ContinuousLinearEquiv.piCongrRight fun i =>
      if s i then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ)

/-- A coordinate counted from an end is the coordinate up to a sign and a constant. -/
theorem flip_eq_signs (s : Fin k → Bool) (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    flip (s i) (u i) = signs s u i + if s i then 1 else 0 := by
  show _ = (if s i then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ) (u i) + _
  cases s i
  · simp [flip]
  · simp [flip, sub_eq_neg_add]

/-- The inclusion of the cube in Euclidean space is a smooth embedding. -/
theorem isSmoothEmbedding_inSpace (k m : ℕ) :
    IsSmoothEmbedding (modelWithCornersEuclideanQuadrant k)
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Fin k → ℝ)) ∞ (inSpace (k := k) m) := by
  have hc : Continuous (inSpace (k := k) m) :=
    continuous_const.prodMk (continuous_pi fun i => continuous_coord i)
  refine ⟨⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, fun x => ?_⟩,
    (hc.isClosedEmbedding fun x y h => ext_coord fun i =>
      congrFun (congrArg Prod.snd h) i).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr (signs x.vertex)))
    (chartAt _ x)
    (Homeomorph.addRight (0, fun i => -if x.vertex i then (1 : ℝ) else 0)).toOpenPartialHomeomorph
    (mem_chart_source _ x) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _)
    (addRight_mem_maximalAtlas _) (fun _ _ => mem_univ _) ?_
  intro u hu
  rw [OpenPartialHomeomorph.extend_target_eq_image_source] at hu
  obtain ⟨y, hy, rfl⟩ := hu
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hy]
  refine Prod.ext (add_zero _) (funext fun i => ?_)
  show y.coord i + -(if x.vertex i then (1 : ℝ) else 0) =
    signs x.vertex (vertexChart x.vertex y).1 i
  rw [← flip_flip (x.vertex i) (y.coord i), ← vertexChart_apply, flip_eq_signs]
  ring

/-- At each point of the cube the differential of any set of coordinates is onto. -/
theorem surjective_mfderiv_coord (P : Fin k → Prop) [DecidablePred P] (x : UnitCube k) :
    Function.Surjective (mfderiv (modelWithCornersEuclideanQuadrant k) 𝓘(ℝ, {j // P j} → ℝ)
      (fun (y : UnitCube k) (j : {j // P j}) => y.coord j) x) := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ({j // P j} → ℝ) :=
    (ContinuousLinearMap.pi fun j : {j // P j} => ContinuousLinearMap.proj (j : Fin k)).comp
      (signs x.vertex : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ))
  have h : HasMFDerivAt (modelWithCornersEuclideanQuadrant k) 𝓘(ℝ, {j // P j} → ℝ)
      (fun (y : UnitCube k) (j : {j // P j}) => y.coord j) x L := by
    refine ⟨(continuous_pi fun j => continuous_coord _).continuousAt, ?_⟩
    have hL : HasFDerivWithinAt (fun u : EuclideanSpace ℝ (Fin k) =>
        L u + fun j : {j // P j} => if x.vertex j then (1 : ℝ) else 0) L
        (range (modelWithCornersEuclideanQuadrant k))
        (extChartAt (modelWithCornersEuclideanQuadrant k) x x) :=
      (L.hasFDerivAt.add_const _).hasFDerivWithinAt
    have key : ∀ y ∈ (chartAt (EuclideanQuadrant k) x).source, ∀ j : {j // P j},
        y.coord j = L (extChartAt (modelWithCornersEuclideanQuadrant k) x y) j +
          if x.vertex j then (1 : ℝ) else 0 := fun y hy j => by
      refine Eq.trans ?_ (flip_eq_signs x.vertex (vertexChart x.vertex y).1 j)
      rw [vertexChart_apply, flip_flip]
    refine hL.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := modelWithCornersEuclideanQuadrant k) x]
        with u hu
      have hy := (extChartAt (modelWithCornersEuclideanQuadrant k) x).map_target hu
      rw [extChartAt_source] at hy
      refine funext fun j => (key _ hy j).trans ?_
      rw [(extChartAt (modelWithCornersEuclideanQuadrant k) x).right_inv hu]
      rfl
    · refine funext fun j => ?_
      show ((extChartAt (modelWithCornersEuclideanQuadrant k) x).symm
        (extChartAt (modelWithCornersEuclideanQuadrant k) x x)).coord j = _
      rw [extChartAt_to_inv]
      exact key x (mem_chart_source _ x) j
  rw [h.mfderiv]
  intro w
  refine ⟨(signs x.vertex).symm fun i => if h : P i then w ⟨i, h⟩ else 0, funext fun j => ?_⟩
  show signs x.vertex ((signs x.vertex).symm _) j = w j
  rw [ContinuousLinearEquiv.apply_symm_apply, dif_pos j.2]

end UnitCube

end ComplementaryLemmas
