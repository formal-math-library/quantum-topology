/-
The Pontryagin form of a connection between two complex frames.
-/
import Canon.Lemmas.Bordism.P1.ComplexForm
import Canon.Lemmas.Bordism.P1.TwoFrameForm
import Canon.Lemmas.Manifold.Pontryagin.Coframe

/-!
# The Pontryagin form of a connection between two complex frames

Let `T` and `T'` be smooth complex coframes on a four-manifold, each invertible on an open set, and
let the connection `∇ + i B` be `(1 - l) T⁻¹ dT + l T'⁻¹ dT'`.  Where both are invertible its
Pontryagin form is `(l - l²) dl ∧ Re tr (a ∧ a ∧ a) / 4π²` for `a = g⁻¹ dg`, with the change of
frame `g = T' T⁻¹`; where `l` is zero or one it vanishes.

## Main definitions

* `BordismB.coframeEnd`: a complex coframe as an endomorphism of `ℂ⁴`.
* `BordismB.chartCoframe`: a coframe read in a chart.
* `BordismB.frameChange`: the change of frame.

## Main results

* `BordismB.complexPontryaginForm_two_frames`
* `BordismB.complexPontryaginForm_one_frame`
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

/-- A linear map from the model space to `ℂ⁴` as an endomorphism of `ℂ⁴`. -/
def coframeEnd : (BoundingModel →L[ℝ] (Fin 4 → ℂ)) →L[ℝ] ComplexEnd 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => matrixEnd 4 (Matrix.of fun i j => X (boundingBasis j) i)
      map_add' := fun X Y => by
        rw [← map_add]
        rfl
      map_smul' := fun r X => by
        rw [RingHom.id_apply, ← map_smul]
        rfl }

/-- The value of the endomorphism. -/
theorem coframeEnd_apply (X : BoundingModel →L[ℝ] (Fin 4 → ℂ)) :
    coframeEnd X = matrixEnd 4 (Matrix.of fun i j => X (boundingBasis j) i) := rfl

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]

/-- A complex coframe read in the chart at `c`, as a function of the coordinates. -/
def chartCoframe (T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)) (c : W) (y : BoundingModel) :
    ComplexEnd 4 :=
  coframeEnd ((T ((extChartAt boundingCorners c).symm y)).comp
    (tangentCoordChange boundingCorners c ((extChartAt boundingCorners c).symm y)
      ((extChartAt boundingCorners c).symm y)))

/-- The change of frame between two complex coframes. -/
def frameChange (T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)) (x : W) : ComplexEnd 4 :=
  coframeEnd (T' x) * Ring.inverse (coframeEnd (T x))

/-- The endomorphism of a coframe after a real change of coordinates. -/
theorem coframeEnd_comp (X : BoundingModel →L[ℝ] (Fin 4 → ℂ))
    (J : BoundingModel →L[ℝ] BoundingModel) :
    coframeEnd (X.comp J) = coframeEnd X * complexify J := by
  rw [coframeEnd_apply, coframeEnd_apply, complexifyMul_apply, one_smul, ← matrixEnd_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← boundingBasis.sum_repr (J (boundingBasis j))]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Pi.smul_apply, Matrix.of_apply, complexMatrix_apply, Complex.real_smul, mul_comm]

/-- The complexification of an invertible endomorphism is invertible. -/
theorem isUnit_complexify {J : BoundingModel →L[ℝ] BoundingModel} (h : IsUnit J) :
    IsUnit (complexify J) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨⟨complexify u, complexify ↑u⁻¹, by rw [← complexifyMul_mul, Units.mul_inv, complexify_one],
    by rw [← complexifyMul_mul, Units.inv_mul, complexify_one]⟩, rfl⟩

variable {T T' : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)} {x : W}

/-- At its point the chart reads the coframe itself. -/
theorem chartCoframe_self (T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)) (x : W) :
    chartCoframe T x (extChartAt boundingCorners x x) = coframeEnd (T x) := by
  rw [chartCoframe, (extChartAt boundingCorners x).left_inv (mem_extChartAt_source x)]
  exact congrArg coframeEnd (ContinuousLinearMap.ext fun v =>
    congrArg (T x) (tangentCoordChange_self (mem_extChartAt_source x)))

/-- A smooth coframe is smooth in coordinates. -/
theorem contDiffWithinAt_chartCoframe (hT : IsSmoothCoframeAt boundingCorners T x) :
    ContDiffWithinAt ℝ ∞ (chartCoframe T x) (range boundingCorners)
      (extChartAt boundingCorners x x) := by
  have hx := mem_extChartAt_source (I := boundingCorners) x
  refine coframeEnd.contDiff.comp_contDiffWithinAt (ContMDiffAt.comp_contMDiffWithinAt
    (extChartAt boundingCorners x x) (g := fun y => (T y).comp (tangentCoordChange boundingCorners
      x y y)) ?_ (contMDiffWithinAt_extChartAt_symm_range x
        ((extChartAt boundingCorners x).map_source hx))).contDiffWithinAt
  rwa [(extChartAt boundingCorners x).left_inv hx]

/-- The change of frame in coordinates. -/
theorem chartCoframe_mul_inverse {y : BoundingModel}
    (hy : y ∈ (extChartAt boundingCorners x).target) (hu : IsUnit (chartCoframe T x y)) :
    chartCoframe T' x y * Ring.inverse (chartCoframe T x y) =
      frameChange T T' ((extChartAt boundingCorners x).symm y) := by
  set q := (extChartAt boundingCorners x).symm y
  obtain ⟨e, he, -⟩ := exists_coordChange_equiv (I := boundingCorners)
    ((extChartAt boundingCorners x).map_target hy)
  have hJ : IsUnit (tangentCoordChange boundingCorners x q q) :=
    he ▸ ContinuousLinearMap.isUnit_iff_bijective.2 e.bijective
  obtain ⟨a, ha⟩ := isUnit_complexify hJ
  have ht : ∀ T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ), chartCoframe T x y =
      coframeEnd (T q) * a := fun T => by rw [ha, ← coframeEnd_comp, chartCoframe]
  obtain ⟨b, hb⟩ := hu
  have hb' : coframeEnd (T q) = ↑(b * a⁻¹) := by
    rw [Units.val_mul, hb, ht, Units.mul_inv_cancel_right]
  rw [frameChange, hb', ← hb, ht, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, inv_inv,
    Units.val_mul, mul_assoc]

omit [IsManifold boundingCorners ∞ W] in
/-- The inverse of a smooth function with invertible values is smooth. -/
theorem contMDiffAt_ringInverse {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {f : W → R} (hf : ContMDiffAt boundingCorners 𝓘(ℝ, R) ∞ f x) (hu : IsUnit (f x)) :
    ContMDiffAt boundingCorners 𝓘(ℝ, R) ∞ (fun q => Ring.inverse (f q)) x := by
  obtain ⟨u, hu⟩ := hu
  exact (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (f x)).comp_contMDiffAt hf

/-- The change of frame is smooth. -/
theorem contMDiffAt_frameChange (hT : IsSmoothCoframeAt boundingCorners T x)
    (hu : IsUnit (coframeEnd (T x))) (hT' : IsSmoothCoframeAt boundingCorners T' x) :
    ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞ (frameChange T T') x := by
  have hc : ∀ {T : W → BoundingModel →L[ℝ] (Fin 4 → ℂ)}, IsSmoothCoframeAt boundingCorners T x →
      ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞
        (fun q => coframeEnd ((T q).comp (tangentCoordChange boundingCorners x q q))) x :=
    fun h => coframeEnd.contDiff.comp_contMDiffAt h
  have hx : IsUnit (coframeEnd ((T x).comp (tangentCoordChange boundingCorners x x x))) := by
    rw [← chartCoframe_self T x, chartCoframe, (extChartAt boundingCorners x).left_inv
      (mem_extChartAt_source x)] at hu
    exact hu
  refine ((hc hT').clm_comp (contMDiffAt_ringInverse (hc hT) hx)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) x,
    (hc hT).continuousAt.eventually (Units.isOpen.mem_nhds hx)] with q hq hqu
  have h := chartCoframe_mul_inverse (T := T) (T' := T')
    ((extChartAt boundingCorners x).map_source hq) (by
      rw [chartCoframe, (extChartAt boundingCorners x).left_inv hq]
      exact hqu)
  rw [chartCoframe, chartCoframe, (extChartAt boundingCorners x).left_inv hq] at h
  exact h.symm

variable {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}
  {B : (x : W) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}
  (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)

variable (T T') in
/-- The form `g⁻¹ dg` of the change of frame `g`. -/
def changeForm (x : W) : TangentSpace boundingCorners x →L[ℝ] ComplexEnd 4 :=
  (ContinuousLinearMap.compL ℝ (Fin 4 → ℂ) (Fin 4 → ℂ) (Fin 4 → ℂ)
    (Ring.inverse (frameChange T T' x))).comp
    (show BoundingModel →L[ℝ] ComplexEnd 4 from mvfderiv boundingCorners (frameChange T T') x)

variable [T2Space W]

include hcov hB

/-- The form of the connection is differentiable in coordinates. -/
theorem differentiableWithinAt_complexForm (x : W) :
    DifferentiableWithinAt ℝ (complexForm cov B x) (range boundingCorners)
      (extChartAt boundingCorners x x) :=
  (hasFDerivWithinAt_complex complexify (complexifyMul Complex.I)
    (differentiableWithinAt_connectionForm hcov (mem_extChartAt_source x))
    (differentiableWithinAt_bilinearForm hcov hB (mem_extChartAt_source x))).differentiableWithinAt

/-- **The Pontryagin form vanishes for the connection of one complex frame.** -/
theorem complexPontryaginForm_one_frame (hT : IsSmoothCoframeAt boundingCorners T x)
    (hu : IsUnit (coframeEnd (T x)))
    (hform : ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x), ∀ w,
      complexForm cov B x y w = frameForm (chartCoframe T x) (range boundingCorners) y w) :
    complexPontryaginForm cov B x = 0 := by
  have hz := extChartAt_target_subset_range x (mem_extChartAt_target (I := boundingCorners) x)
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (complexPontryaginForm_apply hcov hB x v).trans ?_
  rw [pontryaginDensity_one_frame boundingCorners.uniqueDiffOn hz
    (boundingCorners.range_subset_closure_interior hz)
    ((contDiffWithinAt_chartCoframe hT).of_le (WithTop.coe_le_coe.2 le_top))
    (by rwa [chartCoframe_self]) (differentiableWithinAt_complexForm hcov hB x) hform
    reTrace_mul_comm v, mul_zero]
  rfl

/-- **The Pontryagin form of a connection between two complex frames.** -/
theorem complexPontryaginForm_two_frames (hT : IsSmoothCoframeAt boundingCorners T x)
    (hu : IsUnit (coframeEnd (T x))) (hT' : IsSmoothCoframeAt boundingCorners T' x)
    (hu' : IsUnit (coframeEnd (T' x))) {l : W → ℝ} (hl : MDifferentiableAt boundingCorners 𝓘(ℝ) l x)
    (hform : ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners x x), ∀ w,
      complexForm cov B x y w =
        (1 - l ((extChartAt boundingCorners x).symm y)) •
            frameForm (chartCoframe T x) (range boundingCorners) y w +
          l ((extChartAt boundingCorners x).symm y) •
            frameForm (chartCoframe T' x) (range boundingCorners) y w)
    (v : Fin 4 → TangentSpace boundingCorners x) :
    complexPontryaginForm cov B x v =
      1 / (4 * Real.pi ^ 2) * (l x - l x ^ 2) *
        altSum fun σ => mvfderiv boundingCorners l x (v (σ 0)) *
          reTrace 4 (changeForm T T' x (v (σ 1)) * changeForm T T' x (v (σ 2)) *
            changeForm T T' x (v (σ 3))) := by
  have hxs := mem_extChartAt_source (I := boundingCorners) x
  have hz := extChartAt_target_subset_range x (mem_extChartAt_target (I := boundingCorners) x)
  have ht := (contDiffWithinAt_chartCoframe hT).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  have ht' := (contDiffWithinAt_chartCoframe hT').of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  have hu2 : IsUnit (chartCoframe T x (extChartAt boundingCorners x x)) := by
    rwa [chartCoframe_self]
  have hu2' : IsUnit (chartCoframe T' x (extChartAt boundingCorners x x)) := by
    rwa [chartCoframe_self]
  refine (complexPontryaginForm_apply hcov hB x v).trans ?_
  refine (congrArg _ (pontryaginDensity_two_frames boundingCorners.uniqueDiffOn hz
    (boundingCorners.range_subset_closure_interior hz) ht hu2 ht' hu2'
    (k := l ∘ (extChartAt boundingCorners x).symm)
    (differentiableWithinAt_comp_extChartAt_symm hl)
    (differentiableWithinAt_complexForm hcov hB x) hform reTrace_mul_comm v)).trans ?_
  have hterm : ∀ w, fderivWithin ℝ (l ∘ (extChartAt boundingCorners x).symm)
      (range boundingCorners) (extChartAt boundingCorners x x) w = mvfderiv boundingCorners l x w :=
    fun w => (mfderiv_apply_eq_fderivWithin hl w).symm
  have hg : (fun y => chartCoframe T' x y * Ring.inverse (chartCoframe T x y))
      =ᶠ[𝓝[range boundingCorners] (extChartAt boundingCorners x x)]
        frameChange T T' ∘ (extChartAt boundingCorners x).symm := by
    filter_upwards [eventually_frame hz ht hu2, extChartAt_target_mem_nhdsWithin x] with y hy hyt
    exact chartCoframe_mul_inverse hyt hy.2
  have hform' : ∀ w, frameForm (fun y => chartCoframe T' x y * Ring.inverse (chartCoframe T x y))
      (range boundingCorners) (extChartAt boundingCorners x x) w = changeForm T T' x w := by
    intro w
    have h1 := hg.eq_of_nhdsWithin hz
    rw [Function.comp_apply, (extChartAt boundingCorners x).left_inv hxs] at h1
    exact congrArg₂ (fun a b : ComplexEnd 4 => Ring.inverse a * b) h1
      ((DFunLike.congr_fun (hg.fderivWithin_eq_of_mem hz) w).trans (mfderiv_apply_eq_fderivWithin
        ((contMDiffAt_frameChange hT hu hT').mdifferentiableAt (by simp)) w).symm)
  have hsum : (altSum fun σ => fderivWithin ℝ (l ∘ (extChartAt boundingCorners x).symm)
      (range boundingCorners) (extChartAt boundingCorners x x) (v (σ 0)) * reTrace 4
        (frameForm (fun y => chartCoframe T' x y * Ring.inverse (chartCoframe T x y))
            (range boundingCorners) (extChartAt boundingCorners x x) (v (σ 1)) *
          frameForm (fun y => chartCoframe T' x y * Ring.inverse (chartCoframe T x y))
            (range boundingCorners) (extChartAt boundingCorners x x) (v (σ 2)) *
          frameForm (fun y => chartCoframe T' x y * Ring.inverse (chartCoframe T x y))
            (range boundingCorners) (extChartAt boundingCorners x x) (v (σ 3)))) =
      altSum fun σ => mvfderiv boundingCorners l x (v (σ 0)) *
        reTrace 4 (changeForm T T' x (v (σ 1)) * changeForm T T' x (v (σ 2)) *
          changeForm T T' x (v (σ 3))) :=
    congrArg altSum (funext fun σ => congrArg₂ (· * ·) (hterm _) (congrArg (reTrace 4)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hform' _) (hform' _)) (hform' _))))
  rw [Function.comp_apply, (extChartAt boundingCorners x).left_inv hxs]
  refine (congrArg (fun s => -(1 / (32 * Real.pi ^ 2)) * (8 * (l x ^ 2 - l x) * s)) hsum).trans ?_
  ring

end BordismB

end
