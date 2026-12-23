/-
The curvature of a connection on a bounding manifold through covariant derivatives of fields.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChartForm
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# The curvature through covariant derivatives

The curvature of a connection on the tangent bundle of a four-manifold with boundary is computed
in a chart.  For a smooth connection and smooth vector fields it is
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`.
-/

open Set Filter Manifold VectorField
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]

/-- The coordinates of a vector field in the chart at `c`, as a function of the coordinates. -/
def chartField (c : W) (V : (q : W) → TangentSpace boundingCorners q) :
    BoundingModel → BoundingModel :=
  mpullbackWithin 𝓘(ℝ, BoundingModel) boundingCorners (extChartAt boundingCorners c).symm V
    (range boundingCorners)

/-- The coordinates of a vector field at a point of the chart. -/
theorem chartField_extChartAt {c q : W} (hq : q ∈ (extChartAt boundingCorners c).source)
    (V : (q : W) → TangentSpace boundingCorners q) :
    chartField c V (extChartAt boundingCorners c q) =
      tangentCoordChange boundingCorners q c q (V q) := by
  have hq' : q ∈
      (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) c).source := by
    rwa [← extChartAt_source boundingCorners]
  have h1 : tangentCoordChange boundingCorners q c q =
      mfderiv boundingCorners 𝓘(ℝ, BoundingModel) (extChartAt boundingCorners c) q := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hq',
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq']
  have h2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := boundingCorners) hq
  have h3 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := boundingCorners) hq
  rw [chartField, mpullbackWithin_apply, h1, (extChartAt boundingCorners c).left_inv hq]
  exact congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L (V q))
    (ContinuousLinearMap.inverse_eq h2 h3)

/-- The coordinates of a vector field in the chart at `x`, at `x`. -/
theorem chartField_self (x : W) (V : (q : W) → TangentSpace boundingCorners q) :
    chartField x V (extChartAt boundingCorners x x) = V x :=
  (chartField_extChartAt (mem_extChartAt_source x) V).trans
    (tangentCoordChange_self (mem_extChartAt_source x))

/-- The Lie bracket of two vector fields in coordinates. -/
theorem mlieBracket_eq_chartField (X Y : (q : W) → TangentSpace boundingCorners q) (x : W) :
    mlieBracket boundingCorners X Y x =
      fderivWithin ℝ (chartField x Y) (range boundingCorners) (extChartAt boundingCorners x x)
        (X x) -
      fderivWithin ℝ (chartField x X) (range boundingCorners) (extChartAt boundingCorners x x)
        (Y x) := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self, preimage_univ,
    univ_inter]
  have h := ContinuousLinearMap.inverse_id (R := ℝ) (M := BoundingModel)
  refine (congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L _) h).trans ?_
  rw [← chartField_self x X, ← chartField_self x Y]
  rfl

/-- The coordinates of a smooth vector field are smooth. -/
theorem contDiffWithinAt_chartField {x : W} {V : (q : W) → TangentSpace boundingCorners q}
    (hV : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (V q)) x) :
    ContDiffWithinAt ℝ ∞ (chartField x V) (range boundingCorners)
      (extChartAt boundingCorners x x) := by
  have h1 := (Bundle.contMDiffAt_section x).1 hV
  have h2 : ContMDiffWithinAt 𝓘(ℝ, BoundingModel) 𝓘(ℝ, BoundingModel) ∞
      ((fun q => tangentCoordChange boundingCorners q x q (V q)) ∘
        (extChartAt boundingCorners x).symm) (range boundingCorners)
      (extChartAt boundingCorners x x) :=
    ContMDiffAt.comp_contMDiffWithinAt_of_eq h1 (contMDiffWithinAt_extChartAt_symm_range_self x)
      (extChartAt_to_inv x)
  refine h2.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := boundingCorners) x] with z hz
    have h := chartField_extChartAt ((extChartAt boundingCorners x).map_target hz) V
    rwa [(extChartAt boundingCorners x).right_inv hz] at h
  · have h := chartField_extChartAt (mem_extChartAt_source (I := boundingCorners) x) V
    rw [h, Function.comp_apply, extChartAt_to_inv x]

variable (cov : CovariantDerivative boundingCorners BoundingModel (fun x : W => TangentSpace
    boundingCorners x))

/-- **A covariant derivative in a chart** is `d + A`, for vector fields. -/
theorem tangentCoordChange_cov {c q : W} (hq : q ∈ (extChartAt boundingCorners c).source)
    {Z : (q : W) → TangentSpace boundingCorners q}
    (hZ : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (Z q)) q)
    (v : TangentSpace boundingCorners q) :
    tangentCoordChange boundingCorners q c q (cov Z q v) =
      fderivWithin ℝ (chartField c Z) (range boundingCorners) (extChartAt boundingCorners c q)
        (tangentCoordChange boundingCorners q c q v) +
      connectionForm cov c (extChartAt boundingCorners c q)
        (tangentCoordChange boundingCorners q c q v)
        (chartField c Z (extChartAt boundingCorners c q)) := by
  set f : W → BoundingModel := fun q' => tangentCoordChange boundingCorners q' c q' (Z q') with hf
  have hqb : q ∈ (trivializationAt BoundingModel (TangentSpace boundingCorners) c).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    rwa [← extChartAt_source boundingCorners]
  have hfd : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel) f q :=
    ((trivializationAt BoundingModel (TangentSpace boundingCorners) c).mdifferentiableAt_section_iff
      boundingCorners Z hqb).1 hZ
  have hs : ∀ᶠ q' in 𝓝 q, Z q' = tangentCoordChange boundingCorners c q' q' (f q') := by
    filter_upwards [extChartAt_source_mem_nhds' hq] with q' hq'
    exact ((tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source q', hq'⟩, mem_extChartAt_source q'⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source q'))).symm
  have hv : tangentCoordChange boundingCorners c q q
      (tangentCoordChange boundingCorners q c q v) = v :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hq⟩, mem_extChartAt_source q⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source q))
  have hfz : f ∘ (extChartAt boundingCorners c).symm =ᶠ[𝓝[range boundingCorners]
      (extChartAt boundingCorners c q)] chartField c Z := by
    filter_upwards [extChartAt_target_mem_nhdsWithin' (I := boundingCorners) hq] with z hz
    have h := chartField_extChartAt ((extChartAt boundingCorners c).map_target hz) Z
    rw [(extChartAt boundingCorners c).right_inv hz] at h
    exact h.symm
  have key := cov_apply_coordinates cov hq hfd hs hZ (tangentCoordChange boundingCorners q c q v)
  have hfq : f q = chartField c Z (extChartAt boundingCorners c q) :=
    (chartField_extChartAt hq Z).symm
  rwa [hv, hfz.fderivWithin_eq_of_mem (extChartAt_target_subset_range c
    ((extChartAt boundingCorners c).map_source hq)), hfq] at key

variable [T2Space W] {cov}

/-- **The curvature through covariant derivatives**:
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` for a smooth connection and vector fields smooth at
a point. -/
theorem chartCurvature_apply (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) {x : W}
    {X Y Z : (q : W) → TangentSpace boundingCorners q}
    (hX : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (X q)) x)
    (hY : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (Y q)) x)
    (hZ : ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
      (fun q => Bundle.TotalSpace.mk' BoundingModel q (Z q)) x) :
    (chartCurvature cov x (X x) (Y x) (Z x) : BoundingModel) =
      cov (fun q => cov Z q (Y q)) x (X x) - cov (fun q => cov Z q (X q)) x (Y x) -
        cov Z x (mlieBracket boundingCorners X Y x) := by
  set A := connectionForm cov x
  set R := range boundingCorners
  set z₀ := extChartAt boundingCorners x x
  have hz₀ : z₀ ∈ R := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hxs : x ∈ (extChartAt boundingCorners x).source := mem_extChartAt_source x
  have hA : ContDiffWithinAt ℝ ∞ A R z₀ :=
    (contDiffOn_connectionForm hcov x z₀ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)
  have hXc := contDiffWithinAt_chartField hX
  have hYc := contDiffWithinAt_chartField hY
  have hZc := contDiffWithinAt_chartField hZ
  have hDZ : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ (chartField x Z) R) R z₀ :=
    hZc.fderivWithin_right boundingCorners.uniqueDiffOn (by simp) hz₀
  let G : (BoundingModel → BoundingModel) → BoundingModel → BoundingModel := fun V z =>
    fderivWithin ℝ (chartField x Z) R z (V z) + A z (V z) (chartField x Z z)
  have hcd : ∀ {V : (q : W) → TangentSpace boundingCorners q},
      ContMDiffAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel)) ∞
        (fun q => Bundle.TotalSpace.mk' BoundingModel q (V q)) x →
      ∀ u : TangentSpace boundingCorners x,
      cov (fun q => cov Z q (V q)) x u = fderivWithin ℝ (G (chartField x V)) R z₀ u +
        A z₀ u (G (chartField x V) z₀) := by
    intro V hV u
    have hVc := contDiffWithinAt_chartField hV
    have hG : ContDiffWithinAt ℝ ∞ (G (chartField x V)) R z₀ :=
      (hDZ.clm_apply hVc).add ((hA.clm_apply hVc).clm_apply hZc)
    have hcoord : ∀ᶠ q in 𝓝 x, tangentCoordChange boundingCorners q x q (cov Z q (V q)) =
        G (chartField x V) (extChartAt boundingCorners x q) := by
      filter_upwards [extChartAt_source_mem_nhds (I := boundingCorners) x,
        (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hZ.of_le (by simp))] with q hq hZq
      rw [tangentCoordChange_cov cov hq (hZq.mdifferentiableAt (by simp))]
      simp only [G, chartField_extChartAt hq V]
      rfl
    have hsec : MDifferentiableAt boundingCorners (boundingCorners.prod 𝓘(ℝ, BoundingModel))
        (fun q => Bundle.TotalSpace.mk' BoundingModel q (cov Z q (V q))) x := by
      have h1 : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel) ∞
          (fun q => G (chartField x V) (extChartAt boundingCorners x q)) x :=
        contMDiffWithinAt_univ.1 (ContMDiffWithinAt.comp (t := R) x hG.contMDiffWithinAt
          (contMDiffAt_extChartAt (I := boundingCorners)).contMDiffWithinAt fun q _ =>
            mem_range_self
              (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) x q))
      refine ContMDiffAt.mdifferentiableAt (n := ∞) ((Bundle.contMDiffAt_section x).2 ?_) (by simp)
      exact h1.congr_of_eventuallyEq hcoord
    have hS : chartField x (fun q => cov Z q (V q)) =ᶠ[𝓝[R] z₀] G (chartField x V) := by
      have h1 : Tendsto (extChartAt boundingCorners x).symm (𝓝[R] z₀) (𝓝 x) := by
        have h := continuousAt_extChartAt_symm (I := boundingCorners) x
        rw [ContinuousAt, extChartAt_to_inv x] at h
        exact h.mono_left nhdsWithin_le_nhds
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := boundingCorners) x,
        h1.eventually hcoord] with z hz hz'
      have h2 := chartField_extChartAt ((extChartAt boundingCorners x).map_target hz)
        (fun q => cov Z q (V q))
      rw [(extChartAt boundingCorners x).right_inv hz] at h2 hz'
      exact h2.trans hz'
    have key := tangentCoordChange_cov cov hxs hsec u
    rw [hS.fderivWithin_eq_of_mem hz₀, hS.eq_of_nhdsWithin hz₀] at key
    have hid : ∀ v : BoundingModel, tangentCoordChange boundingCorners x x x v = v := fun v =>
      tangentCoordChange_self hxs
    exact (hid _).symm.trans (key.trans (by erw [hid]))
  have hu : UniqueDiffWithinAt ℝ R z₀ := boundingCorners.uniqueDiffOn _ hz₀
  have hD : ∀ {V : BoundingModel → BoundingModel}, ContDiffWithinAt ℝ ∞ V R z₀ →
      ∀ u : BoundingModel,
      fderivWithin ℝ (G V) R z₀ u =
        fderivWithin ℝ (fderivWithin ℝ (chartField x Z) R) R z₀ u (V z₀) +
          fderivWithin ℝ (chartField x Z) R z₀ (fderivWithin ℝ V R z₀ u) +
          (fderivWithin ℝ A R z₀ u (V z₀) (chartField x Z z₀) +
            A z₀ (fderivWithin ℝ V R z₀ u) (chartField x Z z₀) +
            A z₀ (V z₀) (fderivWithin ℝ (chartField x Z) R z₀ u)) := by
    intro V hV u
    have hVd := (hV.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hZd := (hZc.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hAd := (hA.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hDd := (hDZ.differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h := ((hDd.clm_apply hVd).add ((hAd.clm_apply hVd).clm_apply hZd)).fderivWithin hu
    refine (congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L u) h).trans ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  have hsymm := hZc.isSymmSndFDerivWithinAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    boundingCorners.uniqueDiffOn (boundingCorners.range_subset_closure_interior hz₀) hz₀
  have hbr : cov Z x (mlieBracket boundingCorners X Y x) =
      fderivWithin ℝ (chartField x Z) R z₀
          (fderivWithin ℝ (chartField x Y) R z₀ (chartField x X z₀) -
            fderivWithin ℝ (chartField x X) R z₀ (chartField x Y z₀)) +
        A z₀ (fderivWithin ℝ (chartField x Y) R z₀ (chartField x X z₀) -
          fderivWithin ℝ (chartField x X) R z₀ (chartField x Y z₀)) (chartField x Z z₀) := by
    have hid : ∀ v : BoundingModel, tangentCoordChange boundingCorners x x x v = v := fun v =>
      tangentCoordChange_self hxs
    have key := tangentCoordChange_cov cov hxs (hZ.mdifferentiableAt (by simp))
      (mlieBracket boundingCorners X Y x)
    have hb := mlieBracket_eq_chartField X Y x
    rw [← chartField_self x X, ← chartField_self x Y] at hb
    refine (hid _).symm.trans (key.trans ?_)
    erw [hid]
    rw [hb]
  have hcurv : ∀ a b c : BoundingModel, chartCurvature cov x a b c = fderivWithin ℝ A R z₀ a b c -
      fderivWithin ℝ A R z₀ b a c + (A z₀ a (A z₀ b c) - A z₀ b (A z₀ a c)) := fun a b c => by
    rw [chartCurvature_eq cov x (hA.differentiableWithinAt (by simp))]
    rfl
  have hfin : chartCurvature cov x (chartField x X z₀) (chartField x Y z₀) (chartField x Z z₀) =
      (fderivWithin ℝ (G (chartField x Y)) R z₀ (chartField x X z₀) +
        A z₀ (chartField x X z₀) (G (chartField x Y) z₀)) -
      (fderivWithin ℝ (G (chartField x X)) R z₀ (chartField x Y z₀) +
        A z₀ (chartField x Y z₀) (G (chartField x X) z₀)) -
      (fderivWithin ℝ (chartField x Z) R z₀
          (fderivWithin ℝ (chartField x Y) R z₀ (chartField x X z₀) -
            fderivWithin ℝ (chartField x X) R z₀ (chartField x Y z₀)) +
        A z₀ (fderivWithin ℝ (chartField x Y) R z₀ (chartField x X z₀) -
          fderivWithin ℝ (chartField x X) R z₀ (chartField x Y z₀)) (chartField x Z z₀)) := by
    rw [hcurv, hD hYc, hD hXc, hsymm (chartField x X z₀) (chartField x Y z₀)]
    simp only [G, map_add, map_sub, sub_apply]
    abel
  have hX0 : chartField x X z₀ = X x := chartField_self x X
  have hY0 : chartField x Y z₀ = Y x := chartField_self x Y
  have hZ0 : chartField x Z z₀ = Z x := chartField_self x Z
  rw [hcd hY, hcd hX, hbr, ← hX0, ← hY0, ← hZ0]
  exact hfin

end ComparisonTheorems.FramingNumber
