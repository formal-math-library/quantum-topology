/-
Integrals over configurations in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.Straighten
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightCoordinates

/-!
# Integrals in straight coordinates

A form on configurations that lives where a product of charts and straight coordinates are both
defined is absolutely integrable exactly when its coefficient in straight coordinates is, and then
its integral is the integral of that coefficient: only the coordinates of the boundary points
change, by diffeomorphisms of open sets.

* `BVBFV.straightCoefficient`: the coefficient, with its sign.
* `BVBFV.abs_straightSign`, `BVBFV.eventually_straightSign_eq`: the sign is `±1`, locally
  constant.
* `BVBFV.isConfigurationIntegrable_iff_straight`, `BVBFV.configurationIntegral_eq_straight`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {F : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

/-- A form that lives in one product of charts is integrable exactly when its coefficient there
is. -/
theorem isConfigurationIntegrable_iff_chart (hF : IsTopForm F) (c : Fin k → M) (e : Fin m → N)
    (hsupp : ∀ x y, ¬IsInCharts (n := n) c e x y → ∀ w, F x y w = 0) :
    IsConfigurationIntegrable oM oN F ↔
      IntegrableOn (chartCoefficient oM oN F c e) (configurationTarget c e) := by
  refine ⟨fun h => (configurationIntegral_eq_chart hF h c e hsupp).1,
    fun h => ⟨hF.isConfigurationForm, fun c' e' => ?_⟩⟩
  have hFw : IsTopForm fun x y w => (partitionWeight (n := n) (c', e') x y : ℂ) * F x y w :=
    fun x y => by
      obtain ⟨Ω, hΩ⟩ := hF x y
      exact ⟨(partitionWeight (n := n) (c', e') x y : ℂ) • Ω, fun w => by
        simp only [AlternatingMap.smul_apply, smul_eq_mul, hΩ]⟩
  rw [configurationIntegrand_eq_chartCoefficient (ce := (c', e'))]
  refine (setIntegral_chartCoefficient_change (c := c) (e := e) hFw fun x y hxy w => ?_).1.1 ?_
  · rcases not_and_or.1 hxy with h' | h'
    · simp [hsupp x y h' w]
    · simp [partitionWeight_eq_zero (ce := (c', e')) h']
  have hpw : chartCoefficient oM oN
      (fun x y w => (partitionWeight (n := n) (c', e') x y : ℂ) * F x y w) c e = fun u =>
      (partitionWeight (n := n) (c', e') (configurationBulkPoint c u)
        (configurationBoundaryPoint e u) : ℂ) * chartCoefficient oM oN F c e u :=
    funext fun u => by simp only [chartCoefficient]; ring
  rw [hpw]
  refine Integrable.bdd_mul (c := 1) h ?_ (Eventually.of_forall fun u => ?_)
  · refine (Complex.continuous_ofReal.comp_continuousOn ?_).aestronglyMeasurable
      measurableSet_target
    refine (continuousOn_finsetProd _ fun v _ => ?_).mul (continuousOn_finsetProd _ fun b _ => ?_)
    · exact (((Manifold.chartPartition (𝓡∂ (n + 1)) M).1
        (c' v)).contMDiff.continuous).comp_continuousOn
          ((continuousOn_configurationBulkPoint v).mono fun u hu => ⟨hu.1, hu.2.1⟩)
    · exact ((Manifold.chartPartition (𝓡 n) N).1 (e' b)).contMDiff.continuous.comp_continuousOn
        ((continuousOn_configurationBoundaryPoint b).mono fun u hu => ⟨hu.1, hu.2.1⟩)
  · rw [Complex.norm_real, Real.norm_eq_abs, partitionWeight, abs_mul, Finset.abs_prod,
      Finset.abs_prod]
    refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_ <;>
      refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_ <;>
      rw [abs_of_nonneg (SmoothPartitionOfUnity.nonneg _ _ _)] <;>
      exact SmoothPartitionOfUnity.le_one _ _ _

end Chart

variable {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

/-- The standard basis of the horizontal coordinates, numbered by the rank. -/
private def horizontalBasis (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)

private theorem horizontalBasis_apply (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    horizontalBasis n a = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
  simp [horizontalBasis]

/-- The boundary coordinates of one chart read in the chart of the boundary at `e`. -/
def boundaryTransition (P : PolarisedManifold n) (y e : P.N) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  extChartAt (𝓡 n) e ∘ boundaryParam P y

theorem contDiffAt_boundaryTransition {y e : P.N} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ boundaryCoordRange P y)
    (he : boundaryParam P y p ∈ (extChartAt (𝓡 n) e).source) :
    ContDiffAt ℝ ∞ (boundaryTransition P y e) p :=
  contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by rwa [extChartAt_source] at he)).comp p
      (contMDiffAt_boundaryParam hp))

/-- The differential of the boundary parametrisation, through the chart at `e`. -/
theorem mfderiv_boundaryParam_eq {y e : P.N} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ boundaryCoordRange P y)
    (he : boundaryParam P y p ∈ (extChartAt (𝓡 n) e).source) :
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P y) p) =
      (tangentCoordChange (𝓡 n) e (boundaryParam P y p) (boundaryParam P y p)).comp
        (fderiv ℝ (boundaryTransition P y e) p) := by
  have hsrc : ∀ᶠ q in 𝓝 p, boundaryParam P y q ∈ (extChartAt (𝓡 n) e).source :=
    (contMDiffAt_boundaryParam hp).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source e).mem_nhds he)
  exact (mfderiv_eq_of_eventuallyEq ((contDiffAt_boundaryTransition hp he).differentiableAt
    (by simp)) (hsrc.mono fun q hq => (extChartAt (𝓡 n) e).map_source hq)
    (hsrc.mono fun q hq => ((extChartAt (𝓡 n) e).left_inv hq).symm)).2

/-- The differential of the boundary parametrisation is invertible. -/
theorem det_mfderiv_boundaryParam_ne_zero {y : P.N} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ boundaryCoordRange P y) :
    LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P y) p).toLinearMap ≠ 0 := by
  have hy : P.incl (boundaryParam P y p) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := by
    rw [incl_boundaryParam hp]
    exact (extChartAt _ _).map_target hp
  have h := mfderiv_comp p ((contMDiffAt_boundaryCoord hy).mdifferentiableAt (by simp))
    ((contMDiffAt_boundaryParam hp).mdifferentiableAt (by simp))
  have hid : (boundaryCoord P y ∘ boundaryParam P y) =ᶠ[𝓝 p] id :=
    ((isOpen_boundaryCoordRange P y).eventually_mem hp).mono fun q hq =>
      boundaryCoord_boundaryParam hq
  rw [hid.mfderiv_eq, mfderiv_id] at h
  intro hdet
  have h' : (1 : ℝ) = LinearMap.det (boundaryFrame P y (boundaryParam P y p)).toLinearMap *
      LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P y) p).toLinearMap := by
    rw [← LinearMap.det_comp, ← LinearMap.det_id (M := EuclideanSpace ℝ (Fin n))]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      LinearMap.det L.toLinearMap) h
  rw [hdet, mul_zero] at h'
  exact one_ne_zero h'

/-- The differential of the change to the chart at `e` is invertible, and the signs of the two
frames differ by the sign of its determinant. -/
theorem frameSign_mfderiv_boundaryParam {y e : P.N} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ boundaryCoordRange P y)
    (he : boundaryParam P y p ∈ (extChartAt (𝓡 n) e).source) :
    (fderiv ℝ (boundaryTransition P y e) p).det ≠ 0 ∧
      Manifold.frameSign (P.boundaryOrientation.toFun (boundaryParam P y p)) (fun a =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P y) p
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
        SignType.sign (fderiv ℝ (boundaryTransition P y e) p).det *
          Manifold.frameSign (P.boundaryOrientation.toFun (boundaryParam P y p)) (fun a =>
            tangentCoordChange (𝓡 n) e (boundaryParam P y p) (boundaryParam P y p)
              (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) := by
  set β := boundaryParam P y p
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (tangentCoordChange (𝓡 n) e β β).toLinearMap with hTdef
  set A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P y) p).toLinearMap with hAdef
  have hA : LinearMap.det A ≠ 0 := det_mfderiv_boundaryParam_ne_zero hp
  have hT : LinearMap.det T ≠ 0 := Manifold.det_tangentCoordChange_ne_zero (𝓡 n) he
  have hAT : LinearMap.det A = LinearMap.det T * (fderiv ℝ (boundaryTransition P y e) p).det := by
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      LinearMap.det L.toLinearMap) (mfderiv_boundaryParam_eq hp he)).trans (LinearMap.det_comp _ _)
  have hB : (fderiv ℝ (boundaryTransition P y e) p).det ≠ 0 := right_ne_zero_of_mul (hAT ▸ hA)
  set o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := P.boundaryOrientation.toFun β with ho
  have hframe : ∀ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      LinearMap.det L ≠ 0 → Manifold.frameSign o (fun a =>
        L (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
          SignType.sign (LinearMap.det L) * Manifold.frameSign o (horizontalBasis n) :=
    fun L hL => (congrArg (Manifold.frameSign o) (funext fun a =>
      (congrArg L (horizontalBasis_apply a)).symm)).trans
        (Manifold.frameSign_comp_basis o (horizontalBasis n) L hL)
  have hscalar : (SignType.sign (LinearMap.det A) : ℝ) * Manifold.frameSign o (horizontalBasis n) =
      SignType.sign (fderiv ℝ (boundaryTransition P y e) p).det *
        (SignType.sign (LinearMap.det T) * Manifold.frameSign o (horizontalBasis n)) := by
    rw [hAT, sign_mul, SignType.coe_mul]
    ring
  exact ⟨hB, (hframe A hA).trans (hscalar.trans
    (congrArg (fun t : ℝ => _ * t) (hframe T hT).symm))⟩

/-- The sign of straight coordinates is `±1`. -/
theorem abs_straightSign (v : ConfigurationVector n k m) : |straightSign P x₀ y₀ v| = 1 := by
  rw [straightSign, abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun i _ => ?_)
    (Finset.prod_eq_one fun b _ => ?_)).trans (one_mul 1)
  · exact abs_frameSign _ _
  · exact abs_frameSign _ _

/-- The sign of straight coordinates is continuous. -/
theorem continuousOn_straightSign :
    ContinuousOn (straightSign P x₀ y₀) (straightRegion P x₀ y₀) := by
  refine (continuousOn_finsetProd _ fun i _ => ?_).mul (continuousOn_finsetProd _ fun b _ => ?_)
  · have hbulk : ContinuousOn (fun v : ConfigurationVector n k m => straightBulk P x₀ v i)
        (straightRegion P x₀ y₀) :=
      (continuousOn_extChartAt_symm (x₀ i)).comp
        ((continuous_apply i).comp continuous_fst).continuousOn fun v hv => hv.1 i
    have h := (continuousOn_frameSign_tangentCoordChange (𝓡∂ (n + 1)) P.orientation (x₀ i)
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp hbulk
      fun v hv => (extChartAt (𝓡∂ (n + 1)) (x₀ i)).map_target (hv.1 i)
    simpa [Function.comp_def] using h
  · have hfac : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) =>
        Manifold.frameSign (P.boundaryOrientation.toFun (boundaryParam P (y₀ b) p)) fun a =>
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P (y₀ b)) p
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1))
        (boundaryCoordRange P (y₀ b)) := by
      intro p hp
      set e := boundaryParam P (y₀ b) p
      have he : boundaryParam P (y₀ b) p ∈ (extChartAt (𝓡 n) e).source := mem_extChartAt_source e
      have hc := (contMDiffAt_boundaryParam hp).continuousAt
      have hev : ∀ᶠ q in 𝓝 p, q ∈ boundaryCoordRange P (y₀ b) ∧
          boundaryParam P (y₀ b) q ∈ (extChartAt (𝓡 n) e).source :=
        ((isOpen_boundaryCoordRange P (y₀ b)).eventually_mem hp).and
          (hc.preimage_mem_nhds ((isOpen_extChartAt_source e).mem_nhds he))
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.congr ?_ (hev.mono fun q hq =>
        (frameSign_mfderiv_boundaryParam hq.1 hq.2).2.symm)
      have hd : ContinuousAt (fun q => (fderiv ℝ (boundaryTransition P (y₀ b) e) q).det) p :=
        ContinuousLinearMap.continuous_det.continuousAt.comp
          (((contDiffAt_boundaryTransition hp he).fderiv_right (m := ∞) (by simp)).continuousAt)
      refine ((continuous_of_discreteTopology (f := fun s : SignType => (s : ℝ))).continuousAt.comp
        (ContinuousAt.comp (f := fun q => (fderiv ℝ (boundaryTransition P (y₀ b) e) q).det)
          (continuousAt_sign_of_ne_zero (frameSign_mfderiv_boundaryParam hp he).1) hd)).mul ?_
      have h := ((continuousOn_frameSign_tangentCoordChange (𝓡 n) P.boundaryOrientation e
        (horizontalBasis n)).continuousAt ((isOpen_extChartAt_source e).mem_nhds he)).comp hc
      simpa [Function.comp_def, horizontalBasis_apply] using h
    exact hfac.comp ((continuous_apply b).comp continuous_snd).continuousOn fun v hv => hv.2 b

/-- The sign of straight coordinates is locally constant. -/
theorem eventually_straightSign_eq {v : ConfigurationVector n k m}
    (hv : v ∈ straightRegion P x₀ y₀) :
    ∀ᶠ v' in 𝓝[straightRegion P x₀ y₀] v, straightSign P x₀ y₀ v' = straightSign P x₀ y₀ v := by
  filter_upwards [(continuousOn_straightSign v hv).eventually
    (Metric.ball_mem_nhds _ one_pos)] with v' hv'
  rw [Real.dist_eq] at hv'
  have hone := fun w => (abs_eq zero_le_one).1 (abs_straightSign (P := P) (x₀ := x₀) (y₀ := y₀) w)
  rcases hone v' with h' | h' <;> rcases hone v with h | h <;>
    rw [h', h] at hv' ⊢ <;> norm_num at hv'

variable (P x₀ y₀)

/-- The coefficient, with its sign, of a form in straight coordinates. -/
def straightCoefficient
    (F : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (v : ConfigurationVector n k m) : ℂ :=
  (straightSign P x₀ y₀ v : ℂ) *
    F (straightBulk P x₀ v) (straightBoundary P y₀ v)
      (straightTangent P x₀ y₀ v ∘ configurationBasis n k m)

/-- The coordinates in the product of charts from straight coordinates. -/
def straightTransition (v : ConfigurationVector n k m) : ConfigurationVector n k m :=
  (v.1, fun b => boundaryTransition P (y₀ b) (y₀ b) (v.2 b))

/-- The derivative of the change from straight coordinates to the product of charts. -/
def straightTransitionDeriv (v : ConfigurationVector n k m) :
    ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.pi fun b =>
    (fderiv ℝ (boundaryTransition P (y₀ b) (y₀ b)) (v.2 b)).comp (ContinuousLinearMap.proj b))

/-- The coordinates at which a boundary point is also in the chart of `M` at the centre. -/
def straightWindow : Set (ConfigurationVector n k m) :=
  {u | ∀ b, P.incl (configurationBoundaryPoint y₀ u b) ∈
    (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source}

variable {P x₀ y₀}

theorem hasFDerivAt_straightTransition {v : ConfigurationVector n k m}
    (hv : v ∈ straightTarget P x₀ y₀) :
    HasFDerivAt (straightTransition P y₀) (straightTransitionDeriv P y₀ v) v := by
  refine HasFDerivAt.prodMk hasFDerivAt_fst
    (HasFDerivAt.comp (f := fun w : ConfigurationVector n k m => w.2)
      (g := fun p b => boundaryTransition P (y₀ b) (y₀ b) (p b)) v
      (hasFDerivAt_pi.2 fun b => ?_) hasFDerivAt_snd)
  exact ((contDiffAt_boundaryTransition (hv.1.2 b) (hv.2.1 b)).differentiableAt
    (by simp)).hasFDerivAt.comp v.2 (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) b).hasFDerivAt

theorem straightTransition_mem {v : ConfigurationVector n k m} (hv : v ∈ straightTarget P x₀ y₀) :
    straightTransition P y₀ v ∈ configurationTarget (n := n) x₀ y₀ ∩ straightWindow P y₀ ∧
      configurationBulkPoint x₀ (straightTransition P y₀ v) = straightBulk P x₀ v ∧
      configurationBoundaryPoint y₀ (straightTransition P y₀ v) = straightBoundary P y₀ v := by
  have h2 : configurationBoundaryPoint y₀ (straightTransition P y₀ v) = straightBoundary P y₀ v :=
    funext fun b => (extChartAt (𝓡 n) (y₀ b)).left_inv (hv.2.1 b)
  refine ⟨⟨⟨hv.1.1, fun b => (extChartAt (𝓡 n) (y₀ b)).map_source (hv.2.1 b), hv.2.2.1,
    (congrArg Function.Injective h2).mpr hv.2.2.2⟩, fun b => ?_⟩, rfl, h2⟩
  rw [h2, straightBoundary, incl_boundaryParam (hv.1.2 b)]
  exact (extChartAt _ _).map_target (hv.1.2 b)

theorem injOn_straightTransition :
    InjOn (straightTransition P y₀) (straightTarget P x₀ y₀) := fun v hv v' hv' h => by
  refine Prod.ext (congrArg Prod.fst h :) (funext fun b => ?_)
  have hb := congrFun ((straightTransition_mem hv).2.2.symm.trans
    ((congrArg (configurationBoundaryPoint (N := P.N) y₀) h).trans
      (straightTransition_mem hv').2.2)) b
  rw [← boundaryCoord_boundaryParam (hv.1.2 b), ← boundaryCoord_boundaryParam (hv'.1.2 b)]
  exact congrArg (boundaryCoord P (y₀ b)) hb

theorem image_straightTransition :
    straightTransition P y₀ '' straightTarget P x₀ y₀ =
      configurationTarget (n := n) x₀ y₀ ∩ straightWindow P y₀ := by
  refine subset_antisymm (image_subset_iff.2 fun v hv => (straightTransition_mem hv).1) ?_
  rintro u ⟨hu, hw⟩
  set v : ConfigurationVector n k m :=
    (u.1, fun b => boundaryCoord P (y₀ b) (configurationBoundaryPoint y₀ u b)) with hvdef
  have hb : straightBoundary P y₀ v = configurationBoundaryPoint y₀ u :=
    funext fun b => boundaryParam_boundaryCoord (hw b)
  refine ⟨v, ⟨⟨hu.1, fun b => boundaryCoord_mem_range (hw b)⟩, fun b => ?_, hu.2.2.1, ?_⟩,
    Prod.ext rfl (funext fun b => ?_)⟩
  · rw [hb]
    exact (extChartAt (𝓡 n) (y₀ b)).map_target (hu.2.1 b)
  · rw [hb]
    exact hu.2.2.2
  · show extChartAt (𝓡 n) (y₀ b) (straightBoundary P y₀ v b) = u.2 b
    rw [hb]
    exact (extChartAt (𝓡 n) (y₀ b)).right_inv (hu.2.1 b)

/-- The coordinates of configurations of distinct points form a measurable set. -/
theorem measurableSet_straightTarget : MeasurableSet (straightTarget P x₀ y₀) := by
  have hreg : MeasurableSet (straightRegion P x₀ y₀) := by
    have h : straightRegion P x₀ y₀ =
        (univ.pi fun i => (extChartAt (𝓡∂ (n + 1)) (x₀ i)).target) ×ˢ
          univ.pi fun b => boundaryCoordRange P (y₀ b) := by
      ext v
      simp [straightRegion]
    rw [h]
    exact (MeasurableSet.univ_pi fun i => Manifold.measurableSet_extChartAt_target _ (x₀ i)).prod
      (MeasurableSet.univ_pi fun b => (isOpen_boundaryCoordRange P (y₀ b)).measurableSet)
  have hbulk : ∀ i, ContinuousOn (fun v => straightBulk P x₀ v i) (straightRegion P x₀ y₀) :=
    fun i => (continuousOn_extChartAt_symm (x₀ i)).comp
      ((continuous_apply i).comp continuous_fst).continuousOn fun v hv => hv.1 i
  have hbdry : ∀ b, ContinuousOn (fun v => straightBoundary P y₀ v b) (straightRegion P x₀ y₀) :=
    fun b v hv => (ContinuousAt.comp (x := v)
      (f := fun v : ConfigurationVector n k m => v.2 b)
      (contMDiffAt_boundaryParam (hv.2 b)).continuousAt
      ((continuous_apply b).comp continuous_snd).continuousAt).continuousWithinAt
  have h : straightTarget P x₀ y₀ =
      ({v | v ∈ straightRegion P x₀ y₀ ∧ Function.Injective (straightBulk P x₀ v)} ∩
        {v | v ∈ straightRegion P x₀ y₀ ∧ Function.Injective (straightBoundary P y₀ v)}) ∩
      (straightRegion P x₀ y₀ ∩ straightBoundary P y₀ ⁻¹'
        univ.pi fun b => (extChartAt (𝓡 n) (y₀ b)).source) := by
    ext v
    simp only [straightTarget, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_univ_pi]
    tauto
  rw [h]
  exact ((measurableSet_injective hreg _ hbulk).inter (measurableSet_injective hreg _ hbdry)).inter
    (measurableSet_inter_preimage hreg (continuousOn_pi.2 hbdry)
      (isOpen_set_pi finite_univ fun b _ => isOpen_extChartAt_source (y₀ b)))

variable {F : (Fin k → P.M) → (Fin m → P.N) →
  (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

/-- The coefficients in the two coordinates differ by the Jacobian. -/
theorem straightCoefficient_eq (hF : IsTopForm F) {v : ConfigurationVector n k m}
    (hv : v ∈ straightTarget P x₀ y₀) :
    straightCoefficient P x₀ y₀ F v = |(straightTransitionDeriv P y₀ v).det| •
      chartCoefficient P.orientation P.boundaryOrientation F x₀ y₀
        (straightTransition P y₀ v) := by
  obtain ⟨-, h1, h2⟩ := straightTransition_mem hv
  set D := straightTransitionDeriv P y₀ v with hD
  set u := straightTransition P y₀ v with hu
  obtain ⟨Ω, hΩ⟩ := hF (straightBulk P x₀ v) (straightBoundary P y₀ v)
  have hfac := fun b => frameSign_mfderiv_boundaryParam (hv.1.2 b) (hv.2.1 b)
  have hdet : D.det = ∏ b, (fderiv ℝ (boundaryTransition P (y₀ b) (y₀ b)) (v.2 b)).det := by
    rw [hD, straightTransitionDeriv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
      LinearMap.det_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]
    exact ContinuousLinearMap.det_pi _
  have hT : straightTangent P x₀ y₀ v = (chartTangent x₀ y₀ u).comp D := by
    refine ContinuousLinearMap.ext fun w => Prod.ext (funext fun i => rfl) (funext fun b => ?_)
    have he := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      L (w.2 b)) (mfderiv_boundaryParam_eq (hv.1.2 b) (hv.2.1 b))
    change (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P (y₀ b)) (v.2 b)) (w.2 b) =
      tangentCoordChange (𝓡 n) (y₀ b) (configurationBoundaryPoint y₀ u b)
        (configurationBoundaryPoint y₀ u b)
        (fderiv ℝ (boundaryTransition P (y₀ b) (y₀ b)) (v.2 b) (w.2 b))
    rw [h2]
    exact he
  have hframe : configurationFrame x₀ (configurationBulkPoint x₀ u) y₀
      (configurationBoundaryPoint y₀ u) =
        ⇑(chartTangent x₀ y₀ u) ∘ ⇑(configurationBasis n k m) := funext fun i =>
    (configurationFrame_eq_chartTangent x₀ y₀ u i).trans
      (congrArg (chartTangent x₀ y₀ u) (configurationBasis_apply i).symm)
  have hsign : straightSign P x₀ y₀ v = SignType.sign D.det *
      configurationSign P.orientation P.boundaryOrientation x₀ (configurationBulkPoint x₀ u) y₀
        (configurationBoundaryPoint y₀ u) := by
    rw [h1, h2]
    simp only [straightSign, configurationSign, straightBoundary]
    rw [Finset.prod_congr rfl fun b _ => (hfac b).2, Finset.prod_mul_distrib, hdet,
      ← signHom_apply, map_prod, ← SignType.castHom_apply (α := ℝ), map_prod]
    simp only [SignType.castHom_apply, signHom_apply]
    ring
  have hFv : F (straightBulk P x₀ v) (straightBoundary P y₀ v)
      (straightTangent P x₀ y₀ v ∘ configurationBasis n k m) =
      D.det • Ω (⇑(chartTangent x₀ y₀ u) ∘ ⇑(configurationBasis n k m)) := by
    rw [hΩ, hT]
    exact Manifold.alternatingMap_apply_comp_basis (configurationBasis n k m)
      (Ω.compLinearMap (chartTangent x₀ y₀ u).toLinearMap) D.toLinearMap
  rw [h1, h2] at hframe
  simp only [straightCoefficient, chartCoefficient, h1, h2]
  rw [hFv, hsign, hΩ, hframe, ← sign_mul_self, Complex.real_smul, Complex.real_smul]
  simp only [h1, h2]
  push_cast
  ring

private theorem isConfigurationIntegrable_straight_aux (hF : IsTopForm F)
    (hsupp : ∀ x y, ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) → ∀ w, F x y w = 0) :
    (IntegrableOn (chartCoefficient P.orientation P.boundaryOrientation F x₀ y₀)
        (configurationTarget x₀ y₀) ↔
      IntegrableOn (straightCoefficient P x₀ y₀ F) (straightTarget P x₀ y₀)) ∧
    ∫ u in configurationTarget x₀ y₀,
        chartCoefficient P.orientation P.boundaryOrientation F x₀ y₀ u =
      ∫ v in straightTarget P x₀ y₀, straightCoefficient P x₀ y₀ F v := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  have hzero : ∀ u ∈ configurationTarget (n := n) x₀ y₀ \
      (configurationTarget x₀ y₀ ∩ straightWindow P y₀),
      chartCoefficient P.orientation P.boundaryOrientation F x₀ y₀ u = 0 := by
    rintro u ⟨hu, hnu⟩
    rw [chartCoefficient, hsupp _ _ (fun h => hnu ⟨hu, h.2⟩), mul_zero]
  have hd : ∀ v ∈ straightTarget P x₀ y₀, HasFDerivWithinAt (straightTransition P y₀)
      (straightTransitionDeriv P y₀ v) (straightTarget P x₀ y₀) v := fun v hv =>
    (hasFDerivAt_straightTransition hv).hasFDerivWithinAt
  have heq : EqOn (fun v => |(straightTransitionDeriv P y₀ v).det| •
      chartCoefficient P.orientation P.boundaryOrientation F x₀ y₀ (straightTransition P y₀ v))
      (straightCoefficient P x₀ y₀ F) (straightTarget P x₀ y₀) := fun v hv =>
    (straightCoefficient_eq hF hv).symm
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_straightTarget hd injOn_straightTransition
    (chartCoefficient P.orientation P.boundaryOrientation F x₀ y₀)
  have hint := integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_straightTarget hd injOn_straightTransition
    (chartCoefficient P.orientation P.boundaryOrientation F x₀ y₀)
  rw [image_straightTransition] at hiff hint
  rw [integrableOn_congr_fun heq measurableSet_straightTarget] at hiff
  rw [setIntegral_congr_fun measurableSet_straightTarget heq] at hint
  refine ⟨⟨fun h => hiff.1 (h.mono_set inter_subset_left),
    fun h => (hiff.2 h).of_forall_sdiff_eq_zero measurableSet_target hzero⟩, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target inter_subset_left hzero]
  exact hint

/-- **Integrability in straight coordinates.** -/
theorem isConfigurationIntegrable_iff_straight (hF : IsTopForm F)
    (hsupp : ∀ x y, ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) → ∀ w, F x y w = 0) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation F ↔
      IntegrableOn (straightCoefficient P x₀ y₀ F) (straightTarget P x₀ y₀) :=
  (isConfigurationIntegrable_iff_chart hF x₀ y₀ fun x y h => hsupp x y fun h' => h h'.1).trans
    (isConfigurationIntegrable_straight_aux hF hsupp).1

/-- **The integral in straight coordinates.** -/
theorem configurationIntegral_eq_straight (hF : IsTopForm F)
    (hsupp : ∀ x y, ¬(IsInCharts (n := n) x₀ y₀ x y ∧ ∀ b, P.incl (y b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) → ∀ w, F x y w = 0)
    (hint : IsConfigurationIntegrable P.orientation P.boundaryOrientation F) :
    configurationIntegral P.orientation P.boundaryOrientation F =
      ∫ v in straightTarget P x₀ y₀, straightCoefficient P x₀ y₀ F v :=
  (configurationIntegral_eq_chart hF hint x₀ y₀ fun x y h => hsupp x y fun h' => h h'.1).2.trans
    (isConfigurationIntegrable_straight_aux hF hsupp).2

end BVBFV

end
