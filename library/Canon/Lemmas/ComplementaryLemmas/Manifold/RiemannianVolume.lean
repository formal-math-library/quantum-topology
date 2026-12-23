/-
The volume measure of a Riemannian metric on an oriented manifold is the density of a volume form.
-/
import Canon.Geometry.Manifold.ChernSimons.Volume
import Canon.Lemmas.Manifold.DifferentialOperator.VolumePositive
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Riemannian.ConstantCurvature
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The volume form of an oriented Riemannian manifold

* `ComplementaryLemmas.exists_manifoldOrientation_of_injective_mfderiv`: a map of an `n`-manifold to `ℝⁿ`
  with injective derivatives gives the manifold the orientation for which it preserves
  orientations.
* `ComplementaryLemmas.exists_orientedVolume_eq_volumeMeasure`: on an oriented Riemannian manifold the
  volume measure is the density of a continuous volume form, `√(det g_ij)` on positive frames.
* `ComplementaryLemmas.hasConstantCurvature_zero_of_pullback`: the metric that a map to `ℝⁿ` pulls back
  from the inner product is flat.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

open Riemannian AdmitsCompleteMetricWithCurvatureIn

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The sign of a non-zero real number. -/
theorem exists_unit_mul_pos {a : ℝ} (ha : a ≠ 0) : ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) * a := by
  rcases ha.lt_or_gt with h | h
  · exact ⟨-1, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- The determinant of a change of charts. -/
theorem det_chartChange_mul {x y z w : M} (h : w ∈ (extChartAt (𝓡 n) x).source)
    (h' : w ∈ (extChartAt (𝓡 n) y).source) (h'' : w ∈ (extChartAt (𝓡 n) z).source) :
    (tangentCoordChange (𝓡 n) y z w).det * (tangentCoordChange (𝓡 n) x y w).det =
      (tangentCoordChange (𝓡 n) x z w).det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← LinearMap.det_comp]
  congr 1
  ext1 v
  exact tangentCoordChange_comp ⟨⟨h, h'⟩, h''⟩

/-- The change from a chart to itself has determinant one. -/
theorem det_chartChange_self {x w : M} (h : w ∈ (extChartAt (𝓡 n) x).source) :
    (tangentCoordChange (𝓡 n) x x w).det = 1 := by
  have : tangentCoordChange (𝓡 n) x x w = ContinuousLinearMap.id ℝ _ := by
    ext1 v
    exact tangentCoordChange_self h
  rw [this]
  exact LinearMap.det_id

/-- The derivative of the inverse of the preferred chart at `x` is the change to the preferred chart
at the point itself. -/
theorem mfderiv_symm_chartAt {x : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target) :
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x).symm y :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      tangentCoordChange (𝓡 n) x ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y)
        ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y) := by
  rw [(mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) hy).mfderiv, tangentCoordChange_def]
  have : extChartAt (𝓡 n) x ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y) = y :=
    (chartAt (EuclideanSpace ℝ (Fin n)) x).right_inv hy
  rw [this]
  rfl

/-- A map to `ℝⁿ` with injective derivatives orients the manifold: the orientation for which the map
preserves orientations. -/
theorem exists_manifoldOrientation_of_injective_mfderiv {F : M → EuclideanSpace ℝ (Fin n)}
    (hF : ContMDiff (𝓡 n) (𝓡 n) ∞ F)
    (h : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) F x)) :
    ∃ o : HQFT.ManifoldOrientation (𝓡 n) M, ∀ x, 0 < ((o.sign x : ℤ) : ℝ) *
      LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) F x).toLinearMap := by
  let D : M → ℝ := fun x => ContinuousLinearMap.det
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) F x)
  have hD : ∀ x, D x ≠ 0 := fun x h0 =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 (h x))
  choose σ hσ using fun x => exists_unit_mul_pos (hD x)
  refine ⟨⟨σ, fun x => ?_⟩, hσ⟩
  have hev : ∀ᶠ y in 𝓝 x, (inTangentCoordinates (𝓡 n) (𝓡 n) id F (mfderiv (𝓡 n) (𝓡 n) F) x y).det =
      D y * (tangentCoordChange (𝓡 n) x y y).det := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    have e : inTangentCoordinates (𝓡 n) (𝓡 n) id F (mfderiv (𝓡 n) (𝓡 n) F) x y =
        (tangentCoordChange (𝓡 n) (F y) (F x) (F y)).comp
          ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
            mfderiv (𝓡 n) (𝓡 n) F y).comp (tangentCoordChange (𝓡 n) x y y)) :=
      inTangentCoordinates_eq id F _ hy (by rw [chartAt_self_eq]; exact mem_univ _)
    have e' : tangentCoordChange (𝓡 n) (F y) (F x) (F y) = ContinuousLinearMap.id ℝ _ := by
      ext1 v
      exact tangentCoordChange_self (x := F y) (mem_extChartAt_source (F y))
    refine (congrArg ContinuousLinearMap.det e).trans ?_
    rw [e', ContinuousLinearMap.id_comp]
    exact LinearMap.det_comp _ _
  have hc : ContinuousAt (fun y => D y * (tangentCoordChange (𝓡 n) x y y).det) x :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hF.contMDiffAt.mfderiv_const (x₀ := x) (m := ∞) (by simp)).continuousAt).congr hev
  have h0 : D x * (D x * (tangentCoordChange (𝓡 n) x x x).det) = D x * D x := by
    rw [det_chartChange_self (mem_extChartAt_source x), mul_one]
  have hpos : ∀ᶠ y in 𝓝 x, 0 < D x * (D y * (tangentCoordChange (𝓡 n) x y y).det) :=
    (continuousAt_const.mul hc).eventually
      (lt_mem_nhds ((mul_self_pos.2 (hD x)).trans_eq h0.symm))
  filter_upwards [hpos] with y hy
  have h1 := mul_pos (mul_pos (hσ x) (hσ y)) hy
  have h2 : 0 < (D x * D y) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (hD x) (hD y))
  refine (mul_pos_iff_of_pos_right h2).1 ?_
  push_cast
  refine h1.trans_eq ?_
  rw [ContinuousLinearMap.det]
  ring

/-- The sign of an orientation against a chart is constant near each point of the chart. -/
theorem eventually_orientation_mul_det_pos (o : HQFT.ManifoldOrientation (𝓡 n) M) {x p : M}
    (hp : p ∈ (extChartAt (𝓡 n) x).source) :
    ∀ᶠ q in 𝓝 p, 0 < (((o.sign p : ℤ) : ℝ) * (tangentCoordChange (𝓡 n) x p p).det) *
      (((o.sign q : ℤ) : ℝ) * (tangentCoordChange (𝓡 n) x q q).det) := by
  have hx : ∀ᶠ q in 𝓝 p, q ∈ (extChartAt (𝓡 n) x).source :=
    (isOpen_extChartAt_source x).mem_nhds hp
  have hpp : ∀ᶠ q in 𝓝 p, q ∈ (extChartAt (𝓡 n) p).source := extChartAt_source_mem_nhds p
  have hc : ContinuousAt (fun q => (tangentCoordChange (𝓡 n) x p q).det) p :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousOn_tangentCoordChange x p).continuousAt (hx.and hpp))
  have h0 : (tangentCoordChange (𝓡 n) x p p).det ≠ 0 := by
    have h := det_chartChange_mul hp (mem_extChartAt_source p) hp
    rw [det_chartChange_self hp] at h
    exact right_ne_zero_of_mul_eq_one h
  have hpos : ∀ᶠ q in 𝓝 p, 0 < (tangentCoordChange (𝓡 n) x p p).det *
      (tangentCoordChange (𝓡 n) x p q).det :=
    (continuousAt_const.mul hc).eventually (lt_mem_nhds (mul_self_pos.2 h0))
  filter_upwards [hx, hpp, hpos, o.eventually_coherent p] with q h1 h2 h3 h4
  rw [← det_chartChange_mul h1 h2 (mem_extChartAt_source q)]
  refine (mul_pos h4 h3).trans_eq ?_
  push_cast
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det]
  ring

/-- The density of the volume in the preferred chart at a point. -/
theorem chartVolumeDensity_chartAt (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {x : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target) :
    chartVolumeDensity g (chartAt (EuclideanSpace ℝ (Fin n)) x) y =
      ENNReal.ofReal |(tangentCoordChange (𝓡 n) x
        ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y)
        ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y)).det| *
      gramDensity (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from
        g.inner ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y)) := by
  rw [← mfderiv_symm_chartAt hy, chartVolumeDensity_eq]
  exact gramDensity_bilinearComp _ _

variable [MeasurableSpace M] [BorelSpace M]

/-- On an oriented Riemannian manifold the volume measure is the density of a volume form, whose
value on the frame of the preferred chart at a point is `± √(det g_ij)`. -/
theorem exists_orientedVolume_eq_volumeMeasure (o : HQFT.ManifoldOrientation (𝓡 n) M)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) :
    ∃ V : ChernSimons.OrientedVolumeN n (𝓡 n) M o, V.μ = Riemannian.volumeMeasure g ∧
      ∀ p, V.ν p (fun i => EuclideanSpace.single i 1) = ((o.sign p : ℤ) : ℝ) *
        √(Matrix.det <| Matrix.of fun i j : Fin n =>
          g.inner p (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hb : ∀ i, b i = EuclideanSpace.single i 1 := fun i => by simp [b]
  let d : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
    { b.det with
      cont := by
        show Continuous fun m => b.det m
        simp only [Module.Basis.det_apply]
        exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
          (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (continuous_apply j)) }
  have hd : ∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      d (fun i => T (EuclideanSpace.single i 1)) = T.det := fun T => by
    have h := b.det_comp (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) b
    rw [Module.Basis.det_self, mul_one] at h
    refine Eq.trans ?_ h
    show b.det _ = b.det _
    congr 1
    funext i
    simp [hb]
  let ρ : M → ℝ := fun p => Real.sqrt <| Matrix.det <| Matrix.of fun i j : Fin n =>
    g.inner p (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))
  have hρ : ∀ p, 0 < ρ p := fun p =>
    Real.sqrt_pos.2 (posDef_gram_of_pos (g.inner p) (g.symm p) (g.pos p)).det_pos
  -- the density in the chart at `x`
  have hdens : ∀ x : M, ∀ y ∈ (extChartAt (𝓡 n) x).target,
      chartVolumeDensity g (chartAt (EuclideanSpace ℝ (Fin n)) x) y =
        ENNReal.ofReal (ρ ((extChartAt (𝓡 n) x).symm y) * |(tangentCoordChange (𝓡 n) x
          ((extChartAt (𝓡 n) x).symm y) ((extChartAt (𝓡 n) x).symm y)).det|) := fun x y hy => by
    rw [chartVolumeDensity_chartAt g (by simpa using hy), mul_comm, ENNReal.ofReal_mul (hρ _).le]
    rfl
  have hs1 : ∀ p, |((o.sign p : ℤ) : ℝ)| = 1 := fun p => by
    rcases Int.units_eq_one_or (o.sign p) with h | h <;> simp [h]
  have hν : ∀ (p : M) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ((((o.sign p : ℤ) : ℝ) * ρ p) • d) (fun i => T (EuclideanSpace.single i 1)) =
        ((o.sign p : ℤ) : ℝ) * ρ p * T.det := fun p T => by
    rw [← hd T]
    rfl
  have h1 : d (fun i => EuclideanSpace.single i 1) = 1 :=
    (hd (ContinuousLinearMap.id ℝ _)).trans LinearMap.det_id
  refine ⟨⟨Riemannian.volumeMeasure g, fun p => (((o.sign p : ℤ) : ℝ) * ρ p) • d, fun p => ?_,
    fun x => ?_, fun x => ?_⟩, rfl, fun p => ?_⟩
  · have h2 : ((o.sign p : ℤ) : ℝ) * ((o.sign p : ℤ) : ℝ) = 1 := by
      exact_mod_cast Int.units_coe_mul_self (o.sign p)
    show 0 < ((o.sign p : ℤ) : ℝ) *
      ((((o.sign p : ℤ) : ℝ) * ρ p) * d fun i => EuclideanSpace.single i 1)
    rw [h1, mul_one, ← mul_assoc, h2, one_mul]
    exact hρ p
  · set e := chartAt (EuclideanSpace ℝ (Fin n)) x
    refine Measure.ext fun s hs => ?_
    have hm : MeasurableSet (e ⁻¹' s ∩ e.source) := by
      have h := e.open_source.measurableSet.subtype_image
        (e.continuousOn.domRestrict.measurable hs)
      convert! h using 1
      ext q
      simp [and_comm]
    have himg : e '' (e ⁻¹' s ∩ e.source) = s ∩ e.target := by
      rw [inter_comm, e.image_source_inter_eq', inter_comm]
      ext y
      refine and_congr_left fun hy => ?_
      rw [mem_preimage, mem_preimage, e.right_inv hy]
    have he : AEMeasurable (extChartAt (𝓡 n) x)
        ((Riemannian.volumeMeasure g).restrict e.source) :=
      e.continuousOn.aemeasurable e.open_source.measurableSet
    rw [Measure.map_apply_of_aemeasurable he hs,
      Measure.restrict_apply' e.open_source.measurableSet]
    refine (volumeMeasure_apply_of_subset_source (chart_mem_atlas _ x) hm
      inter_subset_right).trans ?_
    rw [himg, withDensity_apply _ hs, Measure.restrict_restrict hs]
    have ht : (extChartAt (𝓡 n) x).target = e.target := by simp [e]
    rw [ht]
    refine setLIntegral_congr_fun (hs.inter e.open_target.measurableSet) fun y hy => ?_
    rw [hdens x y (ht.symm.subset hy.2)]
    refine congrArg ENNReal.ofReal (Eq.trans ?_ (congrArg abs (hν _ _)).symm)
    rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos (hρ _)]
  · have ht : (extChartAt (𝓡 n) x).target = (chartAt (EuclideanSpace ℝ (Fin n)) x).target := by simp
    let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
      (chartVolumeDensity g (chartAt (EuclideanSpace ℝ (Fin n)) x) y).toReal
    let a : M → ℝ := fun q => ((o.sign q : ℤ) : ℝ) * (tangentCoordChange (𝓡 n) x q q).det
    have hr : ContinuousOn r (extChartAt (𝓡 n) x).target := by
      rw [ht]
      exact ENNReal.continuousOn_toReal.comp
        (continuousOn_chartVolumeDensity g (chart_mem_atlas _ x)) fun y _ => ENNReal.ofReal_ne_top
    have hra : ∀ y ∈ (extChartAt (𝓡 n) x).target, r y =
        ρ ((extChartAt (𝓡 n) x).symm y) * |a ((extChartAt (𝓡 n) x).symm y)| := fun y hy => by
      simp only [r, a]
      rw [hdens x y hy, abs_mul, hs1, one_mul,
        ENNReal.toReal_ofReal (mul_nonneg (hρ _).le (abs_nonneg _))]
    intro y₀ hy₀
    have hev := ((continuousOn_extChartAt_symm x) y₀ hy₀).eventually
      (eventually_orientation_mul_det_pos o ((extChartAt (𝓡 n) x).map_target hy₀))
    rcases (left_ne_zero_of_mul (hev.self_of_nhdsWithin hy₀).ne').lt_or_gt with h0 | h0
    · refine (hr.neg y₀ hy₀).congr_of_eventuallyEq_of_mem ?_ hy₀
      filter_upwards [hev, self_mem_nhdsWithin] with y h1 hy
      have h2 : a ((extChartAt (𝓡 n) x).symm y) < 0 := (neg_iff_neg_of_mul_pos h1).1 h0
      refine (hν _ _).trans ?_
      show _ = - r y
      rw [hra y hy, abs_of_neg h2]
      simp only [a]
      ring
    · refine (hr y₀ hy₀).congr_of_eventuallyEq_of_mem ?_ hy₀
      filter_upwards [hev, self_mem_nhdsWithin] with y h1 hy
      have h2 : 0 < a ((extChartAt (𝓡 n) x).symm y) := (pos_iff_pos_of_mul_pos h1).1 h0
      refine (hν _ _).trans ?_
      rw [hra y hy, abs_of_pos h2]
      simp only [a]
      ring
  · show (((o.sign p : ℤ) : ℝ) * ρ p) * (d fun i => EuclideanSpace.single i 1) = _
    rw [h1, mul_one]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The metric that a smooth map to `ℝⁿ` pulls back from the inner product is flat. -/
theorem hasConstantCurvature_zero_of_pullback {F : M → EuclideanSpace ℝ (Fin n)}
    (hF : ContMDiff (𝓡 n) (𝓡 n) ∞ F)
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (hg : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), g.inner x v w =
      inner ℝ (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) F x v)
        (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) F x w)) :
    HasConstantCurvature g 0 := by
  intro e he y hy u v _
  have hs := contMDiffOn_symm_of_mem_maximalAtlas (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓡 n) he)
  have hc : ContDiffAt ℝ ∞ (F ∘ e.symm) y := contMDiffAt_iff_contDiffAt.1
    (hF.contMDiffAt.comp y (hs.contMDiffAt (e.open_target.mem_nhds hy)))
  have hflat : IsMetricOn (fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ) univ :=
    { isOpen := isOpen_univ
      contDiffOn := contDiffOn_const
      symm := fun _ u v => real_inner_comm v u
      pos := fun _ _ u hu => real_inner_self_pos.2 hu }
  have hp : PullsBackNear (chartMetric g.inner e) (fun _ => innerSL ℝ) (F ∘ e.symm) y := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz a b
    have hd : fderiv ℝ (F ∘ e.symm) z =
        (mfderiv (𝓡 n) (𝓡 n) F (e.symm z)).comp (mfderiv (𝓡 n) (𝓡 n) e.symm z) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp z (hF.mdifferentiableAt (by simp))
        ((hs.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [hd]
    exact hg _ _ _
  have hR := fderiv_curvature (isMetricOn_chartMetric g he) hflat hy (mem_univ _)
    (hc.of_le (WithTop.coe_le_coe.2 le_top)) hp u v u
  have h0 : curvature (chartMetric g.inner e) y u v u = 0 := by
    refine injective_fderiv_of_pullsBack (isMetricOn_chartMetric g he) hy hp ?_
    rw [hR, map_zero]
    simp [curvature, christoffel, christoffelLower]
  rw [sectionalCurvature, h0]
  simp

end ComplementaryLemmas
