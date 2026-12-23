/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.RibbonGraph.Surface.OrientedChart
import Canon.RibbonGraph.Surface.Oriented

/-!
# Every oriented surface comes from an oriented atlas

`RibbonGraphB.orientedSurface` gives a surface whose changes of charts have positive Jacobian
determinant the orientation of its charts.  Conversely the charts that preserve the orientation of
an oriented surface without boundary are such an atlas, and the surface is the oriented surface
of this atlas.  So the two descriptions of oriented surfaces agree.

## Main results

* `Checks.OrientedAtlas.exists_orientedSurface`: every oriented surface without boundary is, by an
  orientation preserving diffeomorphism, the oriented surface of an oriented atlas.
-/

open Manifold RibbonGraphB Set
open scoped ContDiff Topology

universe u

noncomputable section

namespace Checks.OrientedAtlas

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The smooth charts with values in the plane that preserve orientation. -/
def positiveCharts (o : Manifold.Orientation I S) : Set (OpenPartialHomeomorph S (ℝ × ℝ)) :=
  {e | ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ e.symm e.target ∧
    ∀ x ∈ e.source, o.PreservesAt (Orientation.euclidean 2) (fun y => planeEquiv (e y)) x}

/-- Around every point there is a smooth chart that preserves orientation. -/
theorem exists_mem_source [I.Boundaryless] (o : Manifold.Orientation I S) (x : S) :
    ∃ e ∈ positiveCharts o, x ∈ e.source := by
  -- the preferred chart followed by a linear map
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      o.PreservesAt (Orientation.euclidean 2) (L ∘ extChartAt I x) x := by
    have hd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt I x) x :=
      mdifferentiableAt_extChartAt (mem_chart_source H x)
    have hb : Function.Bijective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt I x) x) := by
      obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
      rw [← hA]
      exact A.bijective
    rcases Orientation.preservesAt_or_neg o (Orientation.euclidean 2) hb with h | h
    · exact ⟨ContinuousLinearEquiv.refl ℝ _, h⟩
    · let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have hv : v ≠ 0 := by simp [v]
      refine ⟨(ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv, ?_⟩
      exact ((Orientation.neg_preserves_iff.2 (Orientation.euclidean_reverses_reflection v hv))
        (extChartAt I x x)).comp h
        ((ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv.mdifferentiableAt) hd
  have hev := hL.eventually (L.contDiff.contMDiff.contMDiffAt.comp x
    (contMDiffAt_extChartAt (I := I) (n := 1)))
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
  let e₀ : OpenPartialHomeomorph S (ℝ × ℝ) := chartAt H x ≫ₕ
    I.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
      (L.trans planeEquiv.symm).toHomeomorph.toOpenPartialHomeomorph
  have he : ∀ y, e₀ y = planeEquiv.symm (L (extChartAt I x y)) := fun y => rfl
  have hs : (e₀.restr U).source = (chartAt H x).source ∩ U := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hUo]
    simp [e₀]
  have ht : ∀ p ∈ (e₀.restr U).target, L.symm (planeEquiv p) ∈ (extChartAt I x).target := by
    intro p hp
    have h : (e₀.restr U).symm p ∈ (e₀.restr U).source := (e₀.restr U).map_target hp
    have h1 : e₀ ((e₀.restr U).symm p) = p := (e₀.restr U).right_inv hp
    rw [← h1, he, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hs] at h
    exact (extChartAt I x).map_source (by rw [extChartAt_source]; exact h.1)
  refine ⟨e₀.restr U, ⟨?_, ?_, fun y hy => ?_⟩, ?_⟩
  · rw [hs]
    exact ((L.trans planeEquiv.symm).contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt (I := I) (x := x))).mono inter_subset_left
  · exact (contMDiffOn_extChartAt_symm (I := I) x).comp
      (planeEquiv.trans L.symm).contDiff.contMDiff.contMDiffOn ht
  · rw [hs] at hy
    have h : (fun y => planeEquiv ((e₀.restr U) y)) = L ∘ extChartAt I x := funext fun y => by
      rw [OpenPartialHomeomorph.restr_apply, he, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [h]
    exact hU y hy.2
  · rw [hs]
    exact ⟨mem_chart_source H x, hxU⟩

/-- The atlas of the charts that preserve orientation. -/
@[reducible]
def positiveAtlas [I.Boundaryless] (o : Manifold.Orientation I S) : ChartedSpace (ℝ × ℝ) S where
  atlas := positiveCharts o
  chartAt x := (exists_mem_source o x).choose
  mem_chart_source x := (exists_mem_source o x).choose_spec.2
  chart_mem_atlas x := (exists_mem_source o x).choose_spec.1

/-- Changes of charts that preserve orientation are smooth. -/
theorem contDiffOn_trans {o : Manifold.Orientation I S} {e e' : OpenPartialHomeomorph S (ℝ × ℝ)}
    (he : e ∈ positiveCharts o) (he' : e' ∈ positiveCharts o) :
    ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
  contMDiffOn_iff_contDiffOn.1 (he'.1.comp (he.2.1.mono fun _ hp => hp.1) fun _ hp => hp.2)

/-- Changes of charts that preserve orientation have positive determinant. -/
theorem det_fderiv_trans_pos {o : Manifold.Orientation I S}
    {e e' : OpenPartialHomeomorph S (ℝ × ℝ)}
    (he : e ∈ positiveCharts o) (he' : e' ∈ positiveCharts o) {p : ℝ × ℝ}
    (hp : p ∈ (e.symm ≫ₕ e').source) : 0 < (fderiv ℝ (e.symm ≫ₕ e') p).det := by
  let x : S := e.symm p
  have hx : x ∈ e.source := e.map_target hp.1
  have hx' : x ∈ e'.source := hp.2
  have hex : e x = p := e.right_inv hp.1
  -- the change of charts, read in the Euclidean plane
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    planeEquiv ∘ (e.symm ≫ₕ e') ∘ planeEquiv.symm
  have hd : DifferentiableAt ℝ (e.symm ≫ₕ e') p :=
    ((contDiffOn_trans he he').contDiffAt ((e.symm ≫ₕ e').open_source.mem_nhds hp)).differentiableAt
      (by simp)
  have hg : HasFDerivAt g ((planeEquiv : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((fderiv ℝ (e.symm ≫ₕ e') p).comp
        (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ))) (planeEquiv (e x)) := by
    refine planeEquiv.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ planeEquiv.symm.hasFDerivAt)
    rw [ContinuousLinearEquiv.symm_apply_apply, hex]
    exact hd.hasFDerivAt
  have h : (Orientation.euclidean 2).PreservesAt (Orientation.euclidean 2) g
      (planeEquiv (e x)) := by
    refine (he.2.2 x hx).of_comp_right ((he'.2.2 x hx').congr_of_eventuallyEq ?_)
      hg.differentiableAt.mdifferentiableAt ?_
    · filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp [g, hy]
    · exact planeEquiv.differentiableAt.mdifferentiableAt.comp x
        ((he.1.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  have h1 := Orientation.euclidean_preservesAt_iff_det_pos.1 h
  rw [hg.fderiv] at h1
  have h2 := Orientation.basisFun_det_apply_single
    (((planeEquiv : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((fderiv ℝ (e.symm ≫ₕ e') p).comp
        (planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  rw [det_comp_comp_symm] at h2
  have h3 : ((planeEquiv.symm.trans planeEquiv).toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = LinearMap.id := by
    ext v
    simp
  rw [h3, LinearMap.det_id, mul_one] at h2
  exact h2 ▸ h1

/-- The charts that preserve orientation form a smooth structure. -/
theorem isManifold_positiveAtlas [I.Boundaryless] (o : Manifold.Orientation I S) :
    @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, ℝ × ℝ) ∞ S _ (positiveAtlas o) := by
  let _ := positiveAtlas o
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simpa using contDiffOn_trans he he'

/-- The atlas of the charts that preserve orientation is oriented. -/
theorem isOrientedAtlas_positiveAtlas [I.Boundaryless] (o : Manifold.Orientation I S) :
    @IsOrientedAtlas S _ (positiveAtlas o) := by
  let _ := positiveAtlas o
  exact ⟨fun e he e' he' p hp => det_fderiv_trans_pos he he' hp⟩

/-- **Every oriented surface comes from an oriented atlas**: an oriented surface without boundary
is, by an orientation preserving diffeomorphism, the oriented surface of an oriented atlas. -/
theorem exists_orientedSurface (S : FactorizationHomology.Surface.{u} false)
    (hS : range S.corners = univ) :
    ∃ (_ : ChartedSpace (ℝ × ℝ) S) (_ : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ S) (_ : IsOrientedAtlas S)
      (Φ : S ≃ₘ^∞⟮S.corners, (orientedSurface.{u} S).corners⟯ orientedSurface.{u} S),
      S.orientation.Preserves (orientedSurface.{u} S).orientation Φ := by
  have : S.corners.Boundaryless := ⟨hS⟩
  let _ := positiveAtlas S.orientation
  have := isManifold_positiveAtlas S.orientation
  have := isOrientedAtlas_positiveAtlas S.orientation
  -- the charts that preserve orientation are smooth for both structures
  let up : S → orientedSurface.{u} S := fun x => (ULift.up x : ULift S)
  let down : orientedSurface.{u} S → S := fun y => ULift.down (α := S) y
  have hchart : ∀ x : S, chartAt (ℝ × ℝ) x ∈ positiveCharts S.orientation := fun x =>
    chart_mem_atlas (ℝ × ℝ) x
  have hsrc : ∀ x : S, (chartAt (ℝ × ℝ) x).source ∈ 𝓝 x := fun x =>
    (chartAt (ℝ × ℝ) x).open_source.mem_nhds (mem_chart_source _ x)
  have hup : ContMDiff S.corners (orientedSurface.{u} S).corners ∞ up := fun x => by
    refine contMDiffAt_iff_target.2 ⟨continuous_uliftUp.continuousAt, ?_⟩
    exact planeEquiv.contDiff.contMDiff.contMDiffAt.comp x
      ((hchart x).1.contMDiffAt (hsrc x))
  have hdown : ContMDiff (orientedSurface.{u} S).corners S.corners ∞ down := fun y => by
    let e : OpenPartialHomeomorph S (ℝ × ℝ) := chartAt (ℝ × ℝ) (down y)
    have hy : down y ∈ e.source := mem_chart_source _ _
    have hval : ∀ z, planeEquiv.symm (extChartAt (orientedSurface.{u} S).corners y z) =
        e (down z) := fun z => planeEquiv.symm_apply_apply _
    have h : down =ᶠ[𝓝 y] (e.symm ∘ planeEquiv.symm) ∘
        extChartAt (orientedSurface.{u} S).corners y := by
      filter_upwards [continuous_uliftDown.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hy)] with z hz
      exact (e.left_inv hz).symm.trans (congrArg e.symm (hval z).symm)
    refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp y
      (ContMDiffAt.comp _ ?_ planeEquiv.symm.contDiff.contMDiff.contMDiffAt)
      contMDiffAt_extChartAt) h
    rw [hval]
    exact (hchart (down y)).2.1.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))
  refine ⟨inferInstance, inferInstance, inferInstance,
    { toFun := up
      invFun := down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := hup
      contMDiff_invFun := hdown }, fun x => ?_⟩
  let e : OpenPartialHomeomorph S (ℝ × ℝ) := chartAt (ℝ × ℝ) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have he : (orientedSurface.{u} S).orientation.PreservesAt (Orientation.euclidean 2)
      (fun y => planeEquiv (e (down y))) (up x) := by
    let _ := liftChartedSpace.{u} S
    have := isManifold_lift.{u} S ∞
    have := isOrientedAtlas_lift.{u} S
    have : IsManifold 𝓘(ℝ, ℝ × ℝ) 1 (ULift.{u} S) := IsManifold.of_le (n := ∞) (by simp)
    have he : Homeomorph.ulift.{u}.toOpenPartialHomeomorph ≫ₕ e ∈ atlas (ℝ × ℝ) (ULift.{u} S) :=
      ⟨e, chart_mem_atlas _ x, rfl⟩
    exact preservesAt_chart_of_isOrientedAtlas planeEquiv he (x := ULift.up x)
      ⟨mem_univ _, hx⟩ rfl
  refine he.of_comp_left ((hchart x).2.2 x hx) ?_ (hup.mdifferentiableAt (by simp))
  exact planeEquiv.differentiableAt.mdifferentiableAt.comp _
    ((((hchart x).1.contMDiffAt (hsrc x)).mdifferentiableAt (by simp)).comp _
      (hdown.mdifferentiableAt (by simp)))

end Checks.OrientedAtlas
