/-
Fields of tangent vectors along a curve, and fields of linear maps between them.
-/
import Canon.Lemmas.Manifold.Pontryagin.Cutoff
import Canon.Lemmas.FurtherProofs.SkeinCount.NormalSpaces

/-!
# Fields along a curve

## Main results

* `BareCurves.exists_isSmoothAlong`: tangent vectors extend to smooth fields.
* `BareCurves.contMDiffAt_inChart`: a field of linear maps that carries smooth fields to smooth
  fields is smooth in charts.
* `BareCurves.contMDiff_field_apply`: it also carries smooth fields over other manifolds to smooth
  fields.
* `BareCurves.contMDiff_field_apply_family`: the same for families of linear maps.
-/

open SkeinCount Manifold
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}

/-- **Tangent vectors extend to fields** that are constant in a chart. -/
theorem exists_isSmoothAlong (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (p : S) (e : E) :
    ∃ w : S → E, IsSmoothAlong u w ∧
      ∀ᶠ q in 𝓝 p, w q = tangentCoordChange 𝓘(ℝ, E) (u p) (u q) (u q) e := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) p).mem_iff.1
    ((hu p).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p)))
  refine ⟨fun q => f q • tangentCoordChange 𝓘(ℝ, E) (u p) (u q) (u q) e,
    contMDiff_field_iff.2 fun r => ⟨hu r, ?_⟩, ?_⟩
  · simp only [map_smul]
    exact contMDiffAt_smul_of_tsupport f.contMDiffAt fun hr =>
      ((contMDiffAt_comp_coordChange (hf hr)).comp r (hu r)).clm_apply contMDiffAt_const
  · filter_upwards [f.eventuallyEq_one] with q hq
    rw [hq, Pi.one_apply, one_smul]

variable [FiniteDimensional ℝ E]

section Family

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {h : N → S}
  {I : N → E →L[ℝ] E} {w : N → E}

/-- **A family of linear maps that carries smooth fields to smooth families** is smooth in charts.
-/
theorem contMDiffAt_inChart_family (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hh : ContMDiff K (𝓡∂ 2) ∞ h) (hI : ∀ w, IsSmoothAlong u w → ContMDiff K 𝓘(ℝ, E).tangent ∞
      fun q => (⟨u (h q), I q (w (h q))⟩ : TangentBundle 𝓘(ℝ, E) X)) (p : N) :
    ContMDiffAt K 𝓘(ℝ, E →L[ℝ] E) ∞ (fun q => (tangentCoordChange 𝓘(ℝ, E) (u (h q)) (u (h p))
      (u (h q))).comp ((I q).comp
        (tangentCoordChange 𝓘(ℝ, E) (u (h p)) (u (h q)) (u (h q))))) p := by
  set F : N → E →L[ℝ] E := fun q => (tangentCoordChange 𝓘(ℝ, E) (u (h q)) (u (h p))
      (u (h q))).comp ((I q).comp
        (tangentCoordChange 𝓘(ℝ, E) (u (h p)) (u (h q)) (u (h q)))) with hF
  have h1 (e : E) : ContMDiffAt K 𝓘(ℝ, E) ∞ (fun q => F q e) p := by
    obtain ⟨w, hw, he⟩ := exists_isSmoothAlong hu (h p) e
    refine (contMDiff_field_iff.1 (hI w hw) p).2.congr_of_eventuallyEq ?_
    filter_upwards [(hh p).continuousAt.eventually he] with q hq
    simp only [hF, ContinuousLinearMap.comp_apply, hq]
  set b := Module.finBasis ℝ E
  have h2 : F = fun q => ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (F q (b j)) := by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [h2]
  exact contMDiffAt_finsetSum fun j _ => (ContinuousLinearMap.smulRightL ℝ E E
    (b.coord j).toContinuousLinearMap).contMDiff.contMDiffAt.comp p (h1 _)

/-- Smooth families of linear maps carry smooth fields over other manifolds to smooth fields. -/
theorem contMDiff_field_apply_family (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hh : ContMDiff K (𝓡∂ 2) ∞ h) (hI : ∀ w, IsSmoothAlong u w → ContMDiff K 𝓘(ℝ, E).tangent ∞
      fun q => (⟨u (h q), I q (w (h q))⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hw : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨u (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨u (h q), I q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  refine contMDiff_field_iff.2 fun q => ⟨(hu.comp hh) q, ?_⟩
  refine ((contMDiffAt_inChart_family hu hh hI q).clm_apply
    (contMDiff_field_iff.1 hw q).2).congr_of_eventuallyEq ?_
  filter_upwards [(hu.comp hh q).continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u (h q)))] with r hr
  have hr' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u (h r))
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨hr', hr⟩, hr'⟩, tangentCoordChange_self hr']

end Family

variable {I : S → E →L[ℝ] E}

/-- **A field of linear maps that carries smooth fields to smooth fields** is smooth in charts. -/
theorem contMDiffAt_inChart (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p)) (p : S) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun q => (tangentCoordChange 𝓘(ℝ, E) (u q) (u p)
      (u q)).comp ((I q).comp (tangentCoordChange 𝓘(ℝ, E) (u p) (u q) (u q)))) p :=
  contMDiffAt_inChart_family hu contMDiff_id hI p

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {h : N → S} {w : N → E}

/-- Smooth fields of linear maps carry smooth fields over other manifolds to smooth fields. -/
theorem contMDiff_field_apply (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p))
    (hh : ContMDiff K (𝓡∂ 2) ∞ h)
    (hw : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨u (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞
      fun q => (⟨u (h q), I (h q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  contMDiff_field_apply_family (I := fun q => I (h q)) hu hh (fun w hw => (hI w hw).comp hh) hw

end BareCurves

end
