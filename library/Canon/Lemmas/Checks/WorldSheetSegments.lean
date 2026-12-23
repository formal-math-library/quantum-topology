/-
The modules of the boundary segments of a world sheet.
-/
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Neighbouring insertions on the boundary of a world sheet

On the boundary of a world sheet the segment after an insertion carries the source of its field and
the segment before it carries the target.  So along the boundary orientation the source of the field
at one insertion is the target of the field at the next.

## Main results

* `Checks.WorldSheetSegments.eventually_segmentLabel`: the labels beside an insertion.
* `Checks.WorldSheetSegments.bdrySource_eq_bdryTarget`: neighbouring insertions.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj Module Manifold DefectTQFT.FRS Set Filter
open scoped ContDiff Manifold Topology

namespace Checks.WorldSheetSegments

universe w v u

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] (X : WorldSheet k A)

/-- A curve that runs through an insertion in the positive direction of the boundary comes from the
segment of the target and goes on along the segment of the source. -/
theorem eventually_segmentLabel (b : X.Bdry) {f : ℝ → X.carrier} {s : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hs : f s = X.bdryPt b)
    (hv : IsBoundaryPositive X.orientation (f s) v)
    (hf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f s (ContinuousLinearMap.toSpanSingleton ℝ v)) :
    (∀ᶠ t in 𝓝[>] s, ∀ h : f t ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt,
        X.segmentLabel ⟨f t, h⟩ = X.bdrySource b) ∧
      ∀ᶠ t in 𝓝[<] s, ∀ h : f t ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt,
        X.segmentLabel ⟨f t, h⟩ = X.bdryTarget b := by
  rw [hs] at hv
  obtain ⟨O, hO, hX⟩ := X.segmentLabel_near b v hv
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive X.orientation (X.bdryPt b)
  have hv1 : v 1 ≠ 0 := right_ne_zero_of_mul ((hσ v).1 hv).2.ne'
  let g : ℝ → ℝ := fun t =>
    (extChartAt (𝓡∂ 2) (X.bdryPt b) (f t) 1 -
      extChartAt (𝓡∂ 2) (X.bdryPt b) (X.bdryPt b) 1) * v 1
  have hd : HasDerivAt g (v 1 * v 1) s := by
    have h1 := hf.2
    simp only [writtenInExtChartAt, hs, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id] at h1
    have h2 := ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp s h1.hasFDerivAt_of_univ).hasDerivAt
    have h3 : HasDerivAt (fun t => extChartAt (𝓡∂ 2) (X.bdryPt b) (f t) 1) (v 1) s :=
      h2.congr_deriv (by
        change (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          ((1 : ℝ) • v) = v 1
        simp)
    exact (h3.sub_const _).mul_const _
  have hg : g s = 0 := by simp [g, hs]
  have hin : ∀ᶠ t in 𝓝 s, f t ∈ O := hf.1.tendsto.eventually_mem (hs ▸ hO)
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  constructor
  · filter_upwards [(hslope.mono_left (nhdsWithin_mono s fun t (ht : s < t) => ht.ne')).eventually
      (lt_mem_nhds (mul_self_pos.2 hv1)), self_mem_nhdsWithin, hin.filter_mono nhdsWithin_le_nhds]
      with t ht hst htO h
    rw [slope_def_field, hg, sub_zero] at ht
    exact (hX ⟨f t, h⟩ htO).1 ((div_pos_iff_of_pos_right (sub_pos.2 hst)).1 ht)
  · filter_upwards [(hslope.mono_left (nhdsWithin_mono s fun t (ht : t < s) => ht.ne)).eventually
      (lt_mem_nhds (mul_self_pos.2 hv1)), self_mem_nhdsWithin, hin.filter_mono nhdsWithin_le_nhds]
      with t ht hst htO h
    rw [slope_def_field, hg, sub_zero] at ht
    exact (hX ⟨f t, h⟩ htO).2 ((div_pos_iff.1 ht).resolve_left fun h' =>
      (sub_neg.2 hst).not_gt h'.2).1

/-- **Neighbouring insertions.**  If a curve runs along the boundary in the positive direction from
one insertion to another and meets none in between, the source of the field at its start is the
target of the field at its end. -/
theorem bdrySource_eq_bdryTarget (b c : X.Bdry) {f : ℝ → X.carrier}
    {v w : EuclideanSpace ℝ (Fin 2)} (h0 : f 0 = X.bdryPt b) (h1 : f 1 = X.bdryPt c)
    (hv : IsBoundaryPositive X.orientation (f 0) v)
    (hfv : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f 0 (ContinuousLinearMap.toSpanSingleton ℝ v))
    (hw : IsBoundaryPositive X.orientation (f 1) w)
    (hfw : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f 1 (ContinuousLinearMap.toSpanSingleton ℝ w))
    (hf : ContinuousOn f (Ioo 0 1))
    (hseg : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt) :
    X.bdrySource b = X.bdryTarget c := by
  let δ : Ioo (0 : ℝ) 1 → ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) :=
    fun t => ⟨f t, hseg t t.2⟩
  have hδ : Continuous δ := (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  have hconst : ∀ s t, X.segmentLabel (δ s) = X.segmentLabel (δ t) :=
    haveI : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    (X.isLocallyConstant_segmentLabel.comp_continuous hδ).apply_eq_of_preconnectedSpace
  obtain ⟨s, hs, hs'⟩ := ((eventually_segmentLabel X b h0 hv hfv).1.and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨t, ht, ht'⟩ := ((eventually_segmentLabel X c h1 hw hfw).2.and
    (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact ((hs (hseg s hs')).symm.trans (hconst ⟨s, hs'⟩ ⟨t, ht'⟩)).trans (ht (hseg t ht'))

end Checks.WorldSheetSegments
