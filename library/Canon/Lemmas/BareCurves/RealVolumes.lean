/-
Real volume forms: along curves, and for other almost complex structures.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.Manifold.Pontryagin.Cutoff
import Canon.Lemmas.FurtherProofs.SkeinCount.NormalSpaces

/-!
# Real volume forms

## Main results

* `BareCurves.IsRealVolumeForm.isRealVolume`: a real volume form gives one along each curve.
* `BareCurves.IsRealVolumeForm.exists_of_isTamed`: if two almost complex structures are tamed by one
  form and agree on the threefold, then both have a real volume form or none.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J J' : EndoField E X}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}

/-- Forms that are smooth on smooth fields of a manifold are smooth at a point on fields along a map
that are smooth there. -/
theorem contMDiffAt_form_apply [T2Space X] (hΩ : ∀ a : Fin 3 → ∀ x : X, TangentSpace 𝓘(ℝ, E) x,
      (∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x => (⟨x, a k x⟩ : TangentBundle 𝓘(ℝ, E) X)) →
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun x => Ω x fun k => a k x)
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] {g : N → X} {q₀ : N}
    (hg : ContMDiffAt K 𝓘(ℝ, E) ∞ g q₀) {a : Fin 3 → N → E}
    (ha : ∀ k, ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, a k q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀) :
    ContMDiffAt K 𝓘(ℝ, ℂ) ∞ (fun q => Ω (g q) fun k => a k q) q₀ := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (g q₀)).mem_iff.1
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (g q₀))
  let b := Module.finBasis ℝ E
  let A (j) (x : X) : TangentSpace 𝓘(ℝ, E) x :=
    f x • tangentCoordChange 𝓘(ℝ, E) (g q₀) x x (b j)
  have hA (j) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x => (⟨x, A j x⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    refine contMDiff_field_iff.2 fun x => ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_smul_of_tsupport f.contMDiffAt fun hx =>
      (contMDiffAt_comp_coordChange (hf hx)).clm_apply contMDiffAt_const).congr_of_eventuallyEq
        (.of_forall fun y => map_smul _ _ _)
  let c (k j) (q : N) : ℝ := b.repr (tangentCoordChange 𝓘(ℝ, E) (g q) (g q₀) (g q) (a k q)) j
  have hc (k j) : ContMDiffAt K 𝓘(ℝ, ℝ) ∞ (c k j) q₀ :=
    (b.coord j).toContinuousLinearMap.contMDiff.contMDiffAt.comp q₀
      (Bundle.contMDiffAt_totalSpace.1 (ha k)).2
  have h1 : ∀ᶠ q in 𝓝 q₀, ∀ k, a k q = ∑ j, c k j q • A j (g q) := by
    filter_upwards [hg.continuousAt.eventually f.eventuallyEq_one,
      hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (g q₀))]
      with q h2 h3 k
    have h4 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (g q)
    have h5 : a k q = tangentCoordChange 𝓘(ℝ, E) (g q₀) (g q) (g q)
        (∑ j, c k j q • b j) := by
      rw [b.sum_repr, tangentCoordChange_comp ⟨⟨h4, h3⟩, h4⟩, tangentCoordChange_self h4]
    rw [h5, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    refine congrArg (c k j q • ·) ?_
    exact (one_smul ℝ _).symm.trans (congrArg (· • _) h2.symm)
  have h2 : ContMDiffAt K 𝓘(ℝ, ℂ) ∞ (fun q => ∑ r : Fin 3 → Fin (Module.finrank ℝ E),
      (∏ k, c k (r k) q) • Ω (g q) fun k => A (r k) (g q)) q₀ :=
    contMDiffAt_finsetSum fun r _ => (contMDiffAt_finsetProd fun k _ => hc k _).smul
      ((hΩ _ fun k => hA _).contMDiffAt.comp q₀ hg)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1] with q hq
  have h3 : (fun k => a k q) = fun k => ∑ j, c k j q • A j (g q) := funext hq
  rw [h3]
  refine ((Ω (g q)).toMultilinearMap.map_sum _).trans (Finset.sum_congr rfl fun r _ => ?_)
  exact (Ω (g q)).toMultilinearMap.map_smul_univ _ _

/-- Real volume forms are smooth on smooth fields along smooth maps. -/
theorem IsRealVolumeForm.contMDiff_apply [T2Space X] (hΩ : IsRealVolumeForm J i Ω)
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] {g : N → X}
    (hg : ContMDiff K 𝓘(ℝ, E) ∞ g) {a : Fin 3 → N → E} (ha : ∀ k, ContMDiff K 𝓘(ℝ, E).tangent ∞
      fun q => (⟨g q, a k q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, ℂ) ∞ fun q => Ω (g q) fun k => a k q :=
  fun q => contMDiffAt_form_apply hΩ.contMDiff (hg q) fun k => ha k q

/-- **A real volume form gives one along each curve.** -/
theorem IsRealVolumeForm.isRealVolume [T2Space X] (hΩ : IsRealVolumeForm J i Ω) {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) : IsRealVolume J i u fun p => Ω (u p) where
  contMDiff a ha := hΩ.contMDiff_apply hu ha
  map_structure p v := hΩ.map_structure (u p) v
  ne_zero p := hΩ.ne_zero (u p)
  im_eq_zero p _ m hm v := by
    rw [← hm]
    exact hΩ.im_eq_zero m v

/-- If two almost complex structures are tamed by one form and agree on the threefold, then one of
them has a real volume form when the other one has. -/
theorem IsRealVolumeForm.exists_of_isTamed (hΩ : IsRealVolumeForm J i Ω)
    (hJ : IsAlmostComplexStructure J) (hJ' : IsAlmostComplexStructure J')
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsTamed J) (hσ' : σ.IsTamed J')
    (h : ∀ m, J' (i m) = J (i m)) : ∃ Ω', IsRealVolumeForm J' i Ω' := by
  have hJJ (x) (v : TangentSpace 𝓘(ℝ, E) x) : J x (J x v) = -v :=
    DFunLike.congr_fun (hJ.comp_self x) v
  have hJJ' (x) (v : TangentSpace 𝓘(ℝ, E) x) : J' x (J' x v) = -v :=
    DFunLike.congr_fun (hJ'.comp_self x) v
  let P (x : X) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    (2 : ℝ)⁻¹ • (.id ℝ _ - (J x).comp (J' x))
  have hP (x) (v : TangentSpace 𝓘(ℝ, E) x) : P x v = (2 : ℝ)⁻¹ • (v - J x (J' x v)) := rfl
  have hPJ (x) (v : TangentSpace 𝓘(ℝ, E) x) : P x (J' x v) = J x (P x v) := by
    rw [hP, hP, hJJ', map_smul, map_sub, hJJ, map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  have hP0 (x) : Injective (P x) := by
    refine (injective_iff_map_eq_zero (P x)).2 fun v hv => by_contra fun h0 => ?_
    have h1 : v = J x (J' x v) := by
      rw [hP, smul_eq_zero_iff_right (by norm_num)] at hv
      exact sub_eq_zero.1 hv
    have h2 : J x v = -J' x v := (congrArg (J x) h1).trans (hJJ x _)
    have h3 := hσ x v h0
    have h4 : σ.toFun x ![v, -J' x v] = -σ.toFun x ![v, J' x v] := by
      have h5 (w : TangentSpace 𝓘(ℝ, E) x) : update ![v, J' x v] 1 w = ![v, w] := by
        ext k
        fin_cases k <;> rfl
      have h6 := (σ.toFun x).toMultilinearMap.map_update_neg ![v, J' x v] 1 (J' x v)
      rwa [h5, h5] at h6
    rw [h2, h4] at h3
    linarith [hσ' x v h0]
  refine ⟨fun x => (Ω x).compContinuousLinearMap (P x), fun a ha => ?_, fun x v => ?_,
    fun x h1 => ?_, fun m v => ?_⟩
  · exact hΩ.contMDiff _ fun k => ((ha k).sub_section (hJ.contMDiff.clm_bundle_apply
      (hJ'.contMDiff.clm_bundle_apply (ha k)))).const_smul_section
  · have h1 : (fun k => P x (update v 0 (J' x (v 0)) k)) =
        update (fun k => P x (v k)) 0 (J x (P x (v 0))) := by
      ext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [hPJ]
      · simp [hk]
    exact (congrArg (Ω x) h1).trans (hΩ.map_structure x fun k => P x (v k))
  · refine hΩ.ne_zero x (ContinuousAlternatingMap.ext fun w => ?_)
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
    choose v hv using fun k => (LinearMap.injective_iff_surjective (f := (P x).toLinearMap)).1
      (hP0 x) (w k)
    have h2 := DFunLike.congr_fun h1 v
    exact (congrArg (Ω x) (funext hv)).symm.trans h2
  · have h1 (w : TangentSpace 𝓘(ℝ, E) (i m)) : P (i m) w = w := by
      rw [hP, h, hJJ, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    exact (congrArg (fun w => (Ω (i m) w).im) (funext fun k => h1 _)).trans (hΩ.im_eq_zero m v)

end BareCurves
