/-
The standard tube as an open part of the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.Brane.TubeMap
import Canon.Lemmas.BareCurves.Brane.TubeOrientation
import Canon.Lemmas.BareCurves.Tube.Forms
import Canon.Lemmas.BareCurves.Value.OpenPart

/-!
# The standard tube near a knot

At the end of the path a standard tube is an open part of the cotangent bundle of three-space.

## Main result

* `BareCurves.exists_isOpenPart_tube`: the open part.
-/

open KnotContact Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ}

section Map

variable {δ' : ℝ} (hδ : IsTubeRadius K N N' δ)
  (hz : ∀ z ∈ tube, tubeScale (s * β / Real.log 2) δ' z ∈ tubeDomain δ)
include hδ hz

/-- The derivative of the map of the standard tube. -/
theorem mfderiv_tubeMap (z : tube) : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Phase) ∞
    (tubeMap K N N' s β δ') z ∧ ∀ v : Fin 3 → ℂ, (show Phase from
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Phase) (tubeMap K N N' s β δ') z v) =
        fderiv ℝ (scaledTube K N N' s) (tubeScale (s * β / Real.log 2) δ' z.1)
          (fderiv ℝ (tubeScale (s * β / Real.log 2) δ') z.1 v) := by
  have h1 := contDiffAt_tubeScale (c := s * β / Real.log 2) (δ := δ') (tube_apply_zero_ne_zero z)
  have h2 := (hδ.hasFDerivAt_scaledTube s (hz z.1 z.2)).1
  have h3 := h2.comp z.1 h1
  rw [funext (tubeMap_eq K N N' s β δ')]
  refine ⟨h3.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt, fun v => ?_⟩
  refine (DFunLike.congr_fun (hasMFDerivAt_comp_val (u := id) (h3.differentiableAt (by simp))
    mdifferentiableAt_id).mfderiv v).trans ?_
  rw [mfderiv_id]
  exact DFunLike.congr_fun (fderiv_comp z.1 (h2.differentiableAt (by simp))
    (h1.differentiableAt (by simp))) v

/-- The symplectic form of the standard tube. -/
theorem phaseForm_mfderiv_tubeMap (hs : 0 < s) {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm (β / Real.log 2) (δ' ^ 2 / s) σ) (z : tube) (v w : Fin 3 → ℂ) :
    phaseForm ![(show Phase from mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Phase) (tubeMap K N N' s β δ') z v),
      (show Phase from mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Phase) (tubeMap K N N' s β δ') z w)] =
        σ.toFun z ![v, w] := by
  have h1 := hz z.1 z.2
  have h2 := form_fderiv_tubeScale (c := s * β / Real.log 2) (δ := δ')
    (tube_apply_zero_ne_zero z) v w
  dsimp only at h2
  rw [← hδ.phaseForm_eq _ h1, phaseForm_apply] at h2
  have h3 := hσ.2.2 z v w
  rw [(mfderiv_tubeMap hδ hz z).2, (mfderiv_tubeMap hδ hz z).2, (hδ.hasFDerivAt_scaledTube s h1).2,
    (hδ.hasFDerivAt_scaledTube s h1).2, phaseForm_apply, h3]
  simp only [liouvillePairing, real_inner_smul_left] at h2 ⊢
  rw [← mul_sub, h2]
  field_simp

/-- The standard tube is embedded. -/
theorem isLocalDiffeomorph_tubeMap (hs : 0 < s) (hβ : 0 < β) (hδ' : 0 < δ') :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Phase) ∞ (tubeMap K N N' s β δ') ∧
      Function.Injective (tubeMap K N N' s β δ') := by
  have hl := Real.log_pos one_lt_two
  obtain ⟨σ, hσ⟩ := exists_isProductForm (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩)
    (div_pos hβ hl) (div_pos (pow_pos hδ' 2) hs)
  constructor
  · intro z
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun z => (mfderiv_tubeMap hδ hz z).1) ?_
    let D : (Fin 3 → ℂ) →L[ℝ] Phase := mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Phase) (tubeMap K N N' s β δ') z
    have h1 : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv =>
      σ.nondegenerate z v fun w => by
        refine (phaseForm_mfderiv_tubeMap hδ hz hs hσ z v w).symm.trans ?_
        change phaseForm ![D v, D w] = 0
        rw [hv, phaseForm_apply]
        simp [liouvillePairing]
    exact (⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])).1 h1⟩ : Function.Bijective D)
  · intro z z' h
    rw [tubeMap_eq, tubeMap_eq] at h
    obtain ⟨e, he, -, heT, -⟩ := hδ.exists_chart hs
    have h1 := e.injOn (he ▸ hz z.1 z.2) (he ▸ hz z'.1 z'.2) (heT ▸ h)
    have hc := (div_pos (mul_pos hs hβ) hl).ne'
    have h2 : (δ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ'.ne'
    exact Subtype.ext (funext (Fin.forall_fin_succ.2 ⟨eq_of_radialPower_eq hc
      (tube_apply_zero_ne_zero z) (tube_apply_zero_ne_zero z') (congrFun h1 0),
        Fin.forall_fin_two.2 ⟨mul_left_cancel₀ h2 (congrFun h1 1),
          mul_left_cancel₀ h2 (congrFun h1 2)⟩⟩))

end Map

/-- **The standard tube is an open part** of the cotangent bundle at the end of the path. -/
theorem exists_isOpenPart_tube (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hs : 0 < s) (hδ : IsTubeRadius K₁ (N ∘ φ) (N' ∘ φ) δ) {J : EndoField Phase Phase}
    {V : Set Phase} (hV : IsOpen V) (hJ : IsTubeStructure K₁ (N ∘ φ) (N' ∘ φ) s δ J V)
    (hV' : ∀ t, ∀ y : Space, ‖y‖ ≤ 4 * β / ‖deriv (K₁ 0) t‖ → (K₁ 0 t, y) ∈ V) :
    ∃ δ₀ > 0, ∀ δ' ∈ Ioo 0 δ₀, range (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ') ⊆ V ∧
      ∃ (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube)
        (ψ : thickening tubeRegion → thickening phaseRegion),
        IsProductForm (β / Real.log 2) (δ' ^ 2 / s) σ ∧ ∀ closes closes',
          IsTubeTest K N N' b g φ K₁ β closes closes' →
            IsOpenPart closes' σ (productStructure (s * β / Real.log 2) 1) tubeBrane closes phase J
              (phaseBrane K b g N N') (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ') ψ := by
  obtain ⟨δ₀, hδ₀, h1⟩ := exists_tubeScale_mem hs hφ.pos hδ hV hV'
  refine ⟨δ₀, hδ₀, fun δ' hδ' => ?_⟩
  have hl := Real.log_pos one_lt_two
  have hc := div_pos (mul_pos hs hφ.pos) hl
  have hz (z : Fin 3 → ℂ) (hz : z ∈ tube) := (h1 δ' hδ' z hz).1
  have hF (z : tube) : tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' z ∈ V := by
    rw [tubeMap_eq]
    exact (h1 δ' hδ' z z.2).2
  obtain ⟨σ, hσ⟩ := exists_isProductForm (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩)
    (div_pos hφ.pos hl) (div_pos (pow_pos hδ'.1 2) hs)
  obtain ⟨h2, h3⟩ := isLocalDiffeomorph_tubeMap hδ hz hs hφ.pos hδ'.1
  have hr (z : tube) : tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' z ∈ range (phaseBrane K b g N N') ↔
      z ∈ range tubeBrane := by
    have h0 := norm_pos_iff.2 (tube_apply_zero_ne_zero z)
    have h4 : Real.log (‖z.1 0‖ ^ (s * β / Real.log 2)) = s * β ↔ ‖z.1 0‖ = 2 := by
      rw [Real.log_rpow h0, div_mul_eq_mul_div, div_eq_iff hl.ne',
        mul_right_inj' (mul_pos hs hφ.pos).ne']
      exact ⟨fun h => Real.log_injOn_pos h0 (mem_Ioi.2 two_pos) h, fun h => by rw [h]⟩
    have h5 : ‖z.1 0‖ ^ (s * β / Real.log 2) = 1 ↔ ‖z.1 0‖ = 1 := by
      rw [← Real.rpow_left_inj h0.le zero_le_one hc.ne', Real.one_rpow]
    rw [tubeMap_eq, scaledTube_mem_range_iff h hφ hs.ne' hδ (hz z.1 z.2), mem_range_tubeBrane]
    simp [tubeScale, norm_radialPower _ (tube_apply_zero_ne_zero z), h4, h5, hδ'.1.ne']
  choose ψ hψ using fun m => (hr (tubeBrane m)).2 (mem_range_self m)
  obtain ⟨⟨h4, -⟩, -, -⟩ := isLagrangianEmbedding_phaseBrane h
  obtain ⟨-, h5, -⟩ := isLagrangianEmbedding_tubeBrane hσ
  have hψ' : phaseBrane K b g N N' ∘ ψ = tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' ∘ tubeBrane :=
    funext hψ
  have h6 : IsEmbedding ψ := by
    have h6 := (h2.isLocalHomeomorph.isOpenEmbedding_of_injective h3).isEmbedding.comp
      h5.isEmbedding
    rw [← hψ'] at h6
    exact h6.of_comp (h4.isEmbedding.continuous_iff.2 h6.continuous) h4.contMDiff.continuous
  have h7 : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := fun m => contMDiffAt_of_immersion_comp h4.contMDiff
    h4.isEmbedding.isInducing (h4.injective_mfderiv _) (by
      rw [hψ']
      exact (h2.contMDiff.comp h5.contMDiff) m)
  have h8 (m) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ m) := fun v w hvw => by
    have h8 := mfderiv_comp m (h4.contMDiff.mdifferentiableAt (by simp))
      (h7.mdifferentiableAt (by simp))
    rw [hψ', mfderiv_comp m (h2.contMDiff.mdifferentiableAt (by simp))
      (h5.contMDiff.mdifferentiableAt (by simp))] at h8
    exact h5.injective_mfderiv m (((h2 _).mfderivToContinuousLinearEquiv (by simp)).injective
      ((DFunLike.congr_fun h8 v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun h8 w).symm)))
  have h9 := preserves_of_tubeMap h hφ hs hδ'.1 (fun m => (hψ m).symm) (h7.of_le (by simp)) h8
  refine ⟨range_subset_iff.2 hF, σ, ψ, hσ, fun closes closes' ht => ⟨h2, h3, h7, h6, h9,
    ht s hs δ' hδ'.1 ψ (h7.of_le (by simp)) h9 hψ, fun z v w => ?_, fun z v => ?_,
    fun m => (hψ m).symm, fun z m hm => ?_⟩⟩
  · exact (phaseForm_mfderiv_tubeMap hδ hz hs hσ z v w).symm
  · obtain ⟨z', hz', h10, h11⟩ := hJ _ (hF z)
    obtain ⟨e, he, -, heT, -⟩ := hδ.exists_chart hs
    obtain rfl : z' = tubeScale (s * β / Real.log 2) δ' z :=
      e.injOn (he ▸ hz') (he ▸ hz z.1 z.2) (by rw [heT, h10, tubeMap_eq])
    exact ((mfderiv_tubeMap hδ hz z).2 _).trans ((congrArg _
      (fderiv_tubeScale_productStructure hc.ne' δ' z v)).trans ((h11 _).symm.trans
        (congrArg (fun w : Phase => (show Phase from J _ w)) ((mfderiv_tubeMap hδ hz z).2 v).symm)))
  · obtain ⟨m', rfl⟩ := (hr z).1 ⟨m, hm.symm⟩
    exact ⟨m', rfl, h4.isEmbedding.injective ((hψ m').trans hm)⟩

end BareCurves
