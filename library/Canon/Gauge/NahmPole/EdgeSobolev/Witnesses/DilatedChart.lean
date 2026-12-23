/-
Dilated charts of a four-manifold with boundary.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart

/-!
# Dilated charts

A chart followed by a dilation `(x, y) ↦ (r x, r y)` with `r > 0` is an oriented chart in which the
normal coordinate is `r` times that of the first.

## Main results

* `KapustinWitten.DilatedChart.exists_dilatedChart`: this chart.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.DilatedChart

/-- Dilation of the model half space by a positive number. -/
def dilateModel {r : ℝ} (hr : 0 < r) : EuclideanHalfSpace 4 ≃ₜ EuclideanHalfSpace 4 where
  toFun q := ⟨r • q.1, by
    have := q.2
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hr.le this⟩
  invFun q := ⟨r⁻¹ • q.1, by
    have := q.2
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hr.le) this⟩
  left_inv q := Subtype.ext (by simp [smul_smul, hr.ne'])
  right_inv q := Subtype.ext (by simp [smul_smul, hr.ne'])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem contMDiff_smul_model {s : ℝ} (f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4)
    (hf : ∀ q, (f q).1 = s • q.1) : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f := by
  have h : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun q : EuclideanHalfSpace 4 =>
      (f q).1 := by
    rw [funext hf]
    exact (contDiff_const_smul s).contMDiff.comp (𝓡∂ 4).contMDiff
  have h' := (𝓡∂ 4).contMDiffOn_symm.comp h.contMDiffOn
    (s := univ) fun q _ => mem_range_self (f := (𝓡∂ 4)) (f q)
  exact contMDiffOn_univ.1 (h'.congr fun q _ => ((𝓡∂ 4).left_inv (f q)).symm)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- An oriented chart followed by a dilation is an oriented chart with the dilated coordinates. -/
theorem exists_dilatedChart {o : Manifold.Orientation (𝓡∂ 4) W}
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {r : ℝ}
    (hr : 0 < r) :
    ∃ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4), IsOrientedChart o ψ ∧
      ψ.source = φ.source ∧ ∀ x, coords ψ x = r • coords φ x := by
  set ψ := φ.transHomeomorph (dilateModel hr) with hψdef
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W :=
    ψ.mem_maximalAtlas_of_contMDiffOn
      ((contMDiff_smul_model (s := r) (dilateModel hr) fun q => rfl).comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hφ.1))
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ.1).comp
        (contMDiff_smul_model (s := r⁻¹) (dilateModel hr).symm fun q => rfl).contMDiffOn
        fun _ hy => hy)
  have hc : ∀ x, coords ψ x = r • coords φ x := fun x => by
    show reorder.symm (r • φ.extend (𝓡∂ 4) x) = r • reorder.symm (φ.extend (𝓡∂ 4) x)
    exact map_smul _ _ _
  refine ⟨ψ, ⟨hψ, fun z hz => ?_⟩, rfl, hc⟩
  have hp : param ψ z ∈ φ.source := param_mem_source hz
  set p := param ψ z with hpdef
  obtain ⟨b, hb, hbo⟩ := hφ.2 _ (coords_mem_domain hp)
  rw [param_coords hp] at hbo
  have hd : fderivWithin ℝ (coords φ ∘ param ψ) (domain ψ ∩ param ψ ⁻¹' φ.source) z =
      r⁻¹ • ContinuousLinearMap.id ℝ Coord := by
    have he : ∀ w ∈ domain ψ ∩ param ψ ⁻¹' φ.source, (coords φ ∘ param ψ) w = r⁻¹ • w := by
      intro w hw
      have h := hc (param ψ w)
      rw [coords_param hw.1] at h
      show coords φ (param ψ w) = r⁻¹ • w
      refine ((congrArg (fun v : Coord => r⁻¹ • v) h).trans ?_).symm
      simp [smul_smul, inv_mul_cancel₀ hr.ne']
    rw [fderivWithin_congr he (he z ⟨hz, hp⟩)]
    exact ((hasFDerivAt_id z).const_smul r⁻¹).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_overlap hψ φ z ⟨hz, hp⟩)
  have hframe : ∀ μ, (frame ψ z μ : EuclideanSpace ℝ (Fin 4)) =
      r⁻¹ • (frame φ (coords φ p) μ : EuclideanSpace ℝ (Fin 4)) := fun μ => by
    rw [frame_eq_sum hψ hφ.1 hz hp μ, hd]
    simp [Pi.single_apply]
    rfl
  let E := EuclideanSpace ℝ (Fin 4)
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E :=
    b.map (LinearEquiv.refl ℝ E)
  let w : Fin (finrank ℝ E) → ℝˣ := fun _ => Units.mk0 r⁻¹ (inv_ne_zero hr.ne')
  let b₁ : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace (𝓡∂ 4) p) := b₀.unitsSMul w
  refine ⟨b₁, fun μ => ?_, ?_⟩
  · show b₀.unitsSMul w μ = _
    rw [Basis.unitsSMul_apply, show b₀ μ = frame φ (coords φ p) (finCongr
      finrank_euclideanSpace_fin μ) from hb μ, hframe]
    rfl
  · rw [← hbo]
    have hpos : 0 < b₀.det (b₀.unitsSMul w) := by
      rw [Basis.det_unitsSMul_self]
      exact Finset.prod_pos fun _ _ => inv_pos.2 hr
    exact ((b₀.orientation_eq_iff_det_pos (b₀.unitsSMul w)).2 hpos).symm

end KapustinWitten.DilatedChart

end
