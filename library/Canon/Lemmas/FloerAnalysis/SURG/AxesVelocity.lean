/-
Circles that are the axes of a chart cross transversally.
-/
import Canon.Lemmas.FloerAnalysis.SURG.AxesChart

/-!
# Velocities at the origin of an axes chart

Two smooth circles of a surface which near a common point are the two axes of a chart have there
velocities that are independent over the reals. This does not depend on their parametrisations.

## Main results

* `FloerAnalysis.Surgery.im_conj_velocity_ne_zero_of_axesChart`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The axes of a chart cross transversally.** -/
theorem im_conj_velocity_ne_zero_of_axesChart (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a b : Circle → X}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b) {s t : Circle} (hst : a s = b t)
    {c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X) (hs : a s ∈ c.source)
    (hA : ∀ᶠ z in 𝓝 (a s), z ∈ range a ↔ c z 1 = 0)
    (hB : ∀ᶠ z in 𝓝 (a s), z ∈ range b ↔ c z 0 = 0) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (Φ.symm ∘ a) s) *
      HeegaardFloer.velocity (Φ.symm ∘ b) t).im ≠ 0 := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hid : ∀ x : S, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x) := fun x => by
    rw [mfderiv_id]
    exact injective_id
  obtain ⟨-, hva⟩ := HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := id) (a := Φ.symm ∘ a) Topology.IsEmbedding.id contMDiff_id hid (fun _ => rfl)
    (Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm ha)
  obtain ⟨-, hvb⟩ := HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := id) (a := Φ.symm ∘ b) Topology.IsEmbedding.id contMDiff_id hid (fun _ => rfl)
    (Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm hb)
  set φ := chartAt ℂ (Φ.symm (a s)) with hφ
  have hφm : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := IsManifold.chart_mem_maximalAtlas _
  have hps : Φ.symm (a s) ∈ φ.source := mem_chart_source _ _
  set z₀ := φ (Φ.symm (a s)) with hz₀
  -- the change of coordinates and its inverse
  set F : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => c (Φ (φ.symm z)) with hF
  set B : EuclideanSpace ℝ (Fin 2) → ℂ := fun y => φ (Φ.symm (c.symm y)) with hB'
  have hFd : DifferentiableAt ℝ F z₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c ∘ Φ) (φ.symm z₀) :=
      ContMDiffAt.comp (φ.symm z₀)
        (contMDiffAt_of_mem_maximalAtlas hc (by rwa [hz₀, φ.left_inv hps, Φ.apply_symm_apply]))
        Φ.contMDiff.contMDiffAt
    exact ((h1.comp z₀ (contMDiffAt_symm_of_mem_maximalAtlas hφm
      (φ.map_source hps))).mdifferentiableAt (by simp)).differentiableAt
  have hFz : F z₀ = c (a s) := by rw [hF]; simp only [hz₀, φ.left_inv hps, Φ.apply_symm_apply]
  have hBd : DifferentiableAt ℝ B (F z₀) := by
    rw [hFz]
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (φ ∘ Φ.symm) (c.symm (c (a s))) :=
      ContMDiffAt.comp (c.symm (c (a s)))
        (contMDiffAt_of_mem_maximalAtlas hφm (by rwa [c.left_inv hs]))
        Φ.symm.contMDiff.contMDiffAt
    exact ((h1.comp (c (a s)) (contMDiffAt_symm_of_mem_maximalAtlas hc
      (c.map_source hs))).mdifferentiableAt (by simp)).differentiableAt
  have hid' : B ∘ F =ᶠ[𝓝 z₀] id := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ φ.target := φ.open_target.eventually_mem (φ.map_source hps)
    have h2 : ∀ᶠ z in 𝓝 z₀, Φ (φ.symm z) ∈ c.source :=
      (Φ.continuous.continuousAt.comp (φ.continuousAt_symm (φ.map_source hps))).preimage_mem_nhds
        (c.open_source.mem_nhds (by
          simpa only [comp_apply, hz₀, φ.left_inv hps, Φ.apply_symm_apply] using hs))
    filter_upwards [h1, h2] with z hz hz'
    simp only [hF, hB', comp_apply, c.left_inv hz', Φ.symm_apply_apply, φ.right_inv hz, id]
  have hinj : Injective (fderiv ℝ F z₀) := fun v w hvw => by
    have h := ((hBd.hasFDerivAt.comp z₀ hFd.hasFDerivAt).congr_of_eventuallyEq hid'.symm).unique
      (hasFDerivAt_id z₀)
    have hv := DFunLike.congr_fun h v
    have hw := DFunLike.congr_fun h w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hvw] at hv hw
    exact hv.symm.trans hw
  -- each velocity is along its axis
  have key : ∀ (d : Circle → X) (u : Circle) (i : Fin 2), Continuous d → d u = a s →
      (∀ᶠ z in 𝓝 (a s), z ∈ range d ↔ c z i = 0) →
      deriv (fun θ : ℝ => φ (Φ.symm (d (u * Circle.exp θ)))) 0 ≠ 0 →
      fderiv ℝ F z₀ (deriv (fun θ : ℝ => φ (Φ.symm (d (u * Circle.exp θ)))) 0) i = 0 := by
    intro d u i hd hdu hax hne
    have hd0 : HasDerivAt (fun θ : ℝ => φ (Φ.symm (d (u * Circle.exp θ)))) _ 0 :=
      (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    have hFd' := hFd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd0 (by simp [hz₀, hdu])
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFd'
    have ht : Tendsto (fun θ : ℝ => d (u * Circle.exp θ)) (𝓝 0) (𝓝 (a s)) :=
      (hd.comp (by fun_prop)).tendsto' 0 _ (by simp [hdu])
    refine hproj.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [ht.eventually hax, ((Φ.symm.continuous.tendsto _).comp ht).eventually
      (φ.open_source.eventually_mem hps)] with θ h1 h2
    show F (φ (Φ.symm (d (u * Circle.exp θ)))) i = 0
    rw [comp_apply] at h2
    simp only [hF, φ.left_inv h2, Φ.apply_symm_apply]
    exact h1.1 (mem_range_self _)
  intro him
  have hvb' : deriv (fun θ : ℝ => φ (Φ.symm (b (t * Circle.exp θ)))) 0 ≠ 0 := by
    simpa [hφ, hst] using hvb t
  have him' : ((starRingEnd ℂ) (deriv (fun θ : ℝ => φ (Φ.symm (a (s * Circle.exp θ)))) 0) *
      deriv (fun θ : ℝ => φ (Φ.symm (b (t * Circle.exp θ)))) 0).im = 0 := by
    simpa [HeegaardFloer.velocity, hφ, hst] using him
  obtain ⟨r, hr⟩ := exists_eq_smul_of_im_eq_zero hvb' him'
  have h1 := key a s 1 ha.isEmbedding.continuous rfl hA (hva s)
  have h0 := key b t 0 hb.isEmbedding.continuous hst.symm hB hvb'
  refine hva s ?_
  show deriv (fun θ : ℝ => φ (Φ.symm (a (s * Circle.exp θ)))) 0 = 0
  refine hinj (a₂ := 0) ?_
  rw [map_zero]
  ext i
  fin_cases i
  · show fderiv ℝ F z₀ _ 0 = 0
    rw [hr, map_smul, PiLp.smul_apply, h0, smul_zero]
  · exact h1

end FloerAnalysis.Surgery

end
