/-
Plane maps off the origin implanted into a surface off a point.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Implanting diffeomorphisms of the punctured plane

A homeomorphism of the plane that fixes the origin, is a diffeomorphism off it and is the identity
outside a compact set is read through a parametrisation of an open set of a surface by the plane
as a diffeomorphism of the surface without the image of the origin, the identity outside that
open set.

## Main results

* `FloerAnalysis.Stab.exists_puncturedImplant`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The implanted diffeomorphism of the punctured surface. -/
theorem exists_puncturedImplant (e : OpenPartialHomeomorph ℂ S) (he : e.source = univ)
    (hes : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (hes' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    (hed : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z : ℂ →L[ℝ] ℂ).det)
    (hed' : ∀ x ∈ e.target, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm x : ℂ →L[ℝ] ℂ).det)
    (H : ℂ ≃ₜ ℂ) (h0 : H 0 = 0) (hH : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z ∧ 0 < (fderiv ℝ H z).det)
    (hH' : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H.symm z) {C : Set ℂ} (hC : IsCompact C)
    (hCid : ∀ z ∉ C, H z = z) :
    ∃ T : OpenPartialHomeomorph S S, T.source = {e 0}ᶜ ∧ T.target = {e 0}ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T T.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T.symm T.target ∧
      (∀ x ∈ T.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ z, T (e z) = e (H z)) ∧ ∀ x ∉ e.target, T x = x := by
  classical
  have hl : ∀ z, e.symm (e z) = z := fun z => e.left_inv (he ▸ mem_univ z)
  have hmem : ∀ z, e z ∈ e.target := fun z => e.map_source (he ▸ mem_univ z)
  set P : (ℂ → ℂ) → S → S := fun K x => if x ∈ e.target then e (K (e.symm x)) else x with hP
  have hPe : ∀ K z, P K (e z) = e (K z) := fun K z => by
    simp only [hP, if_pos (hmem z), hl]
  have hPoff : ∀ K, ∀ x ∉ e.target, P K x = x := fun K x hx => if_neg hx
  have hCc : IsClosed (e '' C) := (hC.image hes.continuous).isClosed
  have hPid : ∀ K : ℂ → ℂ, (∀ z ∉ C, K z = z) → ∀ x ∉ e '' C, P K x = x := by
    intro K hK x hx
    by_cases hxt : x ∈ e.target
    · obtain ⟨z, rfl⟩ : ∃ z, e z = x := ⟨_, e.right_inv hxt⟩
      rw [hPe, hK z fun hz => hx ⟨z, hz, rfl⟩]
    · exact hPoff K x hxt
  have hH'id : ∀ z ∉ C, H.symm z = z := fun z hz => H.symm_apply_eq.2 (hCid z hz).symm
  have h0' : H.symm 0 = 0 := H.symm_apply_eq.2 h0.symm
  -- smoothness off the centre
  have hsm : ∀ K : ℂ → ℂ, (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z) → (∀ z ∉ C, K z = z) →
      ∀ x, x ≠ e 0 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P K) x := by
    intro K hK hKid x hx
    by_cases hxt : x ∈ e.target
    · have hz : e.symm x ≠ 0 := fun h => hx (by rw [← h, e.right_inv hxt])
      refine (((hes _).comp x ((hK _ hz).contMDiffAt.comp x
        (hes'.contMDiffAt (e.open_target.mem_nhds hxt))))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hxt] with y hy
      exact if_pos hy
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hxt (by
        obtain ⟨z, -, rfl⟩ := h; exact hmem z)] with y hy
      exact hPid K hKid y hy
  have hmaps : ∀ (K : ℂ ≃ₜ ℂ), K 0 = 0 → ∀ x, x ≠ e 0 → P K x ≠ e 0 := by
    intro K hK0 x hx h
    by_cases hxt : x ∈ e.target
    · obtain ⟨z, rfl⟩ : ∃ z, e z = x := ⟨_, e.right_inv hxt⟩
      rw [hPe] at h
      have := congrArg e.symm h
      rw [hl, hl, ← hK0] at this
      exact hx (by rw [K.injective this])
    · rw [hPoff _ x hxt] at h
      exact hx h
  have hinv : ∀ (K : ℂ ≃ₜ ℂ) x, P K.symm (P K x) = x := by
    intro K x
    by_cases hxt : x ∈ e.target
    · obtain ⟨z, rfl⟩ : ∃ z, e z = x := ⟨_, e.right_inv hxt⟩
      rw [hPe, hPe, K.symm_apply_apply]
    · rw [hPoff _ x hxt, hPoff _ x hxt]
  obtain ⟨T, hT, hT', hTs, hTt⟩ : ∃ T : OpenPartialHomeomorph S S,
      ⇑T = P H ∧ ⇑T.symm = P H.symm ∧ T.source = {e 0}ᶜ ∧ T.target = {e 0}ᶜ :=
    ⟨{ toFun := P H
       invFun := P H.symm
       source := {e 0}ᶜ
       target := {e 0}ᶜ
       map_source' := fun x hx => hmaps H h0 x hx
       map_target' := fun x hx => hmaps H.symm h0' x hx
       left_inv' := fun x _ => hinv H x
       right_inv' := fun x _ => by simpa using hinv H.symm x
       open_source := isOpen_compl_singleton
       open_target := isOpen_compl_singleton
       continuousOn_toFun := fun x hx =>
        (hsm H (fun z hz => (hH z hz).1) hCid x hx).continuousAt.continuousWithinAt
       continuousOn_invFun := fun x hx =>
        (hsm H.symm hH' hH'id x hx).continuousAt.continuousWithinAt }, rfl, rfl, rfl, rfl⟩
  refine ⟨T, hTs, hTt, ?_, ?_, ?_, fun z => by rw [hT, hPe], fun x hx => by rw [hT, hPoff _ x hx]⟩
  · rw [hT, hTs]
    exact fun x hx => (hsm H (fun z hz => (hH z hz).1) hCid x hx).contMDiffWithinAt
  · rw [hT', hTt]
    exact fun x hx => (hsm H.symm hH' hH'id x hx).contMDiffWithinAt
  · rw [hT, hTs]
    intro x hx
    by_cases hxt : x ∈ e.target
    · have hz : e.symm x ≠ 0 := fun h => hx (by rw [mem_singleton_iff, ← h, e.right_inv hxt])
      have he' := hes'.contMDiffAt (e.open_target.mem_nhds hxt)
      have hev : P H =ᶠ[𝓝 x] e ∘ (H ∘ e.symm) := by
        filter_upwards [e.open_target.mem_nhds hxt] with y hy
        exact if_pos hy
      rw [hev.mfderiv_eq, det_mfderiv_comp (hes.mdifferentiable (by simp) _)
        (((hH _ hz).1.differentiableAt (by simp)).mdifferentiableAt.comp x
          (he'.mdifferentiableAt (by simp))),
        det_mfderiv_comp ((hH _ hz).1.differentiableAt (by simp)).mdifferentiableAt
          (he'.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact mul_pos (hed _) (mul_pos (hH _ hz).2 (hed' x hxt))
    · have hev : P H =ᶠ[𝓝 x] id := by
        filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hxt (by
          obtain ⟨z, -, rfl⟩ := h; exact hmem z)] with y hy
        exact hPid H hCid y hy
      rw [hev.mfderiv_eq, mfderiv_id]
      exact lt_of_lt_of_eq one_pos (by simp [ContinuousLinearMap.det] :
        (1 : ℝ) = (ContinuousLinearMap.id ℝ ℂ).det)

end FloerAnalysis.Stab
