/-
Variations of the trajectories of a vector field on a three-manifold in local coordinates.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Variations of trajectories

Let `F (t, ε)` be a family of trajectories of a vector field on a three-manifold, and let `k` be the
field in local coordinates.  The derivative by `ε`, in these coordinates, solves the equation
`q' = dk q` along the trajectory `ε = 0`.

## Main definitions

* `EmbeddedContact.Ends.modelDeriv f p`: the differential of a map from a normed space.

## Main results

* `EmbeddedContact.Ends.hasDerivAt_variation`: the linearised equation.
-/

open Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The variation of the trajectories of a vector field on a normed space along one of them solves
the linearised equation. -/
theorem hasDerivAt_variation_of_eventually {G : ℝ × ℝ → V} {k : V → V} {q : ℝ → V} {t₀ : ℝ}
    (hG : ContDiffAt ℝ ∞ G (t₀, 0)) (hk : DifferentiableAt ℝ k (G (t₀, 0)))
    (hGk : ∀ᶠ z in 𝓝 (t₀, (0 : ℝ)), fderiv ℝ G z (1, 0) = k (G z))
    (hq : ∀ᶠ t in 𝓝 t₀, q t = fderiv ℝ G (t, 0) (0, 1)) :
    HasDerivAt q (fderiv ℝ k (G (t₀, 0)) (q t₀)) t₀ := by
  have hd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t₀, 0)) (t₀, 0) :=
    ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hv (v : ℝ × ℝ) : HasFDerivAt (fun z => fderiv ℝ G z v)
      ((fderiv ℝ (fderiv ℝ G) (t₀, 0)).flip v) (t₀, 0) := by
    simpa using hd.clm_apply (hasFDerivAt_const v (t₀, (0 : ℝ)))
  have hline := (hv (0, 1)).comp_hasDerivAt t₀
    ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℝ)))
  refine (hline.congr_of_eventuallyEq hq).congr_deriv ?_
  have h := (hv (1, 0)).unique ((hk.hasFDerivAt.comp (t₀, (0 : ℝ))
    (hG.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hGk)
  have hs : IsSymmSndFDerivAt ℝ G (t₀, 0) := hG.isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  rw [ContinuousLinearMap.flip_apply, hs.eq, hq.self_of_nhds]
  exact DFunLike.congr_fun h (0, 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The differential of a map from a normed space to the manifold, between the model spaces. -/
def modelDeriv (f : V → M) (p : V) : V →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  show V →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, V) (𝓡 3) f p

/-- The variation of the trajectories of a vector field along one of them solves the linearised
equation, in local coordinates `Ψ` in which the field is `k`. -/
theorem hasDerivAt_variation {Ψ : V → M} {p₀ : V}
    (hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 3) ∞ Ψ p₀) {X : M → EuclideanSpace ℝ (Fin 3)}
    {k : V → V} (hk : DifferentiableAt ℝ k p₀)
    (hX : ∀ᶠ p in 𝓝 p₀, modelDeriv Ψ p (k p) = X (Ψ p)) {F : ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F) (hFX : ∀ z, modelDeriv F z (1, 0) = X (F z)) {t₀ : ℝ}
    {c q : ℝ → V} (hc : ContinuousAt c t₀) (hc₀ : c t₀ = p₀) (hFc : ∀ t, F (t, 0) = Ψ (c t))
    (hq : ∀ t, modelDeriv Ψ (c t) (q t) = modelDeriv F (t, 0) (0, 1)) :
    HasDerivAt q (fderiv ℝ k p₀ (q t₀)) t₀ := by
  set E := hΨ.localInverse
  have hF₀ : F (t₀, 0) = Ψ p₀ := by rw [hFc, hc₀]
  have hEs : ∀ᶠ y in 𝓝 (Ψ p₀), ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ E y :=
    eventually_of_mem (E.open_source.mem_nhds hΨ.localInverse_mem_source) fun y hy =>
      hΨ.localInverse_contMDiffOn.contMDiffAt (E.open_source.mem_nhds hy)
  let dE (y : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] V := mfderiv (𝓡 3) 𝓘(ℝ, V) E y
  have hleft : ∀ᶠ p in 𝓝 p₀, ∀ v : V, dE (Ψ p) (modelDeriv Ψ p v) = v := by
    have hΨs : ∀ᶠ p in 𝓝 p₀, MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) Ψ p := by
      obtain ⟨Φ, hΦ, h⟩ := hΨ
      filter_upwards [Φ.open_source.mem_nhds hΦ] with p hp
      exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hp, h⟩).mdifferentiableAt (by simp)
    filter_upwards [hΨ.localInverse_eventuallyEq_left.eventuallyEq_nhds, hΨs,
      hΨ.contMDiffAt.continuousAt.eventually hEs] with p h1 h2 h3 v
    have h := mfderiv_comp p (h3.mdifferentiableAt (by simp)) h2
    rw [h1.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hFE : ∀ᶠ z in 𝓝 (t₀, (0 : ℝ)), ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ E (F z) :=
    hF.continuous.continuousAt.eventually (hF₀ ▸ hEs)
  set G : ℝ × ℝ → V := fun z => E (F z)
  have hGd : ContDiffAt ℝ ∞ G (t₀, 0) :=
    (hFE.self_of_nhds.comp (t₀, (0 : ℝ)) (hF _)).contDiffAt
  have hG₀ : G (t₀, 0) = p₀ := by
    simp only [G, hF₀]
    exact hΨ.localInverse_left_inv hΨ.localInverse_mem_target
  have hFG : ∀ᶠ z in 𝓝 (t₀, (0 : ℝ)), F z = Ψ (G z) := by
    have hFc : ContinuousAt F (t₀, 0) := hF.continuous.continuousAt
    filter_upwards [hFc.eventually (hF₀ ▸ hΨ.localInverse_eventuallyEq_right)] with z hz
    exact hz.symm
  have hder : ∀ᶠ z in 𝓝 (t₀, (0 : ℝ)), ∀ v : ℝ × ℝ,
      fderiv ℝ G z v = dE (F z) (modelDeriv F z v) := by
    filter_upwards [hFE] with z hz v
    exact DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans
      (mfderiv_comp z (hz.mdifferentiableAt (by simp)) ((hF z).mdifferentiableAt (by simp)))) v
  have h1 : ∀ᶠ z in 𝓝 (t₀, (0 : ℝ)), fderiv ℝ G z (1, 0) = k (G z) := by
    filter_upwards [hder, hFG, hGd.continuousAt.eventually (hG₀ ▸ hleft),
      hGd.continuousAt.eventually (hG₀ ▸ hX)] with z h2 h3 h4 h5
    rw [h2, hFX, h3, ← h5, h4]
  have h2 : ∀ᶠ t in 𝓝 t₀, q t = fderiv ℝ G (t, 0) (0, 1) := by
    have hi : ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) t₀ := by fun_prop
    filter_upwards [hi.eventually hder, hc.eventually (hc₀ ▸ hleft)] with t h3 h4
    rw [h3, ← hq, hFc, h4]
  exact hG₀ ▸ hasDerivAt_variation_of_eventually hGd (hG₀ ▸ hk) h1 h2

end EmbeddedContact.Ends
