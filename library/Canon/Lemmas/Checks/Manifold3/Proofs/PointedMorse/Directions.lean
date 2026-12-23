/-
The directions in which the points of a circle on a level come from a minimum.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.LowSystem
import Canon.Lemmas.Links2.Proofs.Morse.BasinChart
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Directions of a circle on a level

The flow of a gradient-like field carries a circle on a level of the function down to a minimum.
In the coordinates of its basin the points of the circle come from the minimum along rays, and the
directions of these rays are a smoothly embedded circle on the sphere.

## Main results

* `Checks.MorseDiagrams.field_eq_differential`: the field where the flow is the radial one.
* `Checks.MorseDiagrams.flow_eq_exp_smul`: the flow where the field is the radial one.
* `Checks.MorseDiagrams.isSmoothEmbedding_sphereDir`: the directions are embedded.
-/

noncomputable section

open Set Function Filter Canon
open Manifold (IsSmoothEmbedding isSmoothEmbedding_of_injective_mfderiv)
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

/-- A vector which does not change the direction is radial. -/
private theorem exists_eq_smul {n : ℕ} {z v : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0)
    (h : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖⁻¹ • y) z v = 0) :
    ∃ b : ℝ, v = b • z := by
  have h1 := ((contDiffAt_norm ℝ hz).differentiableAt (n := 1) one_ne_zero).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖⁻¹ • y) z :=
    (h1.differentiableAt.inv (norm_ne_zero_iff.2 hz)).smul differentiableAt_id
  have h3 := (h1.smul h2.hasFDerivAt).congr_of_eventuallyEq (f₁ := id) (by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    exact (smul_inv_smul₀ (norm_ne_zero_iff.2 hy) y).symm)
  have h4 := DFunLike.congr_fun ((hasFDerivAt_id z).unique h3) v
  refine ⟨fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) z v * ‖z‖⁻¹, ?_⟩
  simpa [h, smul_smul] using h4

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- Where an embedding of Euclidean space turns dilations into a flow, it carries the radial field
to the field of the flow. -/
theorem field_eq_differential (hφ : IsFlowOf φ X) {e : EuclideanSpace ℝ (Fin n) → M}
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) {y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), φ t (e y) = e (Real.exp t • y)) :
    X (e y) = differential (𝓡 n) (𝓡 n) e y y := by
  have h1 := hφ.isIntegralCurve (e y) 0
  have h2 : HasDerivAt (fun t : ℝ => Real.exp t • y) y 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const y
  have h3 : HasMFDerivAt (𝓡 n) (𝓡 n) e (Real.exp 0 • y) (mfderiv (𝓡 n) (𝓡 n) e y) := by
    rw [Real.exp_zero, one_smul]
    exact ((he y).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h1
    ((h3.comp (0 : ℝ) h2.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h)) (1 : ℝ)
  have h5 : X (e y) = (1 : ℝ) • X (φ 0 (e y)) := by rw [hφ.map_zero, one_smul]
  exact h5.trans (h4.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) e y) (one_smul ℝ y)))

/-- Along a ray on which an embedding of Euclidean space carries the radial field to a field, the
flow of this field is the radial one. -/
theorem flow_eq_exp_smul [T2Space M] (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {e : EuclideanSpace ℝ (Fin n) → M} (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e)
    {y : EuclideanSpace ℝ (Fin n)} (h : ∀ t, X (e (Real.exp t • y)) =
      differential (𝓡 n) (𝓡 n) e (Real.exp t • y) (Real.exp t • y)) (t : ℝ) :
    φ t (e y) = e (Real.exp t • y) := by
  have hc : IsMIntegralCurve (I := 𝓡 n) (fun t : ℝ => e (Real.exp t • y)) fun x => X x := by
    intro s
    have h1 := ((he (Real.exp s • y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((Real.hasDerivAt_exp s).smul_const y).hasFDerivAt.hasMFDerivAt
    refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact (congrArg (mfderiv (𝓡 n) (𝓡 n) e (Real.exp s • y)) (one_smul ℝ _)).trans
      ((h s).symm.trans (one_smul ℝ _).symm)
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hX.of_le (by simp)) (hφ.isIntegralCurve (e y)) hc (by simp [hφ.map_zero])) t

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M}
  {E : EuclideanSpace ℝ (Fin 3) → M} {p : M} {γ : Circle → M} {r : ℝ}

/-- The directions in which a circle on a level comes from a minimum are an embedded circle. -/
theorem isSmoothEmbedding_sphereDir [T2Space M] (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hX : IsGradientLike f X) (hφ : IsFlowOf φ X) (hE : IsBasinMap φ p E) (hr : f p ≠ r)
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ) (hγr : ∀ u, f (γ u) = r) (hγE : ∀ u, γ u ∈ range E) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ fun u => sphereDir (m := 2) (invFun E (γ u)) := by
  set y : Circle → EuclideanSpace ℝ (Fin 3) := fun u => invFun E (γ u) with hy
  have hEy : ∀ u, E (y u) = γ u := fun u => invFun_eq (hγE u)
  have hy0 : ∀ u, y u ≠ 0 := fun u h => hr (by rw [← hγr u, ← hEy, h, hE.map_zero])
  have hys : ContMDiff (𝓡 1) (𝓡 3) ∞ y := fun u =>
    (hE.isLocalDiffeomorphAt_invFun (hγE u)).contMDiffAt.comp u (hγ.contMDiff u)
  have hνs : ContMDiff (𝓡 1) (𝓡 2) ∞ fun u => sphereDir (m := 2) (y u) := fun u =>
    (contMDiffAt_sphereDir (m := 2) (hy0 u)).comp u (hys u)
  have hnc : ∀ u, ¬IsCriticalPoint (𝓡 3) f (γ u) := fun u hc => by
    have h := hE.mem_range_iff.1 (hγE u)
    simp only [hX.flow_eq_self hφ hc] at h
    exact hr (by rw [← hγr u, tendsto_nhds_unique h tendsto_const_nhds])
  refine isSmoothEmbedding_of_injective_mfderiv (by simp) hνs (fun u u' h => ?_) fun u => ?_
  · have h1 : 0 < ‖y u'‖ * ‖y u‖⁻¹ :=
      mul_pos (norm_pos_iff.2 (hy0 u')) (inv_pos.2 (norm_pos_iff.2 (hy0 u)))
    have h2 : y u' = Real.exp (Real.log (‖y u'‖ * ‖y u‖⁻¹)) • y u := by
      rw [Real.exp_log h1, mul_smul, ← coe_sphereDir (m := 2) (hy0 u), h]
      exact (norm_smul_sphereDir (m := 2) (y u')).symm
    have h3 : γ u' = φ (Real.log (‖y u'‖ * ‖y u‖⁻¹)) (γ u) := by
      rw [← hEy u', ← hEy u, ← hE.map_exp_smul, ← h2]
    have h4 := (hX.strictMono_height hφ hf (hnc u)).injective
      (show f (φ (Real.log (‖y u'‖ * ‖y u‖⁻¹)) (γ u)) = f (φ 0 (γ u)) by
        rw [← h3, hφ.map_zero, hγr, hγr])
    rw [h4, hφ.map_zero] at h3
    exact hγ.isEmbedding.injective h3.symm
  · refine (injective_iff_map_eq_zero (mfderiv (𝓡 1) (𝓡 2)
      (fun u => sphereDir (m := 2) (y u)) u)).2 fun w hw => ?_
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hyd := (hys.mdifferentiable (by simp) u).hasMFDerivAt
    have hN : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖⁻¹ • z) (y u) :=
      (((contDiffAt_norm ℝ (hy0 u)).differentiableAt (n := 1) one_ne_zero).inv
        (norm_ne_zero_iff.2 (hy0 u))).smul differentiableAt_id
    have h1 := ((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin (2 + 1)))
      (n := 2)).mdifferentiable (by simp) (sphereDir (m := 2) (y u))).hasMFDerivAt.comp u
        (hνs.mdifferentiable (by simp) u).hasMFDerivAt
    have h2 := (hN.hasFDerivAt.hasMFDerivAt.comp u hyd).congr_of_eventuallyEq
      (Eventually.of_forall fun u => coe_sphereDir (m := 2) (hy0 u))
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) w
    obtain ⟨b, hb⟩ := exists_eq_smul (hy0 u) (h3.trans ((congrArg (mfderiv (𝓡 2) (𝓡 (2 + 1))
      (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin (2 + 1))) (sphereDir (m := 2) (y u)))
        hw).trans (ContinuousLinearMap.map_zero _)))
    have h4 := ((hE.isLocalDiffeomorph (y u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u hyd
    have h5 : mfderiv (𝓡 1) (𝓡 3) γ u w = b • X (γ u) := by
      rw [← hEy u, field_eq_differential hφ hE.isLocalDiffeomorph
        (Eventually.of_forall fun t => (hE.map_exp_smul t (y u)).symm),
        (h4.congr_of_eventuallyEq (Eventually.of_forall fun u => (hEy u).symm)).mfderiv]
      exact (congrArg (mfderiv (𝓡 3) (𝓡 3) E (y u)) hb).trans (map_smul _ _ _)
    have h6 := ((hf.mdifferentiable (by simp) (γ u)).hasMFDerivAt.comp u
      (hγ.contMDiff.mdifferentiable (by simp) u).hasMFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hγr u).symm)
    have h7 : b * differential (𝓡 3) 𝓘(ℝ, ℝ) f (γ u) (X (γ u)) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← h5]
      exact (DFunLike.congr_fun (hasMFDerivAt_unique (hasMFDerivAt_const r u) h6) w).symm
    rw [(mul_eq_zero.1 h7).resolve_right (hX.2.1 _ (hnc u)).ne', zero_smul] at h5
    exact hγ.isImmersion.injective_mfderiv (by simp) u
      (h5.trans (ContinuousLinearMap.map_zero _).symm)

end Checks.MorseDiagrams
