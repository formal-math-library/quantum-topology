/-
Coordinates near a closed Reeb orbit that fit a frame of area one.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Ends.Winding
import Canon.Lemmas.EmbeddedContact.Stable.Contact
import Canon.FloerApplications.TaubesIsomorphism.EndOperator

/-!
# Tubes that fit a frame

Near a closed Reeb orbit on which the frame `(ψ, J ψ)` of the contact planes has area one there are
coordinates whose directions across the orbit are those of the frame.  In them the linearised flow
in the frame is the flow of the normal term.

## Main results

* `FarFloer.Taubes.exists_isTube_frame`: the coordinates.
* `FarFloer.Taubes.asymptoticPotential_eq`: the potential of the operator of the end.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}

/-- **Tubes that fit a frame** of area one. -/
theorem exists_isTube_frame [CompactSpace M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hT : 0 < T) (hγ : IsReebTrajectory α γ)
    (hp : Function.Periodic γ T)
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (γ t) ![ψ (γ t), J (γ t) (ψ (γ t))] = 1) :
    ∃ Ψ K, IsTube (complexStructure α J) γ T Ψ K ∧
      ∀ θ (h : ℂ), modelDeriv Ψ (θ, 0) (0, h) = frameVector J ψ (γ (T * θ)) h := by
  have hS := isStableStructure_of_isContactForm hα hJ
  have hγR : IsMIntegralCurve (I := 𝓡 3) γ (reebVector α) := by
    have h1 : reebVector α = Reeb.field hα :=
      funext fun x => Reeb.eq_field hα (EmbeddedContact.isReebVector_reebVector hα x)
    exact h1 ▸ Reeb.isMIntegralCurve_field hα hγ
  obtain ⟨Ψ, hΨ, hΨ1, hΨ0, hd⟩ := exists_curveCoordinates (M := M) (T := T)
    (Manifold.contMDiff_of_isMIntegralCurve hγR hS.contMDiff) hp isCompact_univ hψ
    (hS.contMDiff_complex hψ) (fun x hx => (hx trivial).elim) (fun x hx => (hx trivial).elim)
    (contDiff_const (c := (1 : ℝ))) fun _ => rfl
  simp only [one_smul] at hd
  obtain ⟨K, hK⟩ := exists_isTube_of_frame hS hT hγR hΨ hΨ1 hΨ0 (u := fun θ => ψ (Ψ (θ, 0)))
    (fun θ => hψα _) (fun θ => by rw [hΨ0]; exact h1 _) hd
  refine ⟨Ψ, K, hK, fun θ h => ?_⟩
  rw [← hΨ0]
  exact hd θ h

/-- The linearised flow in the frame is the flow of the normal term. -/
theorem hasDerivAt_framedFlow (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {x : M} (hψ : IsFrameOn α ψ (range fun t => φ t x))
    {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hK : IsTube (complexStructure α J) (fun t => φ t x) T Ψ K)
    (hd : ∀ θ (h : ℂ), modelDeriv Ψ (θ, 0) (0, h) = frameVector J ψ (φ (T * θ) x) h) :
    framedFlow α J ψ φ x (T * 0) = ContinuousLinearMap.id ℝ ℂ ∧
      ∀ t, HasDerivAt (fun t => framedFlow α J ψ φ x (T * t))
        (I • (normalTerm K t).comp (framedFlow α J ψ φ x (T * t))) t := by
  choose h h0 hh hf using hK.exists_flowDifferential_eq hα hφ (hφ.2.2 x)
  have hflow (t : ℝ) (z : ℂ) : framedFlow α J ψ φ x (T * t) z = h z t := by
    have h1 := hf z t
    rw [hd, hd, mul_zero, hφ.2.1] at h1
    rw [framedFlow_apply]
    exact (congrArg (frameCoord α J ψ (φ (T * t) x)) h1).trans
      (frameCoord_frameVector hα hJ hψ (mem_range_self (T * t)) _)
  have hflow' (t : ℝ) : framedFlow α J ψ φ x (T * t) =
      reCLM.smulRight (h 1 t) + imCLM.smulRight (h I t) := ContinuousLinearMap.ext fun z => by
    rw [← hflow, ← hflow]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, reCLM_apply, imCLM_apply]
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  refine ⟨ContinuousLinearMap.ext fun z => by rw [hflow, h0]; rfl, fun t => ?_⟩
  rw [funext hflow']
  refine (((ContinuousLinearMap.smulRightL ℝ ℂ ℂ reCLM).hasFDerivAt.comp_hasDerivAt t
    (hh 1 t)).add ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM).hasFDerivAt.comp_hasDerivAt t
      (hh I t))).congr_deriv (ContinuousLinearMap.ext fun z => ?_)
  have h1 : framedFlow α J ψ φ x (T * t) z = z.re • h 1 t + z.im • h I t := by
    rw [hflow']
    rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply, h1, map_add, map_smul]
  simp [mul_add, mul_left_comm]

/-- **The potential of the operator of an end** is the normal term in coordinates that fit the
frame. -/
theorem asymptoticPotential_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {x : M} (hψ : IsFrameOn α ψ (range fun t => φ t x))
    {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hK : IsTube (complexStructure α J) (fun t => φ t x) T Ψ K)
    (hd : ∀ θ (h : ℂ), modelDeriv Ψ (θ, 0) (0, h) = frameVector J ψ (φ (T * θ) x) h) (t : ℝ) :
    asymptoticPotential α J ψ φ x T t = normalTerm K t := by
  obtain ⟨h0, h1⟩ := hasDerivAt_framedFlow hα hJ hφ hψ hK hd
  have h2 := injective_flow hK.isTubeStructure.isSymmetricLoop h0 h1 t
  have h3 : (framedFlow α J ψ φ x (T * t)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h2)
      (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective h2)), rfl⟩
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := h3.bijective.2 z
  rw [asymptoticPotential, (h1 t).deriv]
  simp [h3.inverse_apply_self, mulI, ← mul_assoc]

end FarFloer.Taubes
