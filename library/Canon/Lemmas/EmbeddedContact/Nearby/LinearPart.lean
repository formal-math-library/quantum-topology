/-
The linear part of the almost complex structure of a contact form near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Canon.Lemmas.EmbeddedContact.Nearby.TubeChange
import Canon.Lemmas.EmbeddedContact.Stable.Contact

/-!
# The linear part near a closed orbit

In coordinates near a closed orbit in which the contact form is `(1 - H) dt + (x dy - y dx) / 2` the
complex structure of the contact planes may be anything off the orbit.  The term of order zero in
the equation of the curves close to the cylinder over the orbit does not depend on it: this term is
the Hessian of `H`.

## Main result

* `EmbeddedContact.normalTerm_tubeStructure`: the term of order zero.
-/

open Complex FarFloer.Taubes Filter Manifold3 Topology
open EmbeddedContact.Ends EmbeddedContact.Flat
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {τ ρ : ℝ} {Ψ : ℝ × ℂ → M}
  {H : ℝ × ℂ → ℝ}

/-- **The linear part** of the almost complex structure of a contact form near a closed orbit. -/
theorem normalTerm_tubeStructure (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hΨ : IsContactTube α τ ρ Ψ H) (hΨJ : ∀ (t : ℝ) (w : ℂ),
      J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w)) :
    normalTerm (tubeStructure (complexStructure α J) Ψ) = hessian H := by
  funext t
  refine ContinuousLinearMap.ext fun w => ?_
  set K := tubeStructure (complexStructure α J) Ψ
  have hD (p : ℝ × ℂ) (hp : Function.Bijective (modelDeriv Ψ p)) :
      (tubeDeriv 1 Ψ p).IsInvertible := isInvertible_tubeDeriv fun v v' h => by
    rw [tubeDeriv_apply, tubeDeriv_apply, one_mul, one_mul, Prod.ext_iff] at h
    exact Prod.ext h.1 (hp.1 h.2)
  have h0 := hΨ.bijective_modelDeriv hα t
  have hK : HasFDerivAt K (fderiv ℝ K (t, 0)) (t, 0) :=
    ((contDiffAt_tubeStructure (isStableStructure_of_isContactForm hα hJ).contDiffOn_chartStructure
      hΨ.contMDiffOn (hΨ.norm_axis_lt t) (hD _ h0)).differentiableAt (by simp)).hasFDerivAt
  have hr := hasFDerivAt_reebField hΨ.contDiff hΨ.apply_zero hΨ.fderiv_zero t
  -- the structure takes the Reeb vector to minus the height
  have hX (x : M) (v : Space) : complexStructure α J x (0, v) = (-contactCovector α x v, J x v) :=
    Prod.ext rfl ((congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _))
  have h1 : (fun p => K p (0, reebField H p)) =ᶠ[𝓝 (t, 0)] fun _ => (-1, 0, 0) := by
    filter_upwards [hΨ.eventually_modelDeriv hα t, hr.continuousAt.fst.eventually_ne (y := 0)
      (by simp [reebField, hΨ.apply_zero]), (continuous_snd.norm.continuousAt).eventually_lt
        continuousAt_const (hΨ.norm_axis_lt t)] with p hp hp0 hpρ
    have h1 := hΨ.bijective_mfderiv hpρ (hα.1.differentiableWithinAt _)
      fun h => hp0 (by rw [reebField, h, inv_zero, zero_smul, Prod.fst_zero])
    have hR : IsReebVector α (Ψ p) (modelDeriv Ψ p (reebField H p)) :=
      hp ▸ (Reeb.existsUnique_isReebVector hα (Ψ p)).choose_spec.1
    refine (hD p h1).inverse_apply_eq.2 ?_
    change complexStructure α J (Ψ p) (tubeDeriv 1 Ψ p (0, reebField H p)) = _
    rw [tubeDeriv_apply, tubeDeriv_apply, mul_zero, hX, contactCovector_apply, hR.1, one_mul,
      Prod.mk_zero_zero, map_zero]
    exact Prod.ext rfl (hJ.2.1 _ _ hR)
  have h2 (z : ℂ) : K (t, 0) (0, 0, z) = (0, 0, I * z) := by
    refine (hD _ h0).inverse_apply_eq.2 ?_
    change complexStructure α J (Ψ (t, 0)) (tubeDeriv 1 Ψ (t, 0) (0, 0, z)) = _
    rw [tubeDeriv_apply, tubeDeriv_apply, mul_zero, hX, contactCovector_apply]
    refine Prod.ext (neg_eq_zero.2 ((hΨ.form_apply (t, 0) (0, z) (hΨ.norm_axis_lt t)).trans ?_))
      (hΨJ t z)
    simp
  have h3 := (hK.clm_apply ((hasFDerivAt_const (0 : ℝ) (t, (0 : ℂ))).prodMk hr)).unique
    ((hasFDerivAt_const (-1, 0, 0) (t, (0 : ℂ))).congr_of_eventuallyEq h1)
  have h4 : (K (t, 0) (0, 0, I * hessian H t w)).2.2 +
      (fderiv ℝ K (t, 0) (0, w) (0, reebField H (t, 0))).2.2 = 0 := by
    simpa using congrArg (fun v => v.2.2) (DFunLike.congr_fun h3 (0, w))
  have h5 : reebField H (t, 0) = (1, 0) := by
    simp [reebField, hΨ.apply_zero, gradient_axis hΨ.contDiff (hΨ.fderiv_zero t)]
  rw [h2, h5] at h4
  change (fderiv ℝ K (t, 0) (0, w) (0, 1, 0)).2.2 = _
  linear_combination h4 - hessian H t w * I_mul_I

end EmbeddedContact
