/-
Functions that vanish on a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeExistence
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.Nearby.ChartBounds
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold3.ReebFlow
import Canon.Lemmas.Topology.CommonBound

/-!
# Functions that vanish on a closed orbit

## Main results

* `EmbeddedContact.exists_orbitFunction`: a function that vanishes on a closed orbit and measures
  the distance from it.
* `EmbeddedContact.eventually_norm_mfderiv_reebVector_lt`: near the orbit such functions have small
  derivatives along the Reeb field.
-/

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {C : Set M}

/-- **Functions that vanish on a closed orbit**, with a right inverse of the derivative near the
orbit that is bounded, for a given map of the manifold to a vector space. -/
theorem exists_orbitFunction (hα : IsContactForm o α) (hC : C ∈ reebOrbits α) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : M → F} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) :
    ∃ P : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ P ∧ (∀ x ∈ C, P x = 0) ∧ ∃ B : ℝ, ∀ᶠ x in 𝓝ˢ C,
      ∃ L : ℂ →L[ℝ] Space, ∀ c, (show Space →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P x) (L c) = c ∧
        ‖(show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) ι x) (L c)‖ ≤ B * ‖c‖ := by
  obtain ⟨γ, T, hγ, rfl⟩ := id hC
  obtain ⟨φ, hφ⟩ := Reeb.exists_isReebFlow hα
  obtain ⟨ρ, Ψ, H, h, h0⟩ := exists_isContactTube hα hφ hγ
  obtain ⟨r, ⟨hr, hrρ⟩, hi⟩ := exists_forall_isInvertible_tubeDeriv hα h hγ.1
  have hb (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ r) : Function.Bijective (modelDeriv Ψ p) := by
    refine ⟨fun v w hvw => congrArg Prod.snd ((hi p hp).injective (a₁ := ((0 : ℝ), v))
      (a₂ := (0, w)) (Prod.ext rfl hvw)), fun w => ?_⟩
    obtain ⟨v, hv⟩ := (hi p hp).surjective (0, w)
    exact ⟨v.2, congrArg Prod.snd hv⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : ContDiff ℝ ∞ fun p : ℝ × ℂ => χ p.2 • p.2 :=
    (χ.contDiff.comp contDiff_snd).smul contDiff_snd
  obtain ⟨P, hP, hPΨ, -⟩ := exists_contMDiff_of_periodic hγ.1 hrρ h.contMDiffOn hb h.eq_iff
    hχ.contDiffOn (fun t z => rfl) fun p hp => by
      rw [χ.zero_of_le_dist (by simpa using hp.le), zero_smul]
  refine ⟨P, hP, ?_, (isCompact_of_mem_reebOrbits hα hC).exists_eventually_nhdsSet
    (p := fun B x => ∃ L : ℂ →L[ℝ] Space, ∀ c,
      (show Space →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P x) (L c) = c ∧
        ‖(show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) ι x) (L c)‖ ≤ B * ‖c‖)
    (fun x B B' hB ⟨L, hL⟩ => ⟨L, fun c => ⟨(hL c).1, (hL c).2.trans (by gcongr)⟩⟩) ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [← h0, hPΨ _ (h.norm_axis_lt t), smul_zero]
  rintro _ ⟨t, rfl⟩
  have hΨ {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p := h.contMDiffAt hp
  have hp (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), ‖p.2‖ < ε :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  have hιΨ : ContDiffAt ℝ ∞ (fun p => ι (Ψ p)) (t, 0) :=
    ((hι _).comp _ (hΨ (h.norm_axis_lt t))).contDiffAt
  refine ⟨‖fderiv ℝ (fun p => ι (Ψ p)) (t, 0)‖ + 1, ?_⟩
  rw [← h0, ← (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ((hp ρ h.radius_pos).mono fun _ => hΨ)
    (h.bijective_modelDeriv hα t)).map_nhds_eq', eventually_map]
  filter_upwards [hp (r / 2) (half_pos hr), (hιΨ.fderiv_right (m := ∞)
    le_rfl).continuousAt.norm.eventually_lt_const (lt_add_one _)] with p h1 h2
  have h3 : ‖p.2‖ < ρ := (h1.trans (half_lt_self hr)).trans hrρ
  have h4 := ((hΨ h3).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨(modelDeriv Ψ p).comp (.inr ℝ ℝ ℂ), fun c => ⟨?_, ?_⟩⟩
  · have h5 : P ∘ Ψ =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h1] with q hq
      have hq' : ‖q.2‖ < r / 2 := hq
      rw [Function.comp_apply, hPΨ q (hq'.trans ((half_lt_self hr).trans hrρ)),
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hq'.le), one_smul]
    have h6 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (P ∘ Ψ) p (ContinuousLinearMap.snd ℝ ℝ ℂ) :=
      (hasFDerivAt_snd.congr_of_eventuallyEq h5).hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique
      (((hP _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p h4) h6) ((0 : ℝ), c)
  · have h5 := (((hι _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p h4).mfderiv
    rw [mfderiv_eq_fderiv] at h5
    refine (congrArg (fun L : ℝ × ℂ →L[ℝ] F => ‖L (0, c)‖) h5).symm.le.trans
      ((fderiv ℝ (ι ∘ Ψ) p).le_of_opNorm_le_of_le h2.le ?_)
    simp

omit [T2Space M] [CompactSpace M] in
/-- **Functions that vanish on a closed orbit** have small derivatives along the Reeb field near the
orbit. -/
theorem eventually_norm_mfderiv_reebVector_lt (hα : IsContactForm o α) (hC : C ∈ reebOrbits α)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : M → F}
    (hP : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ P) (h0 : ∀ x ∈ C, P x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝ˢ C,
      ‖(show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) P x) (reebVector α x)‖ < δ := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  have h1 : reebVector α = Reeb.field hα :=
    funext fun x => Reeb.eq_field hα (isReebVector_reebVector hα x)
  have h2 := (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply isOpen_univ hP.contMDiffOn
    (Reeb.contMDiff_reebField hα).contMDiffOn)).continuous.norm
  refine mem_nhdsSet_iff_forall.2 ?_
  rintro _ ⟨t, rfl⟩
  rw [h1]
  refine h2.continuousAt.eventually_lt_const ?_
  have h3 := ((hP _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (Reeb.isMIntegralCurve_field hα hγ.2.1 t)
  have h4 : P ∘ γ = fun _ => 0 := funext fun t => h0 _ (mem_range_self t)
  rw [h4] at h3
  have h5 : (show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) P (γ t)) (Reeb.field hα (γ t)) = 0 :=
    (congrArg (show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) P (γ t)) (one_smul ℝ _).symm).trans
      (DFunLike.congr_fun (hasMFDerivAt_unique h3 (hasMFDerivAt_const 0 t)) (1 : ℝ))
  exact (congrArg norm h5).trans_lt (norm_zero.trans_lt hδ)

end EmbeddedContact
