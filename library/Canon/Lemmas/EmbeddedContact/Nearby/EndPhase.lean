/-
The normal operator of an end in a tube about a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TubeEndFrames

/-!
# The normal operator of an end in a tube

The phase and the frame of an end in a tube about a closed orbit determine the limit of the normal
operator.

## Main result

* `EmbeddedContact.IsTubeEnd.exists_eq_framedLoop`: the limit of the normal operator.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {τ ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
  {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space}
  {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {p : v.Domain}
  {m : ℕ} {θ : ℝ} {u : ℝ → ℂ}

/-- **The limit of the normal operator** at an end in a tube. -/
theorem IsTubeEnd.exists_eq_framedLoop [CompactSpace M] [T2Space M]
    (he : IsTubeEnd α J v σ e Ψ (m * τ) θ u p) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : IsFramedCurve α J v σ l e Y T A) (h : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ)
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w)) (hp : p ∈ v.punctures) :
    ∃ (ψ : (x : M) → TangentSpace (𝓡 3) x) (k : v.Domain → ℤ) (b : ℝ → ℂ),
      IsEndFrame α J v σ ψ ∧ IsLineFrame α J ψ v (normalPart α J v) σ k e ∧ ContDiff ℝ ∞ b ∧
      Function.Periodic b τ ∧ (∀ t, ‖b t‖ = 1) ∧
      (∀ t, modelDeriv Ψ (t, 0) (0, b t) = ψ (Ψ (t, 0))) ∧
      (u = fun t => b (m * τ * t + θ) * exp (2 * Real.pi * k p * t * I)) ∧
      A p = framedLoop (m * τ) θ u (hessian H) := by
  have hi := he.isEnd h hτ hp
  obtain ⟨hW, ψ, k, b, hψ, hframe, hbψ, hu⟩ := he
  have hb : ContDiff ℝ ∞ b ∧ Function.Periodic b τ := by
    obtain ⟨b', hb', hb'p, hb'ψ⟩ := h.exists_axisField hα hψ.contMDiff hψ.contact_apply
    obtain rfl : b' = b := funext fun t => (Prod.ext_iff.1 ((h.bijective_modelDeriv hα t).1
      ((hb'ψ t).trans (hbψ t).symm))).2
    exact ⟨hb', hb'p⟩
  obtain ⟨θ', hb1, hW', hA⟩ := EmbeddedContact.exists_eq_framedLoop hα hn hJ hv h hτ hΨJ hψ hframe
    hb.1 hbψ hp hi
  refine ⟨ψ, k, b, hψ, hframe, hb.1, hb.2, hb1, hbψ, funext hu, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, θ' = θ + j * τ := by
    have h1 := Parametrisation.eq_of_eventually_mem (fun W hw => (hW W hw).mono fun r hr => hr 0)
      fun W hw => (hW' W hw).mono fun r hr => hr 0
    simpa using ((h.eq_iff _ _ (h.norm_axis_lt _) (h.norm_axis_lt _)).1 h1).2
  have h1 (t : ℝ) : m * τ * t + θ' = m * τ * t + θ + j * τ := by rw [hj, add_assoc]
  rw [hA, funext hu]
  unfold framedLoop
  simp only [h1, hb.2.int_mul j _, (periodic_hessian h.periodic).int_mul j _]

end EmbeddedContact
