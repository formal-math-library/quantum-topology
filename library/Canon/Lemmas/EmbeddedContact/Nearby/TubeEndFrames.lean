/-
The frames and the planes of holomorphic curves at their ends in tubes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TubeDiscs
import Canon.Lemmas.EmbeddedContact.Nearby.TubeEnd

/-!
# Frames at an end in a tube

A framed holomorphic curve has at each puncture an end at a closed orbit. In a tube about the orbit
the planes of graphs of small functions over the curve converge to those of the cylinder.

## Main results

* `EmbeddedContact.IsTubeEnd.isEnd`: the ends at closed orbits.
* `EmbeddedContact.IsTubeEnd.contDiff_frame`: the frames in the tube.
* `EmbeddedContact.IsTubeEnd.exists_tubePlanes`: the planes of graphs.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Function
open Manifold (IsLocalAddition)
open Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {τ ρ θ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
  {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space}
  {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {E : TangentBundle (𝓡 3) M → M} {p : v.Domain} {m : ℕ} {u : ℝ → ℂ}

/-- The ends of a framed curve in tubes are ends at the closed orbits. -/
theorem IsTubeEnd.isEnd [T2Space M] (h : IsTubeEnd α J v σ e Ψ (m * τ) θ u p)
    (hΨ : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ) (hp : p ∈ v.punctures) :
    v.IsEnd α p (σ p) (range fun t => Ψ (t, 0)) m := by
  obtain ⟨hW, ψ, k, b, hψ, -⟩ := h
  obtain ⟨C, m', ⟨hm', γ, T, c, hγ, -, hh, hW'⟩, -⟩ := hψ.exists_isEnd p hp
  have he (t : ℝ) : Ψ (m * τ * t + θ, 0) = γ (c + m' * T * t) :=
    Parametrisation.eq_of_eventually_mem (fun W hw => (hW W hw).mono fun r hr => hr t)
      fun W hw => (hW' W hw).mono fun r hr => hr t
  have hm : 0 < m := by
    rcases m.eq_zero_or_pos with rfl | hm
    · have h0 : m' * T ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hm'.ne') hγ.1.ne'
      have h1 (s : ℝ) : γ s = Ψ (θ, 0) := by
        have h2 := he ((s - c) / (m' * T))
        rw [mul_div_cancel₀ _ h0, add_sub_cancel] at h2
        simpa using h2.symm
      have h2 := hγ.2.2.2 ⟨le_rfl, hγ.1⟩ ⟨(half_pos hγ.1).le, half_lt_self hγ.1⟩
        ((h1 0).trans (h1 (T / 2)).symm)
      exact absurd h2 (half_pos hγ.1).ne
    · exact hm
  exact ⟨hm, fun t => Ψ (t, 0), τ, θ, hΨ.isReebOrbit hτ, rfl, hh, fun W hw =>
    (hW W hw).mono fun r hr t => by simpa only [add_comm] using hr t⟩

variable [CompactSpace M] [T2Space M] (h : IsTubeEnd α J v σ e Ψ (m * τ) θ u p)
  (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hv : IsFramedCurve α J v σ l e Y T A) (hΨ : IsContactTube α τ ρ Ψ H) (hτ : 0 < τ)
  (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w)) (hp : p ∈ v.punctures)

include h hα hn hJ hv hΨ hτ hΨJ hp

/-- The frame of an end in a tube turns smoothly. -/
theorem IsTubeEnd.contDiff_frame : ContDiff ℝ ∞ u ∧ Periodic u 1 ∧ ∀ t, ‖u t‖ = 1 := by
  have hi := h.isEnd hΨ hτ hp
  obtain ⟨-, ψ, k, b, hψ, hframe, hbψ, hu⟩ := h
  obtain ⟨b', hb', hbp, hbψ'⟩ := hΨ.exists_axisField hα hψ.contMDiff hψ.contact_apply
  obtain rfl : b' = b := funext fun t => congrArg Prod.snd
    ((hΨ.bijective_modelDeriv hα t).1 ((hbψ' t).trans (hbψ t).symm))
  obtain ⟨-, hb1, -⟩ := exists_eq_framedLoop hα hn hJ hv hΨ hτ hΨJ hψ hframe hb' hbψ hp hi
  obtain rfl := funext hu
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · exact (hb'.comp (by fun_prop)).mul
      ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp
  · have h1 : m * τ * (t + 1) + θ = m * τ * t + θ + m * τ := by ring
    have h2 : (2 * Real.pi * k p * (t + 1 : ℝ) * I : ℂ) =
        2 * Real.pi * k p * t * I + k p * (2 * Real.pi * I) := by
      push_cast
      ring
    simp only [h1, h2, hbp.nat_mul m _, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  · rw [norm_mul, hb1, one_mul, norm_exp]
    simp

/-- **The planes of a graph at an end**, in the tube: if the function tends to zero, then they
converge to those of the cylinder. -/
theorem IsTubeEnd.exists_tubePlanes (hE : IsLocalAddition E) {f : v.Domain → ℂ}
    (hf : Tendsto f (𝓝[≠] p) (𝓝 0)) (t : ℝ) :
    let F := 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t)
    ∃ (Q : v.Domain → ℝ × ℂ) (G : v.Domain → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ),
      Tendsto Q F (𝓝 (m * τ * t + θ, 0)) ∧
      Tendsto G F (𝓝 (cylinderFrame ((m * τ : ℝ) * exp (2 * Real.pi * l p * t * I)) (u t))) ∧
      ∀ᶠ z in F, ((constantMove α J E v e (f z)).map z).2 = Ψ (Q z) ∧
        ∀ a, normalDeriv α J E v e Y z (f z) a = tubeDeriv 1 Ψ (Q z) (G z a) := by
  intro F
  have hi := h.isEnd hΨ hτ hp
  obtain ⟨hW, ψ, k, b, hψ, hframe, hbψ, hu⟩ := h
  obtain ⟨C, Q, G, hQG⟩ := exists_tubeDiscs hα hn hJ hE hv hΨ hτ hΨJ hψ hframe hbψ hp hi hW t
  have h1 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z in F, (((constantMove α J E v e (f z)).map z).2 =
        Ψ (Q z (f z)) ∧ ∀ a, normalDeriv α J E v e Y z (f z) a =
          tubeDeriv 1 Ψ (Q z (f z)) (G z (f z) a)) ∧ ‖Q z (f z) - (m * τ * t + θ, 0)‖ ≤ ε ∧
      ‖G z (f z) - cylinderFrame ((m * τ : ℝ) * exp (2 * Real.pi * l p * t * I)) (u t)‖ ≤ ε := by
    obtain ⟨κ, hκ, h1⟩ := hQG ε hε
    filter_upwards [h1, (hf.mono_left inf_le_left).norm.eventually_lt_const
      (norm_zero.trans_lt hκ)] with z h2 h3
    obtain ⟨h4, h5, h6, -⟩ := h2 _ h3
    exact ⟨h4, h5, hu t ▸ h6⟩
  refine ⟨fun z => Q z (f z), fun z => G z (f z), Metric.tendsto_nhds.2 fun ε hε => ?_,
    Metric.tendsto_nhds.2 fun ε hε => ?_, (h1 1 one_pos).mono fun z hz => hz.1⟩
  · filter_upwards [h1 _ (half_pos hε)] with z hz
    rw [dist_eq_norm]
    exact hz.2.1.trans_lt (half_lt_self hε)
  · filter_upwards [h1 _ (half_pos hε)] with z hz
    rw [dist_eq_norm]
    exact hz.2.2.trans_lt (half_lt_self hε)

end EmbeddedContact
