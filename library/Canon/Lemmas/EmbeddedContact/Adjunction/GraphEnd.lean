/-
Ends of holomorphic curves as graphs near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Ends.Covers
import Canon.Lemmas.EmbeddedContact.Ends.CurveEnds
import Canon.Lemmas.EmbeddedContact.Ends.LoopFlow
import Canon.Lemmas.EmbeddedContact.Ends.Nondegenerate
import Canon.Lemmas.EmbeddedContact.Ends.Sheets
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.EmbeddedContact.Ends.TubeTurned

/-!
# Ends of curves are graphs

Near a puncture a holomorphic curve is a half-cylinder close to a cover of a closed orbit.  In the
coordinates of a tube about the orbit it is the graph of a function that decays exponentially.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.exists_isGraphEnd`: ends are graphs.
* `EmbeddedContact.IsFramedTube.exists_flow`: the linearised flow for the ends of one sign.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M}
  {p : u.Domain} {γ : ℝ → M} {T : ℝ} {Ψ : ℝ × ℂ → M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {a : ℕ}

/-- Structures that are pulled back twice. -/
theorem Ends.pulledBack_pulledBack (c d : ℤ) :
    Ends.pulledBack c (Ends.pulledBack d K) = Ends.pulledBack (d * c) K := by
  funext p
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [Ends.pulledBack_apply, Ends.stretch_apply]
  push_cast
  simp only [mul_assoc, mul_inv]
  ext <;> simp [mul_comm, mul_left_comm]

/-- The covers of a nondegenerate orbit, for the ends of one sign. -/
theorem IsFramedTube.injective_loopOperator [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hΨ : IsFramedTube α J ψ γ T Ψ K) (σ : ℤˣ) (ha : 0 < a)
    (hK : Ends.IsTubeStructure (Ends.pulledBack a (Ends.pulledBack σ K))) :
    Function.Injective (Ends.loopOperator hK.isSymmetricLoop) := by
  have hKσ := Ends.isTubeStructure_pulledBack hΨ.isTube.isTubeStructure σ.ne_zero
  refine Ends.injective_loopOperator_turned σ (fun θ => ?_) _ _ (Ends.injective_loopOperator hα hn
    (mul_pos (Nat.cast_pos.2 ha) hΨ.isReebOrbit.1) hΨ.isReebOrbit.2.1 (hΨ.isTube.cover ha))
  rw [Ends.normalTerm_pulledBack hKσ, Ends.normalTerm_pulledBack hΨ.isTube.isTubeStructure,
    Ends.normalTerm_pulledBack hΨ.isTube.isTubeStructure, smul_comm]
  push_cast
  rw [mul_left_comm]

/-- The linearised flow for the ends of one sign at a nondegenerate orbit. -/
theorem IsFramedTube.exists_flow [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hΨ : IsFramedTube α J ψ γ T Ψ K) (σ : ℤˣ) :
    ∃ Φ : ℝ → ℂ →L[ℝ] ℂ, Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧
      (∀ t, HasDerivAt Φ (Complex.I • (Ends.normalTerm (Ends.pulledBack σ K) t).comp (Φ t)) t) ∧
      ∀ k : ℕ, 0 < k → ∀ v, Φ k v = v → v = 0 := by
  have hσ := Ends.isTubeStructure_pulledBack hΨ.isTube.isTubeStructure σ.ne_zero
  obtain ⟨Φ, h0, hΦ⟩ := Ends.exists_linearFlow hσ.isSymmetricLoop.contDiff.continuous
  refine ⟨Φ, h0, hΦ, fun k hk v hv => ?_⟩
  have hkσ := Ends.isTubeStructure_pulledBack hσ (Nat.cast_ne_zero.2 hk.ne' : (k : ℤ) ≠ 0)
  have h3 := Ends.finrank_ker_loopOperator (Φ := fun t => Φ (k * t)) hkσ.isSymmetricLoop
    (by simp [h0]) (Ends.hasDerivAt_flow_pulledBack hσ hΦ k)
  rw [LinearMap.ker_eq_bot.2 (hΨ.injective_loopOperator hα hn σ hk hkσ), finrank_bot, eq_comm,
    Submodule.finrank_eq_zero] at h3
  exact (Submodule.mem_bot ℝ).1 (h3 ▸ (show Φ (k * 1) v = v by rw [mul_one, hv]))

/-- **Ends of curves are graphs** in the coordinates of a tube about the orbit. -/
theorem Parametrisation.IsCurve.exists_isGraphEnd [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (hΨ : IsFramedTube α J ψ γ T Ψ K) {σ : ℤˣ} (he : u.IsEnd α p σ (range γ) a) :
    ∃ h, IsGraphEnd T Ψ K u p σ a h := by
  obtain ⟨-, hu1, -, hu2, hu3, hu4, -⟩ := id hu
  obtain ⟨s₀, t₀, hv⟩ := Ends.exists_isEndMap hα hJ hu3 hu4 he hΨ.isReebOrbit rfl
  have ha : 0 < a := he.1
  have hK := Ends.isTubeStructure_pulledBack (Ends.isTubeStructure_pulledBack
    hΨ.isTube.isTubeStructure σ.ne_zero) (Nat.cast_ne_zero.2 ha.ne' : (a : ℤ) ≠ 0)
  obtain ⟨s₁, w, hw, hvw⟩ := ((hΨ.isTube.turned σ).cover ha).exists_isHalfCylinder
    (mul_pos (Nat.cast_pos.2 ha) hΨ.isReebOrbit.1) hv
  obtain ⟨h, hh, δ, hδ, hd⟩ := hw.exists_isSheet hK (hΨ.injective_loopOperator hα hn σ ha hK)
  refine ⟨h, ha, ⟨δ, hδ, hd⟩, s₁, t₀, w, Ends.pulledBack_pulledBack (K := K) _ _ ▸ hw, hh,
    fun z hz => ?_⟩
  have h1 := Prod.ext_iff.1 (hvw z hz)
  exact Prod.ext ((Ends.unit_mul_unit_mul σ _).symm.trans (congrArg _ h1.1)) h1.2

end EmbeddedContact
