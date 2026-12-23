/-
Coordinates near a closed Reeb orbit that fit a section of the contact planes.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Stable.Contact

/-!
# Framed tubes

Near a closed Reeb orbit there are coordinates for which the first normal direction is that of a
given section of the contact planes without zeros on the orbit.

## Main results

* `EmbeddedContact.exists_isFramedTube`: the coordinates.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **Framed tubes exist.** -/
theorem exists_isFramedTube [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T)
    (h0 : ∀ t, ψ (γ t) ≠ 0) : ∃ Ψ K, IsFramedTube α J ψ γ T Ψ K := by
  have hγR : IsMIntegralCurve (I := 𝓡 3) γ (FarFloer.Taubes.reebVector α) := by
    have h1 : FarFloer.Taubes.reebVector α = Reeb.field hα :=
      funext fun x => Reeb.eq_field hα (isReebVector_reebVector hα x)
    exact h1 ▸ Reeb.isMIntegralCurve_field hα hγ.2.1
  obtain ⟨Ψ, K, hΨ, h⟩ := Ends.exists_isTube (isStableStructure_of_isContactForm hα hJ) hγ.1 hγR
    hγ.2.2.1 hψ hψα h0
  exact ⟨Ψ, K, hγ, hΨ, h⟩

/-- The coordinates of a cover fit the section as well. -/
theorem IsFramedTube.exists_smul_cover {γ : ℝ → M} {T : ℝ} {Ψ : ℝ × ℂ → M}
    {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hΨ : IsFramedTube α J ψ γ T Ψ K) (a : ℕ) (θ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ (Ends.tubeDeriv (a * T) (fun p => Ψ (a * p.1, p.2)) (θ, 0) (0, 0, 1)).2 =
      c • ψ (γ (a * T * θ)) := by
  obtain ⟨c, hc, h1⟩ := hΨ.exists_smul (a * θ)
  refine ⟨c, hc, (Ends.mfderiv_comp_stretch hΨ.isTube.contMDiff a (θ, 0) (0, 1)).trans ?_⟩
  rw [mul_zero, mul_comm (a : ℝ) T, mul_assoc]
  exact h1

end EmbeddedContact
