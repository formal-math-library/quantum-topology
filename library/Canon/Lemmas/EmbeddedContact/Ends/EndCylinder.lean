/-
The ends of holomorphic curves in coordinates near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Convergence
import Canon.Lemmas.EmbeddedContact.Ends.CurveEnds
import Canon.Lemmas.EmbeddedContact.Ends.Nondegenerate
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Ends.TubeLift
import Canon.Lemmas.EmbeddedContact.Ends.TubeTurned
import Canon.Lemmas.EmbeddedContact.Index.GenericSection

/-!
# Ends of holomorphic curves in coordinates

In coordinates near its orbit an end of a holomorphic curve in a symplectisation differs from the
cylinder over the orbit by an exponentially small term, if the orbit is nondegenerate.

## Main results

* `EmbeddedContact.Ends.exists_endCylinder`
* `EmbeddedContact.Ends.exists_endCylinder_of_isReebOrbit`: the orbit has a given parametrisation.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

section End

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) {u : Parametrisation M} [T2Space u.Domain]
  [IsManifold 𝓘(ℂ) ω u.Domain]
  (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
  (hJu : ∀ z ∈ u.interior, u.IsHolomorphicAt α J z) {p : u.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
  (he : u.IsEnd α p σ C m)
include hα hn hJ hu hJu he

/-- The ends of holomorphic curves in coordinates near an orbit with a given parametrisation. -/
theorem exists_endCylinder_of_isReebOrbit {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T)
    (hC : range γ = C) :
    ∃ (Ψ : ℝ × ℂ → M) (w : ℝ × ℝ → ℝ × ℝ × ℂ) (t₀ c s₀ δ : ℝ), 0 < δ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ ∧ (∀ θ y, Ψ (θ + 1, y) = Ψ (θ, y)) ∧
      (∀ θ, Ψ (θ, 0) = γ ((σ : ℤ) * (m * T * θ))) ∧ HasDecay δ w ∧
      ∀ z : ℝ × ℝ, s₀ < z.1 → u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀)) =
        ((σ : ℤ) * (m * T * (z.1 + c + (w z).1)), Ψ ((z.2, 0) + (w z).2)) := by
  have hm := he.1
  obtain ⟨ψ, hψ, hψα, hψ0⟩ := exists_section_ne_zero hα (countable_singleton (range γ))
    (singleton_subset_iff.2 ⟨γ, T, hγ, rfl⟩)
  have hγR : IsMIntegralCurve (I := 𝓡 3) γ (FarFloer.Taubes.reebVector α) := by
    have h1 : FarFloer.Taubes.reebVector α = Reeb.field hα :=
      funext fun x => Reeb.eq_field hα (isReebVector_reebVector hα x)
    exact h1 ▸ Reeb.isMIntegralCurve_field hα hγ.2.1
  obtain ⟨D, K, hD, -⟩ := exists_isTube (isStableStructure_of_isContactForm hα hJ) hγ.1 hγR
    hγ.2.2.1 hψ hψα fun t => hψ0 _ rfl _ (mem_range_self t)
  have hD' : IsTube (FarFloer.Taubes.complexStructure α J) γ T D K := hD
  have h1 := hD'.cover hm
  have hT : 0 < m * T := mul_pos (Nat.cast_pos.2 hm) hγ.1
  have h2 := injective_loopOperator hα hn hT hγ.2.1 h1
  have h3 := h1.turned σ
  obtain ⟨s₀, t₀, hv⟩ := exists_isEndMap hα hJ hu hJu he hγ hC
  obtain ⟨s₁, w, hw, hvw⟩ := h3.exists_isHalfCylinder hT hv
  have h4 := injective_loopOperator_turned σ (fun θ => normalTerm_pulledBack h1.isTubeStructure σ θ)
    h1.isTubeStructure.isSymmetricLoop h3.isTubeStructure.isSymmetricLoop h2
  obtain ⟨δ, hδ, c, hδw⟩ := hw.exists_hasDecay h3.isTubeStructure h4
  refine ⟨_, _, t₀, c, s₁, δ, hδ, h3.contMDiff, h3.map_add_one, h3.map_zero, hδw, fun z hz => ?_⟩
  have h5 := hvw z hz
  have h6 (a : ℝ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) * a) = a := by
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  refine Prod.ext ?_ ?_
  · rw [← h6 (u.map _).1]
    refine (congrArg (fun q : ℝ × M => ((σ : ℤ) : ℝ) * q.1) h5).trans ?_
    simp
  · refine (congrArg Prod.snd h5).trans
      (congrArg (fun q : ℝ × ℂ => D (m * ((σ : ℤ) * q.1), q.2)) (?_ : (w z).2 = _))
    ext <;> simp

/-- **The ends of holomorphic curves** in coordinates near an orbit. -/
theorem exists_endCylinder :
    ∃ (Ψ : ℝ × ℂ → M) (w : ℝ × ℝ → ℝ × ℝ × ℂ) (T t₀ c s₀ δ : ℝ), 0 < T ∧ 0 < δ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ ∧ (∀ θ, Ψ (θ, 0) ∈ C) ∧ HasDecay δ w ∧
      ∀ z : ℝ × ℝ, s₀ < z.1 → u.map (u.endPoint p 1 (Real.exp (-(2 * Real.pi * z.1)), z.2 + t₀)) =
        ((σ : ℤ) * (T * (z.1 + c + (w z).1)), Ψ ((z.2, 0) + (w z).2)) := by
  obtain ⟨hm, γ, T, -, hγ, hC, -, -⟩ := id he
  obtain ⟨Ψ, w, t₀, c, s₀, δ, hδ, hΨ, -, hΨγ, hw, h⟩ :=
    exists_endCylinder_of_isReebOrbit hα hn hJ hu hJu he hγ hC
  exact ⟨Ψ, w, m * T, t₀, c, s₀, δ, mul_pos (Nat.cast_pos.2 hm) hγ.1, hδ, hΨ,
    fun θ => by rw [hΨγ, ← hC]; exact mem_range_self _, hw, h⟩

end End

end EmbeddedContact.Ends
