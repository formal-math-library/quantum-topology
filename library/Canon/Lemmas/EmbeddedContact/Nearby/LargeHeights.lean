/-
At large heights the curves of nearby structures are near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Heights

/-!
# Large heights

Curves of structures that tend to that of a symplectisation, and that tend to a current, are at
large heights near the closed orbits at their ends.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_forall_mem`: uniformly for all curves of the sequence.
-/

open Filter FarFloer.Taubes Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M} {U : Set M}

/-- **At large heights** the curves are near closed orbits, uniformly. -/
theorem TendstoCurrent.exists_forall_mem (h : TendstoCurrent α J α' X' v P N 𝒟) {σ : ℤˣ}
    (hU : ∀ C ∈ (if σ = 1 then P else N).support, U ∈ 𝓝ˢ C) : ∃ S : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ (v n).image, S < (σ : ℤ) * x.1 → x.2 ∈ U := by
  obtain ⟨c, -, hc⟩ := h.exists_isBrokenLimit
  rcases Int.units_eq_one_or σ with rfl | rfl
  · obtain ⟨S, hS⟩ := hc.exists_forall_mem 1 hU
    exact ⟨S, hS.mono fun n hn x hx h => hn x hx (fun i _ => by simpa using h) fun i hi =>
      absurd hi (by fin_cases i; decide)⟩
  · obtain ⟨S, hS⟩ := hc.exists_forall_mem 0 hU
    exact ⟨S, hS.mono fun n hn x hx h => hn x hx (fun i hi => absurd hi (by simp)) fun i _ => by
      simpa using h⟩

end EmbeddedContact
