/-
The dynamics of an interaction as the limit of the finite-volume evolutions on every element.
-/
import Canon.Lemmas.Quantum.Lattice.FiniteRangeDynamics

/-!
# The dynamics on every element

The definition of the dynamics asks for the limit of the finite-volume evolutions on local elements.
For bounded terms of finite range the same limit exists on every element of the quasi-local algebra,
and a family of automorphisms given by these limits is the dynamics: the group law and continuity
follow.

* `Checks.Quantum.tendsto_evolution`: the limit on every element.
* `Checks.Quantum.isDynamics_iff_tendsto`: the limits determine the dynamics.
* `Checks.Quantum.existsUnique_isDynamics`: the dynamics exists.
-/

open Filter Topology Complex
open Quantum.Lattice LatticeDynamics

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}

/-- The finite-volume evolutions converge to the dynamics on every element of the algebra. -/
theorem tendsto_evolution (hτ : IsDynamics ι Φ τ) (t : ℝ) (a : A) :
    Tendsto (fun Λ => NormedSpace.exp ((I * t) • ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) * a *
      NormedSpace.exp (-((I * t) • ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)))) atTop
      (𝓝 (τ t a)) := by
  have hι := hτ.isQuasiLocalAlgebra
  have hsa := fun Λ => hι.isSelfAdjoint_apply_volumeHamiltonian hτ.isSelfAdjoint Λ
  show Tendsto (fun Λ => heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t a) atTop _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hb, hab⟩ := hι.dense.exists_dist_lt a (show 0 < ε / 3 by positivity)
  obtain ⟨X, b, rfl⟩ := Set.mem_iUnion.1 hb
  filter_upwards [Metric.tendsto_nhds.1 (hτ.tendsto t X b) (ε / 3) (by positivity)] with Λ hΛ
  have h1 : heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t a -
      heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t (ι X b) =
      heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t (a - ι X b) := by
    simp [heisenberg, mul_sub, sub_mul]
  have h2 := norm_heisenberg_le (hsa Λ) t (a - ι X b)
  have h3 : ‖τ t (ι X b) - τ t a‖ = ‖a - ι X b‖ := by
    rw [← map_sub, StarAlgEquiv.norm_map, norm_sub_rev]
  rw [dist_eq_norm] at hab
  calc dist (heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t a) (τ t a)
      ≤ dist (heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t a)
          (heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t (ι X b)) +
        dist (heisenberg (ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) t (ι X b)) (τ t (ι X b)) +
        dist (τ t (ι X b)) (τ t a) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        refine add_lt_add (add_lt_add ?_ hΛ) ?_
        · rw [dist_eq_norm, h1]
          exact h2.trans_lt hab
        · rwa [dist_eq_norm, h3]
    _ = ε := by ring

/-- **The dynamics by its limits.** For bounded self-adjoint terms of finite range, automorphisms
`τ t` are the dynamics exactly when the finite-volume evolutions converge to `τ t a` for every
element `a` of the algebra. -/
theorem isDynamics_iff_tendsto (hι : IsQuasiLocalAlgebra d ι) {G : SiteGeometry V} {R : ℕ}
    (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M)
    (hsa : ∀ X, IsSelfAdjoint (Φ X)) :
    IsDynamics ι Φ τ ↔ ∀ (t : ℝ) (a : A),
      Tendsto (fun Λ => NormedSpace.exp ((I * t) • ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)) *
        a * NormedSpace.exp (-((I * t) • ι Λ (Quantum.Lattice.volumeHamiltonian Φ Λ)))) atTop
        (𝓝 (τ t a)) := by
  refine ⟨tendsto_evolution, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := hι.exists_isDynamics_of_finiteRange G R hM hR hsa
  rwa [show τ = σ from funext fun t => StarAlgEquiv.ext fun a =>
    tendsto_nhds_unique (h t a) (tendsto_evolution hσ t a)]

/-- **The limits exist.** Bounded self-adjoint terms of finite range have exactly one dynamics. -/
theorem existsUnique_isDynamics (hι : IsQuasiLocalAlgebra d ι) {G : SiteGeometry V} {R : ℕ}
    (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M)
    (hsa : ∀ X, IsSelfAdjoint (Φ X)) : ∃! τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ := by
  obtain ⟨σ, hσ⟩ := hι.exists_isDynamics_of_finiteRange G R hM hR hsa
  exact ⟨σ, hσ, fun τ hτ => funext fun t => StarAlgEquiv.ext fun a =>
    tendsto_nhds_unique (tendsto_evolution hτ t a) (tendsto_evolution hσ t a)⟩

end Checks.Quantum
