/-
The density of the Goldman pairing on a smooth family of representations.
-/
import Canon.Lemmas.Checks.CharacterVariety.LiouvilleMeasure
import Canon.Lemmas.Checks.CharacterVariety.LiouvilleVolume

/-!
# The density of the pairing is the volume of a two-form

Where the pairing of cocycles is symplectic, a smooth family of representations pulls it back to a
two-form on the parameters: the pairing of the velocities in two directions.

## Main results

* `Checks.LiouvilleVolume.exists_form_pairingDensity_eq`: `Goldman.pairingDensity` is the absolute
  value of the top power of this two-form, divided by `m!`.
-/

open Goldman LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Checks.LiouvilleVolume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {c : π × π →₀ ℤ} {m : ℕ}
  {ρ : EuclideanSpace ℝ (Fin (2 * m)) → (π →* G)} {x : EuclideanSpace ℝ (Fin (2 * m))}

/-- **The density of the pairing is the density of the volume `ω ^ m / m!`.** Let the pairing be
symplectic at a member of a smooth family of representations with `2 m` parameters.  The pairing of
the velocities in the directions `v` and `w` is a two-form `Ω` on the parameters, and the density is
`|Ω ^ m / m!|`. -/
theorem exists_form_pairingDensity_eq
    (hρ : ∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun y => ρ y γ) x)
    (hsymp : IsSymplecticPairingAt 𝓘(ℝ, E) B c (ρ x)) :
    ∃ Ω : EuclideanSpace ℝ (Fin (2 * m)) [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ v w, Ω ![v, w] = cupPairing 𝓘(ℝ, E) B (ρ x) c
        (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • v))
        (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • w))) ∧
      pairingDensity 𝓘(ℝ, E) B c ρ x =
        |Ω.toAlternatingMap.wedgePow m LiouvilleMeasure.stdVec / m.factorial| := by
  let L : EuclideanSpace ℝ (Fin (2 * m)) →ₗ[ℝ] (π → GroupLieAlgebra 𝓘(ℝ, E) G) :=
    { toFun := fun v γ => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) x v
      map_add' := fun v w => funext fun γ => map_add (rightLogDeriv 𝓘(ℝ, E) _ x) v w
      map_smul' := fun r v => funext fun γ => map_smul (rightLogDeriv 𝓘(ℝ, E) _ x) r v }
  have hL : ∀ v, velocity 𝓘(ℝ, E) (fun t : ℝ => ρ (x + t • v)) = L v := fun v =>
    funext fun γ => LiouvilleMeasure.velocity_line hρ v γ
  have hcoc : ∀ v, L v ∈ groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp (ρ x))) := fun v =>
    (groupCohomology.mem_cocycles₁_iff _).2 fun a b => by
      refine (DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hρ a b) v).trans
        ((add_comm _ _).trans ?_)
      exact congrArg (· + L v a) (adRepresentation_apply (ρ x a) (L v b)).symm
  let b := (cupForm 𝓘(ℝ, E) B (ρ x) c).compl₁₂ L L
  have hb : b.IsAlt := fun v => (hsymp ⟨L v, hcoc v⟩).1
  obtain ⟨Ω, hΩ⟩ := exists_twoForm b fun v w => (hb.neg w v).symm
  have hΩ' : ∀ v w, Ω ![v, w] = cupPairing 𝓘(ℝ, E) B (ρ x) c
      (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • v))
      (velocity 𝓘(ℝ, E) fun t : ℝ => ρ (x + t • w)) := fun v w => by
    rw [hΩ, hL, hL]
    rfl
  exact ⟨Ω, hΩ', LiouvilleMeasure.pairingDensity_eq_abs_wedgePow 𝓘(ℝ, E) B c ρ x fun i j => hΩ' _ _⟩

end Checks.LiouvilleVolume

end
