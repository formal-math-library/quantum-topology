/-
Tangent vectors at a representation of a surface group are cocycles.
-/
import Canon.CharacterVariety.GoldmanBracket.Pointwise
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.SmoothCurve

/-!
# Tangent vectors are cocycles

At an irreducible representation `ρ` of a closed surface group in `SL₂(ℂ)` the first variation is a
bijection between the tangent vectors to the space of representations and the cocycles of the group
in `sl₂(ℂ)` twisted by `Ad ∘ ρ`.

## Main results

* `ComparisonTheorems.GoldmanBracket.firstVariation_injective`: for every group.
* `ComparisonTheorems.GoldmanBracket.firstVariation_surjective`: for an irreducible representation of a
  surface group.
-/

open CharacterVariety Goldman Matrix groupCohomology

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {π : Type} [Group π]

/-- A tangent vector to the space of representations is determined by its first variation. -/
theorem firstVariation_injective (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    Function.Injective (firstVariation ρ) := by
  refine (injective_iff_map_eq_zero _).2 fun D hD => Subtype.ext (LinearMap.ext fun ⟨f, hf⟩ => ?_)
  have h1 : D.1 1 = 0 := by simpa using D.2.1 1 1
  change D.1 ⟨f, hf⟩ = 0
  induction hf using Algebra.adjoin_induction with
  | mem f hm =>
    obtain ⟨⟨γ, i, j⟩, rfl⟩ := hm
    have h : velocity D γ * (ρ γ)⁻¹.1 = 0 :=
      congrArg Subtype.val (congrFun (congrArg Subtype.val hD) γ)
    have hinv : (ρ γ)⁻¹.1 * (ρ γ).1 = 1 := congrArg Subtype.val (inv_mul_cancel (ρ γ))
    have h2 : velocity D γ = 0 := by
      rw [← mul_one (velocity D γ), ← hinv, ← mul_assoc, h, zero_mul]
    exact congrFun (congrFun h2 i) j
  | algebraMap r =>
    have e : (⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r⟩ : coordinateRing π) = r • 1 :=
      Subtype.ext (Algebra.algebraMap_eq_smul_one r)
    rw [e, map_smul, h1, smul_zero]
  | add f f' hm hm' h h' =>
    exact (map_add D.1 ⟨f, hm⟩ ⟨f', hm'⟩).trans (by rw [h, h', add_zero])
  | mul f f' hm hm' h h' =>
    exact (D.2.1 ⟨f, hm⟩ ⟨f', hm'⟩).trans (by rw [h, h', mul_zero, mul_zero, add_zero])

/-- At a representation of a closed surface group in `SL₂(ℂ)` that commutes with scalar matrices
only, every cocycle is the first variation of a tangent vector: the derivatives along a curve. -/
theorem firstVariation_surjective {g : ℕ} (e : π ≃* SurfaceGroup g)
    {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (ρ γ).1 * X = X * (ρ γ).1) → ∃ t : ℂ, X = t • 1) :
    Function.Surjective (firstVariation ρ) := by
  intro u
  obtain ⟨D, hD⟩ := exists_tangent_of_cocycle e hρ (u := fun γ => (u γ).1)
    (fun a b => (congrArg Subtype.val ((mem_cocycles₁_iff _).1 u.2 a b)).trans (add_comm _ _))
    fun a => (u a).2
  refine ⟨D, Subtype.ext (funext fun γ => Subtype.ext ?_)⟩
  have hinv : (ρ γ).1 * (ρ γ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ γ))
  have hv : velocity D γ = (u γ).1 * (ρ γ).1 :=
    Matrix.ext fun i j => hD γ i j (entry γ i j) fun σ => rfl
  show velocity D γ * (ρ γ)⁻¹.1 = (u γ).1
  rw [hv, mul_assoc, hinv, mul_one]

end ComparisonTheorems.GoldmanBracket

end
