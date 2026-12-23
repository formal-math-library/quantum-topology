import Canon.AlgebraicGeometry.Perverse.LocalMonodromy

/-!
# Representations with a single slope

If `G^(v)` acts trivially on `V` for all `v > v₀` and `G^(v₀)` has no nonzero fixed vector in `V`,
then `V` is pure of slope `v₀`, and its Swan conductor is `v₀ dim V`.
-/

universe u

open Module LocalGaloisGroup

noncomputable section

namespace ComplementaryLemmas.LocalGalois

variable (𝒢 : LocalGaloisGroup.{u}) {E V : Type u} [Field E] [AddCommGroup V] [Module E V]
  {ρ : Representation E 𝒢.G V} (hE : (𝒢.p : E) ≠ 0)
  (hρ : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) ρ) {v₀ : ℝ}
  (h₁ : ∀ v, v₀ < v → ∀ g ∈ 𝒢.ramification v, ρ g = 1)
  (h₂ : ∀ w, (∀ g ∈ 𝒢.ramification v₀, ρ g w = w) → w = 0)

include h₁ h₂

/-- The part of slope `v₀` is everything. -/
theorem slopePart_eq_top (h₀ : 0 ≤ v₀) : 𝒢.slopePart (MonoidHom.id _) ρ hE hρ v₀ = ⊤ := by
  refine top_le_iff.1 (le_sSup ⟨h₀, fun _ _ _ _ => Submodule.mem_top, fun g hg w _ => ?_,
    fun _ w _ hw => h₂ w hw⟩)
  have h3 : 𝒢.ramificationPlus v₀ ≤ MonoidHom.ker ρ := iSup_le fun v g hg => h₁ v v.2 g hg
  rw [show ρ g = 1 from h3 hg]
  rfl

/-- There is no other slope. -/
theorem slopePart_eq_bot (h₀ : 0 ≤ v₀) {v : ℝ} (hv : v ≠ v₀) :
    𝒢.slopePart (MonoidHom.id _) ρ hE hρ v = ⊥ := by
  refine le_bot_iff.1 (sSup_le fun W hW => fun w hw => ?_)
  rcases lt_or_gt_of_ne hv with h | h
  · exact h₂ w fun g hg => hW.2.2.1 g (Subgroup.mem_iSup_of_mem ⟨v₀, h⟩ hg) w hw
  · exact hW.2.2.2 (h₀.trans_lt h) w hw fun g hg => by
      rw [h₁ v h g hg]
      rfl

/-- The Swan conductor of a representation that is pure of slope `v₀` is `v₀ dim V`. -/
theorem swanConductor_eq_of_pure (h₀ : 0 ≤ v₀) :
    𝒢.swanConductor (MonoidHom.id _) ρ hE hρ = v₀ * finrank E V := by
  rw [swanConductor, finsum_eq_single _ v₀ fun v hv => by
    rw [slopePart_eq_bot 𝒢 hE hρ h₁ h₂ h₀ hv, finrank_bot, Nat.cast_zero, mul_zero],
    slopePart_eq_top 𝒢 hE hρ h₁ h₂ h₀, finrank_top]

end ComplementaryLemmas.LocalGalois
