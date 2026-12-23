/-
The lifts of an arc of a hyperbolic surface to the hyperbolic plane.
-/
import Canon.Lemmas.ComplementaryLemmas.ArcLift.Ends
import Canon.Lemmas.ComplementaryLemmas.ArcLift.Sheet

/-!
# The ends of the lifts of an arc to hyperbolic space

Let a discrete group without torsion act on hyperbolic space. An arc in the quotient is lifted to
curves that tend to points at infinity. The pair of these points does not depend on the lift, nor on
the parametrisation of the arc, up to the group and up to the direction of the arc.

## Main result

* `ComplementaryLemmas.ArcLift.exists_mulVec_eq_smul`: two lifts of one arc have the same ends.
-/

noncomputable section

open Hyperboloid Matrix Set Filter Topology

namespace ComplementaryLemmas.ArcLift

attribute [local instance] sheetAction

/-- **Two lifts of one arc have the same ends up to the group.** The space `X` is a quotient of
hyperbolic space by a discrete group `Γ` without torsion, and `δ₁` and `δ₂` are lifts of two curves
`γ₁` and `γ₂` that run through the same arc, perhaps with turns. If the directions of the lifts tend
to null vectors at both ends, an element of the group carries the null vectors of one lift to
positive multiples of those of the other lift. The limits of the two curves in a space `F` to which
`X` maps are matched in the same way. -/
theorem exists_mulVec_eq_smul {n : ℕ} {Γ : Subgroup (isometryGroup n)} [DiscreteTopology Γ]
    (hΓ : ∀ g : Γ, IsOfFinOrder g → g = 1) {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [T2Space F] (φ : X ≃ₜ Quot fun x y : upperSheet n => ∃ γ ∈ Γ,
      (γ.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x.1 = y.1)
    {a γ₁ γ₂ : ℝ → X} (ha : IsEmbedding a) (hr₁ : range γ₁ = range a) (hr₂ : range γ₂ = range a)
    {δ₁ δ₂ : C(ℝ, upperSheet n)} (hδ₁ : ∀ t, Quot.mk _ (δ₁ t) = φ (γ₁ t))
    (hδ₂ : ∀ t, Quot.mk _ (δ₂ t) = φ (γ₂ t)) {x₁ y₁ x₂ y₂ : Fin (n + 1) → ℝ}
    (hx₁ : minkowskiForm x₁ x₁ = 0 ∧ 0 < x₁ 0) (hy₁ : minkowskiForm y₁ y₁ = 0 ∧ 0 < y₁ 0)
    (hx₂ : minkowskiForm x₂ x₂ = 0 ∧ 0 < x₂ 0) (hy₂ : minkowskiForm y₂ y₂ = 0 ∧ 0 < y₂ 0)
    (hb₁ : Tendsto (fun t => ((δ₁ t).1 0)⁻¹ • (δ₁ t).1) atBot (𝓝 ((x₁ 0)⁻¹ • x₁)))
    (ht₁ : Tendsto (fun t => ((δ₁ t).1 0)⁻¹ • (δ₁ t).1) atTop (𝓝 ((y₁ 0)⁻¹ • y₁)))
    (hb₂ : Tendsto (fun t => ((δ₂ t).1 0)⁻¹ • (δ₂ t).1) atBot (𝓝 ((x₂ 0)⁻¹ • x₂)))
    (ht₂ : Tendsto (fun t => ((δ₂ t).1 0)⁻¹ • (δ₂ t).1) atTop (𝓝 ((y₂ 0)⁻¹ • y₂)))
    {ι : X → F} {p₁ q₁ p₂ q₂ : F} (hp₁ : Tendsto (fun t => ι (γ₁ t)) atBot (𝓝 p₁))
    (hq₁ : Tendsto (fun t => ι (γ₁ t)) atTop (𝓝 q₁))
    (hp₂ : Tendsto (fun t => ι (γ₂ t)) atBot (𝓝 p₂))
    (hq₂ : Tendsto (fun t => ι (γ₂ t)) atTop (𝓝 q₂)) :
    ∃ g ∈ Γ, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      ((g.1.1 *ᵥ x₁ = s • x₂ ∧ g.1.1 *ᵥ y₁ = t • y₂ ∧ p₁ = p₂ ∧ q₁ = q₂) ∨
        (g.1.1 *ᵥ x₁ = s • y₂ ∧ g.1.1 *ᵥ y₁ = t • x₂ ∧ p₁ = q₂ ∧ q₁ = p₂)) := by
  have hp := (isQuotientCoveringMap_sheet Γ hΓ).homeomorph_comp φ.symm
  have h₁ : ∀ t, φ.symm (Quot.mk _ (δ₁ t)) = γ₁ t := fun t => by rw [hδ₁, φ.symm_apply_apply]
  have h₂ : ∀ t, φ.symm (Quot.mk _ (δ₂ t)) = γ₂ t := fun t => by rw [hδ₂, φ.symm_apply_apply]
  obtain ⟨g, hg⟩ := exists_smul_map_eq hp ha δ₁.continuous δ₂.continuous
    ((congrArg range (funext h₁)).trans hr₁) ((congrArg range (funext h₂)).trans hr₂)
    (tendsto_cocompact_of_null hx₁.1 hb₁) (tendsto_cocompact_of_null hy₁.1 ht₁)
    (tendsto_cocompact_of_null hx₂.1 hb₂) (tendsto_cocompact_of_null hy₂.1 ht₂)
  have hι : ∀ {l l' : Filter ℝ} [l.NeBot] {p q : F}, map (fun t => g • δ₁ t) l = map δ₂ l' →
      Tendsto (fun t => ι (γ₁ t)) l (𝓝 p) → Tendsto (fun t => ι (γ₂ t)) l' (𝓝 q) → p = q := by
    intro l l' _ p q h hp' hq'
    have h3 := congrArg (map fun x => ι (φ.symm (Quot.mk _ x))) h
    simp only [Filter.map_map, Function.comp_def, h₂] at h3
    have h4 : ∀ t, φ.symm (Quot.mk _ (g • δ₁ t)) = γ₁ t := fun t => (hp.map_smul g).trans (h₁ t)
    simp only [h4] at h3
    exact tendsto_nhds_unique hp' (h3.le.trans hq')
  rcases hg with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨s, hs, h5⟩ := exists_pos_smul_eq (g := g.1) h3 hx₁ hx₂.2 hb₁ hb₂
    obtain ⟨t, ht, h6⟩ := exists_pos_smul_eq (g := g.1) h4 hy₁ hy₂.2 ht₁ ht₂
    exact ⟨g, g.2, s, t, hs, ht, .inl ⟨h5, h6, hι h3 hp₁ hp₂, hι h4 hq₁ hq₂⟩⟩
  · obtain ⟨s, hs, h5⟩ := exists_pos_smul_eq (g := g.1) h3 hx₁ hy₂.2 hb₁ ht₂
    obtain ⟨t, ht, h6⟩ := exists_pos_smul_eq (g := g.1) h4 hy₁ hx₂.2 ht₁ hb₂
    exact ⟨g, g.2, s, t, hs, ht, .inr ⟨h5, h6, hι h3 hp₁ hq₂, hι h4 hq₁ hp₂⟩⟩

end ComplementaryLemmas.ArcLift
