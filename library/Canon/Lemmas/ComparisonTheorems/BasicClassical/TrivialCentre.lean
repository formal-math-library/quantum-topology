import Canon.Lemmas.LieSuper.Kac.WeightPairing

/-!
# The centre of a simple Lie superalgebra

The elements of a simple Lie superalgebra with zero adjoint action form a graded ideal, which is
zero.

## Main results

* `ComparisonTheorems.BasicClassical.eq_zero_of_bracket_eq_zero`
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB

/-- A simple Lie superalgebra has trivial centre: only zero has zero adjoint action. -/
theorem eq_zero_of_bracket_eq_zero {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
    {g : LieSuperalgebraB K L} (hs : g.IsSimple) {x : L} (hx : g.bracket x = 0) : x = 0 := by
  have hsplit : ∀ i : ZMod 2, ∀ u ∈ g.part 0, ∀ v ∈ g.part 1, g.bracket (u + v) = 0 →
      ∀ y ∈ g.part i, g.bracket u y = 0 ∧ g.bracket v y = 0 := by
    intro i u hu v hv huv y hy
    have h1 : g.bracket u y = -g.bracket v y := by
      rw [eq_neg_iff_add_eq_zero, ← LinearMap.add_apply, ← map_add, huv, LinearMap.zero_apply]
    have h2 : g.bracket u y ∈ g.part 0 ⊓ g.part 1 := by
      have h3 := g.bracket_mem 0 i u y hu hy
      have h4 := (g.part (1 + i)).neg_mem (g.bracket_mem 1 i v y hv hy)
      rw [← h1] at h4
      rcases ZMod.two_eq_zero_or_one i with rfl | rfl
      · exact ⟨h3, h4⟩
      · exact ⟨h4, h3⟩
    rw [g.isCompl.inf_eq_bot, Submodule.mem_bot] at h2
    exact ⟨h2, by rwa [h2, zero_eq_neg] at h1⟩
  have hdec : ∀ y : L, ∃ y₀ ∈ g.part 0, ∃ y₁ ∈ g.part 1, y₀ + y₁ = y := fun y ↦
    Submodule.mem_sup.1 (g.isCompl.sup_eq_top ▸ Submodule.mem_top)
  have hker : ∀ u ∈ g.part 0, ∀ v ∈ g.part 1, g.bracket (u + v) = 0 →
      g.bracket u = 0 ∧ g.bracket v = 0 := by
    intro u hu v hv huv
    constructor <;> ext y <;> obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hdec y
    · rw [map_add, (hsplit 0 u hu v hv huv y₀ hy₀).1, (hsplit 1 u hu v hv huv y₁ hy₁).1, add_zero,
        LinearMap.zero_apply]
    · rw [map_add, (hsplit 0 u hu v hv huv y₀ hy₀).2, (hsplit 1 u hu v hv huv y₁ hy₁).2, add_zero,
        LinearMap.zero_apply]
  have hideal : g.IsIdeal (LinearMap.ker g.bracket) := by
    refine ⟨fun y hy ↦ ?_, fun y z hz ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := hdec y
      obtain ⟨h1, h2⟩ := hker u hu v hv hy
      exact Submodule.add_mem_sup ⟨h1, hu⟩ ⟨h2, hv⟩
    · have hzero : ∀ (i j : ZMod 2) (y z : L), y ∈ g.part i → z ∈ g.part j → g.bracket z = 0 →
          g.bracket y z = 0 := fun i j y z hy hz h0 ↦ by
        rw [g.bracket_skew i j y z hy hz, h0, LinearMap.zero_apply, smul_zero, neg_zero]
      obtain ⟨u, hu, v, hv, rfl⟩ := hdec z
      obtain ⟨h1, h2⟩ := hker u hu v hv hz
      obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hdec y
      have h3 : g.bracket (y₀ + y₁) (u + v) = 0 := by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hzero 0 0 _ _ hy₀ hu h1,
          hzero 1 0 _ _ hy₁ hu h1, hzero 0 1 _ _ hy₀ hv h2, hzero 1 1 _ _ hy₁ hv h2, add_zero,
          add_zero]
      rw [h3]
      exact Submodule.zero_mem _
  rcases hs.2 _ hideal with h | h
  · exact (Submodule.mem_bot K).1 (h ▸ hx)
  · obtain ⟨y, z, hyz⟩ := hs.1
    have h1 : y ∈ LinearMap.ker g.bracket := h ▸ Submodule.mem_top
    exact absurd (by rw [LinearMap.mem_ker.1 h1, LinearMap.zero_apply]) hyz

end ComparisonTheorems.BasicClassical
