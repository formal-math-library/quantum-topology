/-
The direction of a curve from two values of one coordinate.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# The direction of a curve

An injective curve on a half line has one direction, so two values of one coordinate along an
interval of the half line decide it.

## Main results

* `FarFloer.Signs.forall_isDirectedAt_of_increase`: the direction.
-/

open Set Filter Topology
open FloerAnalysis.GLUB (IsOrientingFamily IsDirectedAt)

noncomputable section

namespace FarFloer.Signs

variable {M : Type*} [TopologicalSpace M] {C : Set (Set M × (M → ℝ))}

/-- **The direction of an injective curve** on a half line, from two values of a coordinate. -/
theorem forall_isDirectedAt_of_increase (hC : IsOrientingFamily C) {γ : ℝ → M} {a : ℝ}
    (hc : ContinuousOn γ (Ioi a)) (hi : InjOn γ (Ioi a)) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {c : Set M × (M → ℝ)} (hcC : c ∈ C) {l₀ l₁ : ℝ} (hl₀ : a < l₀) (hl : l₀ < l₁)
    (hmem : ∀ l ∈ Icc l₀ l₁, γ l ∈ c.1) (hlt : (σ : ℝ) * c.2 (γ l₀) < σ * c.2 (γ l₁))
    {r : ℝ} (hr : a < r) : IsDirectedAt C γ σ r := by
  set N := max r l₁ + 1
  obtain ⟨ε, hε, hdir⟩ := hC.exists_isDirectedAt (γ := γ) (a := a) (b := N)
    (hc.mono Ioo_subset_Ioi_self) (hi.mono Ioo_subset_Ioi_self)
  have hsub : Icc l₀ l₁ ⊆ Ioi a := fun l hl' => mem_Ioi.2 (hl₀.trans_le hl'.1)
  set m := (l₀ + l₁) / 2
  obtain ⟨δ, hδ, hmono⟩ := hdir m
    ⟨by simp only [m]; linarith, by simp only [m, N]; linarith [le_max_right r l₁]⟩ c hcC
    (hmem m ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩)
  set η := min δ ((l₁ - l₀) / 2) / 2
  have hη : 0 < η := half_pos (lt_min hδ (by linarith))
  have hη₁ : η < δ := (half_lt_self (lt_min hδ (by linarith))).trans_le (min_le_left _ _)
  have hη₂ : η < (l₁ - l₀) / 2 :=
    (half_lt_self (lt_min hδ (by linarith))).trans_le (min_le_right _ _)
  have hin : ∀ t ∈ Icc (m - η) (m + η), t ∈ Icc l₀ l₁ := fun t ht =>
    ⟨by simp only [m] at ht ⊢; linarith [ht.1], by simp only [m] at ht ⊢; linarith [ht.2]⟩
  have hloc : (ε : ℝ) * c.2 (γ (m - η)) < ε * c.2 (γ (m + η)) :=
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  suffices hεσ : ε = σ by
    exact hεσ ▸ hdir r ⟨hr, by simp only [N]; linarith [le_max_left r l₁]⟩
  have hcont : ContinuousOn (fun l => c.2 (γ l)) (Icc l₀ l₁) :=
    (hC.continuousOn c hcC).comp (hc.mono hsub) hmem
  have hinj : InjOn (fun l => c.2 (γ l)) (Icc l₀ l₁) :=
    (hC.injOn c hcC).comp (hi.mono hsub) hmem
  rcases hcont.strictMonoOn_of_injOn_Icc' hl.le hinj with hm | hm
  all_goals
    have h₁ := hm (left_mem_Icc.2 hl.le) (right_mem_Icc.2 hl.le) hl
    have h₂ := hm (hin _ (left_mem_Icc.2 (by linarith))) (hin _ (right_mem_Icc.2 (by linarith)))
      (show m - η < m + η by linarith)
    simp only at h₁ h₂
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> push_cast at hlt hloc <;>
      first
      | rfl
      | linarith

end FarFloer.Signs
