import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Tangent vectors of symmetric sets at points of the orthant

A set kept by changes of signs of the first `d` coordinates, which near a point of the orthant
contains the segments in the directions of its zero coordinates, has the same tangent vectors
there as its part in the orthant.

## Main results

* `CobordismSingularities.Collar.mem_span_tangentConeAt_orthant`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {M d : ℕ}

/-- A property which holds eventually holds, along a finer filter, with one value of a map to a
finite type. -/
theorem exists_neBot_inf_fiber {α β : Type*} [Finite β] (F : Filter α) [F.NeBot] (s : α → β) :
    ∃ b, (F ⊓ 𝓟 (s ⁻¹' {b})).NeBot := by
  by_contra h
  push Not at h
  have : ∀ b, ∀ᶠ a in F, s a ≠ b := fun b ↦ by
    have := h b
    rw [← empty_mem_iff_bot, mem_inf_principal] at this
    exact this
  obtain ⟨a, ha⟩ := (eventually_all.2 this).exists
  exact ha (s a) rfl

/-- **Tangent vectors of the orthant.** -/
theorem mem_span_tangentConeAt_orthant {T : Set (Fin M → ℝ)} {e : Fin M → ℝ}
    (hpos : ∀ q : Fin M, (q : ℕ) < d → 0 ≤ e q)
    (hsymm : ∀ y ∈ T, ∀ s : Finset (Fin M), (∀ q ∈ s, (q : ℕ) < d) →
      (fun q ↦ if q ∈ s then -y q else y q) ∈ T)
    (hseg : ∀ q : Fin M, (q : ℕ) < d → e q = 0 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.update e q t ∈ T)
    {v : Fin M → ℝ} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ T e)) :
    v ∈ Submodule.span ℝ
      (tangentConeAt ℝ (T ∩ {y | ∀ q : Fin M, (q : ℕ) < d → 0 ≤ y q}) e) := by
  classical
  set O := T ∩ {y : Fin M → ℝ | ∀ q : Fin M, (q : ℕ) < d → 0 ≤ y q}
  have hdir : ∀ q : Fin M, (q : ℕ) < d → e q = 0 →
      (Pi.single q 1 : Fin M → ℝ) ∈ tangentConeAt ℝ O e := by
    intro q hq h0
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := id)
      (tendsto_id'.2 (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [hseg q hq h0, self_mem_nhdsWithin] with t ht ht0
    have heq : e + id t • (Pi.single q 1 : Fin M → ℝ) = Function.update e q t := funext fun p ↦ by
      by_cases hp : p = q
      · subst hp; simp [h0]
      · simp [hp]
    rw [heq]
    refine ⟨ht, fun p hp ↦ ?_⟩
    by_cases hpq : p = q
    · subst hpq; simpa using le_of_lt ht0
    · simpa [hpq] using hpos p hp
  refine Submodule.span_le.2 (fun w hw ↦ ?_) hv
  obtain ⟨α, F, hF, c, δ, hδ, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hw
  let Z : Finset (Fin M) := Finset.univ.filter fun q ↦ (q : ℕ) < d ∧ e q = 0
  obtain ⟨s, hs⟩ := exists_neBot_inf_fiber F fun a : α ↦ Z.filter fun q ↦ δ a q < 0
  -- the vector with the signs of the zero coordinates changed
  let Φ : (Fin M → ℝ) → (Fin M → ℝ) := fun y q ↦ if q ∈ s then -y q else y q
  have hΦ : Continuous Φ := continuous_pi fun q ↦ by
    simp only [Φ]; split_ifs <;> fun_prop
  have hsZ : s ⊆ Z := by
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem
      (f := F ⊓ 𝓟 ((fun a : α ↦ Z.filter fun q ↦ δ a q < 0) ⁻¹' {s}))
      (mem_inf_of_right (mem_principal_self _))
    rw [mem_preimage, mem_singleton_iff] at ha
    exact ha ▸ Finset.filter_subset _ _
  have hflip : Φ w ∈ tangentConeAt ℝ O e := by
    refine mem_tangentConeAt_of_seq (F ⊓ 𝓟 ((fun a : α ↦ Z.filter fun q ↦ δ a q < 0) ⁻¹' {s}))
      c (Φ ∘ δ) ?_ ?_ ?_
    · exact (show Φ 0 = 0 from funext fun q ↦ by simp [Φ]) ▸
        (hΦ.tendsto 0).comp (hδ.mono_left inf_le_left)
    · have hnear : ∀ᶠ a in F, ∀ q : Fin M, 0 < e q → 0 ≤ e q + δ a q :=
        eventually_all.2 fun q ↦ by
          by_cases hq : 0 < e q
          · filter_upwards [((continuous_apply q).tendsto (0 : Fin M → ℝ) |>.comp hδ).eventually
              (Ioi_mem_nhds (show -(e q) < (0 : Fin M → ℝ) q by simpa using hq))] with a ha _
            simp only [Function.comp_apply] at ha
            linarith
          · exact Eventually.of_forall fun a h ↦ absurd h hq
      filter_upwards [hmem.filter_mono inf_le_left, hnear.filter_mono inf_le_left,
        mem_inf_of_right (mem_principal_self _)] with a ha hn has
      rw [mem_preimage, mem_singleton_iff] at has
      have hsum : e + (Φ ∘ δ) a = fun q ↦ if q ∈ s then -(e + δ a) q else (e + δ a) q :=
        funext fun q ↦ by
          simp only [Φ, Pi.add_apply, Function.comp_apply]
          split_ifs with hq
          · have := (Finset.mem_filter.1 (hsZ hq)).2.2
            simp [this]
          · rfl
      rw [hsum]
      refine ⟨hsymm _ ha s fun q hq ↦ (Finset.mem_filter.1 (hsZ hq)).2.1, fun q hq ↦ ?_⟩
      dsimp only
      rcases (hpos q hq).lt_or_eq with hq0 | hq0
      · rw [if_neg fun h ↦ hq0.ne' (Finset.mem_filter.1 (hsZ h)).2.2]
        exact hn q hq0
      · have hZ : q ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ q, hq, hq0.symm⟩
        split_ifs with hqs
        · have := (Finset.mem_filter.1 (has.symm ▸ hqs)).2
          simp only [Pi.add_apply, ← hq0, zero_add, neg_nonneg]
          exact this.le
        · have : ¬ δ a q < 0 := fun h ↦ hqs (has ▸ Finset.mem_filter.2 ⟨hZ, h⟩)
          simpa [← hq0] using this
    · refine ((hΦ.tendsto w).comp (hlim.mono_left inf_le_left)).congr fun a ↦ funext fun q ↦ ?_
      simp only [Φ, Function.comp_apply, Pi.smul_apply]
      split_ifs <;> simp
  have hw' : w = Φ w + ∑ q ∈ s, (2 * w q) • (Pi.single q 1 : Fin M → ℝ) := funext fun p ↦ by
    simp only [Φ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs <;> ring
  rw [SetLike.mem_coe, hw']
  exact add_mem (Submodule.subset_span hflip) (sum_mem fun q hq ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (hdir q (Finset.mem_filter.1 (hsZ hq)).2.1
      (Finset.mem_filter.1 (hsZ hq)).2.2)))

end CobordismSingularities.Collar
