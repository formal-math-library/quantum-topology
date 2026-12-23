/-
Dimensions of strata in regular and bent pictures.
-/
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular

/-!
# Simplices inside strata of a regular or bent picture

In a regular or bent picture surfaces meet lines along the first axis and lines meet horizontal
planes in finitely many points, so no open simplex inside a stratum has more dimensions than its
index.

## Main results

* `DefectTQFT.IsBentPicture.card_le_of_hull`, `DefectTQFT.IsRegularPicture.card_le_of_hull`.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u} {μ : (Fin 3 → ℝ) → Mark L} {X : Set (Fin 3 → ℝ)}

/-- Independent points whose open hull lies in one stratum number at most one more than its
index. -/
theorem IsBentPicture.card_le_of_hull (h : IsBentPicture μ X) {σ : Σ i, L i} {k : ℕ}
    (q : Fin k → Fin 3 → ℝ)
    (hq : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ X ∧ (μ (∑ a, w a • q a)).stratum = σ)
    (hind : ∀ b : Fin k → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0) : k ≤ σ.1 + 1 := by
  rcases k with _ | k
  · exact Nat.zero_le _
  set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
  have he : e ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun _ => by positivity, by simp [e]; field_simp⟩
  have he0 : ∀ a, 0 < e a := fun _ => by simp only [e]; positivity
  set x₀ : Fin 3 → ℝ := ∑ a, e a • q a
  obtain ⟨hx₀, hσ⟩ := hq e he he0
  by_contra! hlt
  -- a direction that keeps the last coordinates fixed moves inside the stratum
  have key : ∀ S : Finset (Fin 3), S.card < k →
      ({r ∈ X | (∀ j ∈ S, r j = x₀ j) ∧ (μ r).stratum = σ}).Infinite := fun S hS => by
    let dir : (Fin k → ℝ) →ₗ[ℝ] (S → ℝ) :=
      LinearMap.pi fun j => Fintype.linearCombination ℝ fun a : Fin k => (q a.succ - q 0) j.1
    obtain ⟨c, hc0, hc⟩ : ∃ c, c ≠ 0 ∧ dir c = 0 := by
      by_contra hn
      have hker : LinearMap.ker dir = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc =>
        by_contra fun h0 => hn ⟨c, h0, hc⟩
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hker)
      simp at this
      omega
    set b : Fin (k + 1) → ℝ := Fin.cons (-∑ a, c a) c
    have hb : ∑ a, b a = 0 := by simp [b, Fin.sum_univ_succ]
    have hbv : ∑ a, b a • q a = ∑ a, c a • (q a.succ - q 0) := by
      simp [b, Fin.sum_univ_succ, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, neg_smul]
      abel
    have hne : ∑ a, b a • q a ≠ 0 := fun h0 => hc0 (funext fun a => by
      simpa [b] using congrFun (hind b hb h0) a.succ)
    have hfix : ∀ j ∈ S, (∑ a, b a • q a) j = 0 := fun j hj => by
      have := congrFun hc ⟨j, hj⟩
      simp only [dir, LinearMap.pi_apply, Fintype.linearCombination_apply, Pi.zero_apply,
        smul_eq_mul] at this
      rw [hbv, Finset.sum_apply]
      simpa using this
    have hopen : ∀ᶠ t : ℝ in 𝓝 0, ∀ a, 0 < (e + t • b) a := eventually_all.2 fun a =>
      ((by fun_prop : Continuous fun t : ℝ => (e + t • b) a).tendsto' 0 (e a)
        (by simp)).eventually_const_lt (he0 a)
    refine (((infinite_of_mem_nhds 0 hopen).image
      (f := fun t : ℝ => x₀ + t • ∑ a, b a • q a) ?_).mono ?_)
    · intro t _ t' _ ht
      exact smul_left_injective ℝ hne (add_left_cancel ht)
    · rintro _ ⟨t, ht, rfl⟩
      have e' : ∑ a, (e + t • b) a • q a = x₀ + t • ∑ a, b a • q a := by
        simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, x₀]
      obtain ⟨h1, h2⟩ := hq (e + t • b) ⟨fun a => (ht a).le, by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hb, he.2]⟩ ht
      rw [e'] at h1 h2
      exact ⟨h1, fun j hj => by simp [hfix j hj], h2⟩
  have surface : ∀ x : L 2, σ = ⟨2, x⟩ → False := by
    rintro x rfl
    simp at hlt
    refine key {1, 2} (by simpa using (by omega : 2 < k))
      ((h.finite_surface (x₀ 1) (x₀ 2)).subset ?_)
    rintro r ⟨hr, hS, hs⟩
    exact ⟨hr, hS 1 (by simp), hS 2 (by simp), by rw [hs]⟩
  rcases hμ : μ x₀ with u | x | x | ⟨Y, τ⟩ | ⟨P, τ⟩
  · have hk4 : k + 1 ≤ 4 := by
      have hli : LinearIndependent ℝ fun a : Fin k => q a.succ - q 0 := by
        refine Fintype.linearIndependent_iff.2 fun c hc a => ?_
        have := congrFun (hind (Fin.cons (-∑ a, c a) c) (by simp [Fin.sum_univ_succ]) (by
          rw [← hc]
          simp [Fin.sum_univ_succ, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, neg_smul]
          abel)) a.succ
        simpa using this
      have := hli.fintype_card_le_finrank
      simp at this
      omega
    rw [hμ] at hσ
    subst hσ
    simp [Mark.stratum] at hlt
    omega
  · exact surface x.1 (hσ.symm.trans (by rw [hμ]; rfl))
  · exact surface x (hσ.symm.trans (by rw [hμ]; rfl))
  · rw [hμ] at hσ
    subst hσ
    simp [Mark.stratum] at hlt
    refine key {2} (by simpa using (by omega : 1 < k)) ((h.finite_line (x₀ 2)).subset ?_)
    rintro r ⟨hr, hS, hs⟩
    exact ⟨hr, hS 2 (by simp), by rw [hs]; rfl⟩
  · exact h.ne_point x₀ hx₀ (by rw [hμ]; rfl)

/-- The same in a regular picture. -/
theorem IsRegularPicture.card_le_of_hull (h : IsRegularPicture μ X) {σ : Σ i, L i} {k : ℕ}
    (q : Fin k → Fin 3 → ℝ)
    (hq : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ X ∧ (μ (∑ a, w a • q a)).stratum = σ)
    (hind : ∀ b : Fin k → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0) : k ≤ σ.1 + 1 :=
  h.isBent.card_le_of_hull q hq hind

end DefectTQFT

end
