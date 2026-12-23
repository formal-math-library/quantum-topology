/-
The step `3 n` of the filtration by algebraically split links from the configurations of matchings.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.CrudeConverse
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BoxAverage
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.LinkFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotSpan

/-!
# Reduction to alternating sums of boxes along matchings

If the step `3 n` of the filtration by algebraically split links lies in the step `2 n` of the
Y-graph filtration, and the step `2 n + 1` of the latter in the step `3 n + 1` of the former, then
a subspace that has, for each perfect matching of the slots of `2 n` boxes without loops, the
alternating sums of suitable boxes on `3 n` strands spans the step `3 n` modulo the next one.

## Main results

* `Canon.BraidGroup.exists_strands_of_matching`
* `Canon.BraidGroup.algebraicallySplitFiltration_le_sup_of_matchings`
-/

noncomputable section

namespace Canon.BraidGroup

/-- A perfect matching of the slots of `2 n` boxes has `3 n` pairs: the slots can be numbered by
`3 n` strands, two slots having one number exactly when they are a pair. -/
theorem exists_strands_of_matching {n : ℕ} {τ : Equiv.Perm (Fin (2 * n) × Fin 3)}
    (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a) :
    ∃ t : Fin (2 * n) → Fin 3 → Fin (3 * n),
      (∀ a b : Fin (2 * n) × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b) ∧
        ∀ p, ∃ v k, t v k = p := by
  classical
  set e := Fintype.equivFin (Fin (2 * n) × Fin 3)
  set S := Finset.univ.filter fun a => e a < e (τ a) with hS
  have hS' : ∀ a, τ a ∈ S ↔ a ∉ S := fun a => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hτ a, not_lt]
    exact ⟨fun h => h.le, fun h => h.lt_of_ne fun h' => hne a (e.injective h')⟩
  have hcard : S.card = 3 * n := by
    have h : Sᶜ = S.image τ := by
      ext a
      simp only [Finset.mem_compl, Finset.mem_image]
      exact ⟨fun h => ⟨τ a, (hS' a).2 h, hτ a⟩, by rintro ⟨b, hb, rfl⟩; simpa [hS' b] using hb⟩
    have h1 := S.card_add_card_compl
    rw [h, Finset.card_image_of_injective _ τ.injective, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h1
    omega
  let N : Fin (2 * n) × Fin 3 → ↥S := fun a =>
    if h : a ∈ S then ⟨a, h⟩ else ⟨τ a, (hS' a).2 h⟩
  let q : ↥S ≃ Fin (3 * n) := S.equivFinOfCardEq hcard
  refine ⟨fun v k => q (N (v, k)), fun a b => ?_, fun p => ⟨(q.symm p).1.1, (q.symm p).1.2, ?_⟩⟩
  · rw [q.injective.eq_iff, Subtype.ext_iff]
    have hN : ∀ a, (N a : Fin (2 * n) × Fin 3) = if a ∈ S then a else τ a := fun a => by
      simp only [N]; split_ifs <;> rfl
    rw [show (a.1, a.2) = a from rfl, show (b.1, b.2) = b from rfl, hN, hN]
    constructor
    · split_ifs with ha hb hb <;> intro h
      · exact Or.inl h
      · exact Or.inr (by rw [h, hτ])
      · exact Or.inr h
      · exact Or.inl (τ.injective h)
    · rintro (rfl | rfl)
      · rfl
      · simp only [hS' a, hτ a]
        split_ifs <;> rfl
  · simp [N]

/-- If the alternating sums of boxes along the matchings lie in `P`, then `P` spans the step `3 n`
of the filtration by algebraically split links modulo the next one, the two comparisons with the
Y-graph filtration given. -/
theorem algebraicallySplitFiltration_le_sup_of_matchings {n : ℕ}
    (hT1 : algebraicallySplitFiltration ℚ (3 * n) ≤ yGraphFiltration ℚ (2 * n))
    (hT2 : yGraphFiltration ℚ (2 * n + 1) ≤ algebraicallySplitFiltration ℚ (3 * n + 1))
    (P : Submodule ℚ (HomologySphereClass →₀ ℚ))
    (hP : ∀ τ : Equiv.Perm (Fin (2 * n) × Fin 3), Function.Involutive τ → (∀ a, τ a ≠ a) →
      (∀ a, (τ a).1 ≠ a.1) → ∀ t : Fin (2 * n) → Fin 3 → Fin (3 * n),
        (∀ a b : Fin (2 * n) × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b) →
        (∀ p, ∃ v k, t v k = p) →
        ∃ x : Fin (2 * n) → Bool → pureBraidGroup (3 * n),
          (∀ v, (x v true : BraidGroup (3 * n)) * (tripleBox (t v 0) (t v 1) (t v 2))⁻¹ ∈
                pureSeries (3 * n) 2 ∧
              (x v false : BraidGroup (3 * n)) * tripleBox (t v 0) (t v 1) (t v 2) ∈
                pureSeries (3 * n) 2) ∧
            ∀ ε : Fin (2 * n) → Bool, classMap (3 * n) (fun _ => 1)
              (forgetSum Finset.univ (List.ofFn fun v => x v (ε v)).prod) ∈ P) :
    algebraicallySplitFiltration ℚ (3 * n) ≤ P ⊔ algebraicallySplitFiltration ℚ (3 * n + 1) := by
  have hF : RespectsWeight :=
    respectsWeight YGraphModel.insertionBrackets_subset_yGraphFiltration
  refine hT1.trans ((yGraphFiltration_le_span_matchingBracket hF
    (yGraphFiltration_le_span_insertionBrackets _)).trans (sup_le ?_ (hT2.trans le_sup_right)))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨τ, ⟨hτ, hne⟩, rfl⟩
  by_cases hloop : ∀ a, (τ a).1 ≠ a.1
  · obtain ⟨t, ht, hsurj⟩ := exists_strands_of_matching hτ hne
    obtain ⟨x, hx, hmem⟩ := hP τ hτ hne hloop t ht hsurj
    obtain ⟨c, hc, hdiff⟩ := exists_smul_matchingBracket_sub_mem hF hτ hne hloop t ht hsurj x hx
    have hsum : classMap (3 * n) (fun _ => 1) (∑ ε : Fin (2 * n) → Bool,
        (∏ v, cond (ε v) (1 : ℚ) (-1)) •
          forgetSum Finset.univ (List.ofFn fun v => x v (ε v)).prod) ∈ P := by
      rw [map_sum]
      exact sum_mem fun ε _ => by rw [map_smul]; exact P.smul_mem _ (hmem ε)
    have h := Submodule.smul_mem _ c⁻¹ (sub_mem
      (Submodule.mem_sup_left (T := algebraicallySplitFiltration ℚ (3 * n + 1)) hsum)
      (Submodule.mem_sup_right (hT2 hdiff)))
    rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  · push Not at hloop
    obtain ⟨a, ha⟩ := hloop
    exact Submodule.mem_sup_right (hT2 (matchingBracket_mem_of_loop hF hτ hne ha))

end Canon.BraidGroup

end
