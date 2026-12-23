/-
The ranks of a graph obey the rules of expansions.
-/
import Canon.Lemmas.Cluster.Bipartite.TruncationValues
import Canon.Lemmas.Cluster.ResidueRank.Move.Reflection

/-!
# The rules of expansions for residue ranks

The numbers `graphRank K E γ β` obey `Cluster.IsExpansionRule` and `Cluster.IsReflectionRule` for
the numbers of edges of `E` between two vertices.

## Main results

* `Cluster.ResidueRank.isExpansionRule_graphRank`.
* `Cluster.ResidueRank.isReflectionRule_graphRank`.
* `Cluster.ResidueRank.graphRank_eq_one`: the corner of an independent set.
-/

noncomputable section

open Finset

namespace Cluster.ResidueRank

variable {K : Type*} [Field K] [CharZero K]

/-- At the full sizes on an independent set the rank is one. -/
theorem graphRank_eq_one {ι : Type*} [Fintype ι] {E : Finset (ι × ι)} {γ : ι → ℤ} {β : ι → ℕ}
    (hβ : ∀ k, β k = 0 ∨ β k = (γ k).toNat) (hE : ∀ e ∈ E, β e.1 = 0 ∨ β e.2 = 0) :
    graphRank K E γ β = 1 := by
  classical
  have h := graphRank_reflection (K := K) (U := univ.filter fun k => β k ≠ 0) (T := ∅)
    (disjoint_empty_left _) (E := E) (fun e he => ⟨by simpa [or_iff_not_imp_left] using hE e he,
      by simp⟩) (a := fun _ _ => 0) (fun k j => by simp) (γ := γ) (γ' := γ) (by simp)
    (fun _ _ => rfl) (μ := β) (fun k hk => by simpa using hk)
    (fun k => by rcases hβ k with h | h <;> omega)
  have hbox : Fintype.piFinset (fun k => if k ∈ (∅ : Finset ι) then range ((γ k).toNat + 1)
      else {0}) = {0} := by
    ext ν
    simp [funext_iff]
  have hκ : (fun k => if k ∈ univ.filter (fun k => β k ≠ 0) then (γ k).toNat - β k else 0) = 0 := by
    funext k
    rcases hβ k with h | h <;> simp [h]
  simp only [hbox, prod_empty, one_mul, mul_one, sum_singleton, add_zero, hκ, graphRank_zero] at h
  exact_mod_cast h

variable {m : ℕ} {ex : Finset (Fin m)} {E : Finset (ex × ex)} {a : ex → ex → ℕ}

/-- **The ranks of a graph obey the rule of expansions.** -/
theorem isExpansionRule_graphRank
    (ha : ∀ k l, a k l = (if (k, l) ∈ E then 1 else 0) + (if (l, k) ∈ E then 1 else 0)) :
    IsExpansionRule a (graphRank K E) where
  zero γ := graphRank_zero E γ
  move T U γ γ' hTU hTT hUU hpos hT hoff μ hμ := by
    rw [mem_expansionBox] at hμ
    have hμ0 : ∀ k ∉ U, μ k = 0 := fun k hk => by simpa [hk] using hμ k
    have hμn : ∀ k, μ k ≤ (γ k).toNat := fun k => by
      by_cases hk : k ∈ U
      · simpa [hk] using hμ k
      · simp [hμ0 k hk]
    have hE : ∀ e ∈ E, ¬(e.1 ∈ U ∧ e.2 ∈ U) ∧ ¬(e.1 ∈ T ∧ e.2 ∈ T) := fun e he => by
      have h1 : a e.1 e.2 ≠ 0 := by
        rw [ha, if_pos (by simpa using he)]
        omega
      exact ⟨fun h => h1 (hUU _ h.1 _ h.2), fun h => h1 (hTT _ h.1 _ h.2)⟩
    set b : ex → ex → ℕ := fun k j => if k ∈ U ∧ j ∈ T then a k j else 0
    have hb : ∀ j ∈ T, ∀ (f : ex → ℕ), ∑ k, b k j * f k = ∑ k ∈ U, a k j * f k := fun j hj f => by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ U), filter_mem_eq_inter, univ_inter,
        sum_eq_zero (s := univ.filter fun k => k ∉ U), add_zero]
      · exact sum_congr rfl fun k hk => by simp [b, hk, hj]
      · exact fun k hk => by simp [b, (mem_filter.1 hk).2]
    have h := graphRank_reflection (K := K) hTU hE (a := b) (fun k j => by simp only [b, ha])
      (γ := γ) (γ' := γ') (fun j hj => by
        have hcast : ∀ k ∈ U, (a k j : ℤ) * γ k = ((a k j * (γ k).toNat : ℕ) : ℤ) := fun k hk => by
          rw [Nat.cast_mul, Int.toNat_of_nonneg (hpos k (mem_union_right _ hk)).le]
        rw [hT j hj, sum_congr rfl hcast, ← Nat.cast_sum, ← hb j hj, Nat.cast_sum]
        simp) hoff hμ0 hμn
    have e : ∏ j ∈ T, (1 + MvPolynomial.X j : MvPolynomial ex ℕ) ^
        ((∑ k, b k j * μ k) + (-γ j).toNat) =
        ∏ j ∈ T, (1 + MvPolynomial.X j : MvPolynomial ex ℕ) ^ ∑ k ∈ U, a k j * μ k :=
      prod_congr rfl fun j hj => by
        rw [hb j hj, Int.toNat_of_nonpos (by have := hpos j (mem_union_left _ hj); omega), add_zero]
    rw [e] at h
    exact h

/-- **The ranks of a graph obey the rule of reflections.** -/
theorem isReflectionRule_graphRank
    (ha : ∀ k l, a k l = (if (k, l) ∈ E then 1 else 0) + (if (l, k) ∈ E then 1 else 0))
    {ε : ex → ℤ} (hε : ∀ e ∈ E, ε e.1 = 1 ↔ ε e.2 ≠ 1) :
    IsReflectionRule a ε (graphRank K E) := by
  intro γ μ hμ
  set U := univ.filter fun k => ε k ≠ 1
  set T := univ.filter fun k => ε k = 1
  rw [mem_expansionBox] at hμ
  have hμ0 : ∀ k ∉ U, μ k = 0 := fun k hk => by simpa [hk] using hμ k
  have hμn : ∀ k, μ k ≤ (γ k).toNat := fun k => by
    by_cases hk : k ∈ U
    · simpa [hk] using hμ k
    · simp [hμ0 k hk]
  have hTU : Disjoint T U := disjoint_filter_filter_not univ univ _
  have hE : ∀ e ∈ E, ¬(e.1 ∈ U ∧ e.2 ∈ U) ∧ ¬(e.1 ∈ T ∧ e.2 ∈ T) := fun e he => by
    have := hε e he
    simp only [U, T, mem_filter, mem_univ, true_and]
    tauto
  have hb : ∀ k j, j ∈ T → (if k ∈ U ∧ j ∈ T then a k j else 0) = a k j := fun k j hj => by
    simp only [U, T, mem_filter, mem_univ, true_and] at hj ⊢
    by_cases hk : ε k = 1
    · rw [if_neg (by simp [hk]), ha, if_neg, if_neg] <;> intro hc <;>
        have := hε _ hc <;> simp_all
    · rw [if_pos ⟨hk, hj⟩]
  have h := graphRank_reflection (K := K) hTU hE
    (a := fun k j => if k ∈ U ∧ j ∈ T then a k j else 0)
    (fun k j => by simp only [ha]) (γ := γ) (γ' := signedReflect a ε γ) (fun j hj => by
      simp only [hb _ j hj]
      simp only [T, mem_filter, mem_univ, true_and] at hj
      simp only [signedReflect, hj, if_true, Int.toNat_eq_max])
    (fun k hk => by
      simp only [T, mem_filter, mem_univ, true_and] at hk
      simp [signedReflect, hk]) hμ0 hμn
  have e : ∏ j ∈ T, (1 + MvPolynomial.X j : MvPolynomial ex ℕ) ^
      ((∑ k, (if k ∈ U ∧ j ∈ T then a k j else 0) * μ k) + (-γ j).toNat) =
      ∏ j ∈ T, (1 + MvPolynomial.X j : MvPolynomial ex ℕ) ^
        ((∑ k, a k j * μ k) + (-γ j).toNat) :=
    prod_congr rfl fun j hj => by simp only [hb _ j hj]
  rw [e] at h
  refine h.trans (congrArg₂ _ rfl (sum_congr rfl fun ν hν => ?_))
  have hν0 : ∀ k ∉ T, ν k = 0 := fun k hk => by simpa [hk] using Fintype.mem_piFinset.1 hν k
  have hc : complementAt ε γ (μ + ν) =
      (fun k => if k ∈ U then (γ k).toNat - μ k else 0) + ν := by
    funext k
    simp only [complementAt, Pi.add_apply, U, mem_filter, mem_univ, true_and]
    by_cases hk : ε k = 1
    · simp [hk, hμ0 k (by simp [U, hk])]
    · simp [hk, hν0 k (by simp [T, hk])]
  rw [hc]

end Cluster.ResidueRank

end
