/-
The symmetric local lemma of Lovász for finitely many finite choices.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local lemma

Finitely many values are chosen from a finite set.  If every unwanted event depends on few of
the choices, holds for a small proportion of all choices, and shares choices with few other
events, then some choice avoids all events.  The proof is by counting.

## Main results

* `ContactOpenBook.exists_forall_notMem`: the symmetric local lemma.
-/

open Finset

namespace ContactOpenBook

variable {ι V Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Two sets of choices that depend on complementary coordinates meet in the product
proportion. -/
theorem card_inter_mul_card_univ (Γ : Finset ι) {A B : Finset (ι → V)}
    (hA : ∀ ω ω', (∀ i ∈ Γ, ω i = ω' i) → ω ∈ A → ω' ∈ A)
    (hB : ∀ ω ω', (∀ i ∉ Γ, ω i = ω' i) → ω ∈ B → ω' ∈ B) :
    #(A ∩ B) * Fintype.card (ι → V) = #(A) * #(B) := by
  rw [← Finset.card_univ, ← card_product, ← card_product]
  let σ : (ι → V) × (ι → V) → (ι → V) × (ι → V) :=
    fun p => (Γ.piecewise p.1 p.2, Γ.piecewise p.2 p.1)
  have hσ : ∀ p, σ (σ p) = p := fun p => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases hi : i ∈ Γ <;> simp [σ, hi]
  refine card_nbij' σ σ (fun p hp => ?_) (fun p hp => ?_) (fun p _ => hσ p) (fun p _ => hσ p)
  · simp only [mem_coe, mem_product, mem_inter, mem_univ, and_true] at hp ⊢
    exact ⟨hA _ _ (fun i hi => by simp [σ, hi]) hp.1, hB _ _ (fun i hi => by simp [σ, hi]) hp.2⟩
  · simp only [mem_coe, mem_product, mem_inter, mem_univ, and_true] at hp ⊢
    exact ⟨hA _ _ (fun i hi => by simp [σ, hi]) hp.1, hB _ _ (fun i hi => by simp [σ, hi]) hp.2⟩

variable [DecidableEq Q]

/-- **The local lemma.**  If each event `A q` of the finite family `s` depends only on the
choices in `Γ q`, holds for at most the proportion `P` of all choices and shares choices with at
most `Δ` events, where `4 P ≤ 1` and `4 P Δ ≤ 1`, then some choice avoids all the events. -/
theorem exists_forall_notMem [Nonempty V] (Γ : Q → Finset ι) (A : Q → Finset (ι → V))
    (hA : ∀ q ω ω', (∀ i ∈ Γ q, ω i = ω' i) → ω ∈ A q → ω' ∈ A q) (s : Finset Q) {Δ : ℕ} {P : ℝ}
    (hP : ∀ q ∈ s, (#(A q) : ℝ) ≤ P * Fintype.card (ι → V))
    (hΔ : ∀ q ∈ s, #{r ∈ s | ¬Disjoint (Γ q) (Γ r)} ≤ Δ) (hP1 : 4 * P ≤ 1)
    (h : 4 * P * Δ ≤ 1) : ∃ ω, ∀ q ∈ s, ω ∉ A q := by
  have huniv : (0 : ℝ) < Fintype.card (ι → V) := by exact_mod_cast Fintype.card_pos
  let avoid : Finset Q → Finset (ι → V) := fun T => {ω | ∀ r ∈ T, ω ∉ A r}
  have main : ∀ T ⊆ s, ∀ q ∈ s, (#(A q ∩ avoid T) : ℝ) ≤ 2 * P * #(avoid T) := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT q hq
      have hP0 : 0 ≤ P :=
        nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hP q hq)) huniv
      set T₁ := {r ∈ T | ¬Disjoint (Γ q) (Γ r)} with hT₁
      set T₂ := {r ∈ T | Disjoint (Γ q) (Γ r)} with hT₂
      have hind : (#(A q ∩ avoid T₂) : ℝ) ≤ P * #(avoid T₂) := by
        have he : (#(A q ∩ avoid T₂) : ℝ) * Fintype.card (ι → V) = #(A q) * #(avoid T₂) := by
          exact_mod_cast card_inter_mul_card_univ (Γ q) (hA q) fun ω ω' hω h => by
            simp only [avoid, mem_filter, mem_univ, true_and] at h ⊢
            exact fun r hr h' => h r hr <| hA r ω' ω (fun i hi => (hω i fun hiq =>
              disjoint_left.1 (mem_filter.1 hr).2 hiq hi).symm) h'
        refine le_of_mul_le_mul_right ?_ huniv
        rw [he, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (hP q hq) (Nat.cast_nonneg _)
      have hsub : avoid T₂ ⊆ avoid T ∪ T₁.biUnion fun r => A r ∩ avoid T₂ := fun ω hω => by
        by_cases hωT : ω ∈ avoid T
        · exact mem_union_left _ hωT
        simp only [avoid, mem_filter, mem_univ, true_and] at hωT hω
        push Not at hωT
        obtain ⟨r, hr, hωr⟩ := hωT
        refine mem_union_right _ (mem_biUnion.2 ⟨r, mem_filter.2 ⟨hr, fun hd => ?_⟩,
          mem_inter.2 ⟨hωr, by simpa [avoid] using hω⟩⟩)
        exact hω r (mem_filter.2 ⟨hr, hd⟩) hωr
      have hsum : (∑ r ∈ T₁, (#(A r ∩ avoid T₂) : ℝ)) ≤ #(avoid T₂) / 2 := by
        rcases T₁.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
        · rw [he, sum_empty]; positivity
        have hlt : T₂ ⊂ T := (filter_subset _ T).ssubset_of_ne fun he =>
          (mem_filter.1 hr₀).2 ((filter_eq_self.1 he) r₀ (mem_filter.1 hr₀).1)
        refine (sum_le_sum fun r hr => ih T₂ hlt (hlt.subset.trans hT) r
          (hT (mem_filter.1 hr).1)).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have hc : (#(T₁) : ℝ) ≤ Δ := by
          exact_mod_cast (card_le_card (filter_subset_filter _ hT)).trans (hΔ q hq)
        calc (#(T₁) : ℝ) * (2 * P * #(avoid T₂)) ≤ Δ * (2 * P * #(avoid T₂)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 4 * P * Δ * #(avoid T₂) / 2 := by ring
          _ ≤ #(avoid T₂) / 2 := by
              have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) #(avoid T₂))
              linarith
      have hcard : (#(avoid T₂) : ℝ) ≤ #(avoid T) + ∑ r ∈ T₁, (#(A r ∩ avoid T₂) : ℝ) := by
        rw [← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le]
        exact (card_le_card hsub).trans
          ((card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le))
      have hmono : #(A q ∩ avoid T) ≤ #(A q ∩ avoid T₂) :=
        card_le_card (inter_subset_inter_left fun ω hω => by
          simp only [avoid, mem_filter, mem_univ, true_and] at hω ⊢
          exact fun r hr => hω r (mem_filter.1 hr).1)
      calc (#(A q ∩ avoid T) : ℝ) ≤ P * #(avoid T₂) := le_trans (by exact_mod_cast hmono) hind
        _ ≤ P * (2 * #(avoid T)) := mul_le_mul_of_nonneg_left (by linarith) hP0
        _ = 2 * P * #(avoid T) := by ring
  have pos : ∀ T ⊆ s, 0 < #(avoid T) := by
    intro T
    induction T using Finset.induction with
    | empty => simp [avoid, Fintype.card_pos]
    | insert r T _ ih =>
      intro hT
      have hT' := (subset_insert r T).trans hT
      have h1 := main T hT' r (hT (mem_insert_self r T))
      have h2 : (#(avoid T) : ℝ) = #(avoid (insert r T)) + #(A r ∩ avoid T) := by
        rw [← Nat.cast_add, ← card_sdiff_add_card_inter (avoid T) (A r), inter_comm,
          show avoid (insert r T) = avoid T \ A r by ext ω; simp [avoid, and_comm]]
      have h3 : (0 : ℝ) < #(avoid T) := by exact_mod_cast ih hT'
      exact_mod_cast (show (0 : ℝ) < #(avoid (insert r T)) by
        nlinarith)
  obtain ⟨ω, hω⟩ := card_pos.1 (pos s subset_rfl)
  exact ⟨ω, by simpa [avoid] using hω⟩

end ContactOpenBook
