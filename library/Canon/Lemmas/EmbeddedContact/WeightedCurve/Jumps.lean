import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Jumps of an energy

A sequence of real functions `e n`, the energies, is bounded and nearly increasing for large `n`.
Then a family of sequences of times whose distances tend to infinity and at which the energy
increases by a fixed amount has a bounded number of members (`EmbeddedContact.HasJumps.card_le`),
and there is one with the largest number (`EmbeddedContact.exists_hasJumps`).

## Main definitions

* `EmbeddedContact.HasJumps`: such a family.
-/

open Filter

namespace EmbeddedContact

/-- A choice for each place that gets better as conditions hold later. -/
theorem exists_seq_eventually {X : Type*} [Nonempty X] {P : ℕ → ℕ → X → Prop}
    (hP : ∀ K K' n x, K ≤ K' → P K' n x → P K n x) (h : ∀ K, ∀ᶠ n in atTop, ∃ x, P K n x) :
    ∃ x : ℕ → X, ∀ K, ∀ᶠ n in atTop, P K n (x n) := by
  classical
  have h1 (n : ℕ) : ∃ x, (∃ x, P (Nat.findGreatest (fun K => ∃ x, P K n x) n) n x) →
      P (Nat.findGreatest (fun K => ∃ x, P K n x) n) n x := by
    by_cases h2 : ∃ x, P (Nat.findGreatest (fun K => ∃ x, P K n x) n) n x
    · obtain ⟨x, hx⟩ := h2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary X, fun h3 => (h2 h3).elim⟩
  choose x hx using h1
  refine ⟨x, fun K => ?_⟩
  filter_upwards [h K, eventually_ge_atTop K] with n hn hKn
  exact hP _ _ _ _ (Nat.le_findGreatest hKn hn)
    (hx n (Nat.findGreatest_spec (P := fun K => ∃ x, P K n x) hKn hn))

/-- Sequences of places in the gaps between sequences whose distances tend to infinity. -/
theorem exists_gap {k : ℕ} {a : ℕ → Fin k → ℝ}
    (h : ∀ i j, i < j → Tendsto (fun n => a n j - a n i) atTop atTop) (j : Fin (k + 1)) :
    ∃ g : ℕ → ℝ, (∀ i : Fin k, i.castSucc < j → Tendsto (fun n => g n - a n i) atTop atTop) ∧
      ∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a n i - g n) atTop atTop := by
  obtain ⟨g, hg⟩ := exists_seq_eventually (X := ℝ) (P := fun K n g =>
      (∀ i : Fin k, i.castSucc < j → a n i + K ≤ g) ∧ ∀ i : Fin k, j ≤ i.castSucc → g + K ≤ a n i)
    (fun K K' n g hK hg => by
      have hK : (K : ℝ) ≤ K' := Nat.cast_le.2 hK
      exact ⟨fun i hi => by linarith [hg.1 i hi], fun i hi => by linarith [hg.2 i hi]⟩) fun K => by
      have h1 : ∀ᶠ n in atTop, ∀ i i' : Fin k, i < i' → 2 * (K : ℝ) < a n i' - a n i := by
        refine eventually_all.2 fun i => eventually_all.2 fun i' => ?_
        by_cases hi : i < i'
        · exact ((h i i' hi).eventually_gt_atTop _).mono fun n hn _ => hn
        · exact .of_forall fun n h => (hi h).elim
      refine h1.mono fun n hn => ?_
      obtain ⟨g, hg, hg'⟩ := Order.exists_between_finsets
        ((Finset.univ.filter fun i : Fin k => i.castSucc < j).image fun i => a n i + K)
        ((Finset.univ.filter fun i : Fin k => j ≤ i.castSucc).image fun i => a n i - K) (by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            forall_exists_index, and_imp]
          rintro _ i hi rfl _ i' hi' rfl
          linarith [hn i i' (Fin.castSucc_lt_castSucc_iff.1 (hi.trans_le hi'))])
      refine ⟨g, fun i hi => (hg _ (Finset.mem_image_of_mem _ (by simpa using hi))).le,
        fun i hi => ?_⟩
      linarith [hg' _ (Finset.mem_image_of_mem (fun i => a n i - K) (a := i) (by simpa using hi))]
  refine ⟨g, fun i hi => tendsto_atTop.2 fun x => ?_, fun i hi => tendsto_atTop.2 fun x => ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_ge x
    exact (hg K).mono fun n hn => by linarith [hn.1 i hi]
  · obtain ⟨K, hK⟩ := exists_nat_ge x
    exact (hg K).mono fun n hn => by linarith [hn.2 i hi]

/-- Sequences of times whose distances tend to infinity and at which the energy jumps. -/
structure HasJumps (e : ℕ → ℝ → ℝ) (ħ : ℝ) (φ : ℕ → ℕ) {k : ℕ} (a : ℕ → Fin k → ℝ) : Prop where
  strictMono : StrictMono φ
  tendsto : ∀ i j, i < j → Tendsto (fun n => a n j - a n i) atTop atTop
  jump : ∀ i, ∃ R, ∀ᶠ n in atTop, e (φ n) (a n i - R) + ħ ≤ e (φ n) (a n i + R)

namespace HasJumps

variable {e : ℕ → ℝ → ℝ} {ħ : ℝ} {φ : ℕ → ℕ} {k : ℕ} {a : ℕ → Fin k → ℝ}

/-- Subsequences. -/
theorem comp (h : HasJumps e ħ φ a) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    HasJumps e ħ (φ ∘ ψ) (a ∘ ψ) where
  strictMono := h.strictMono.comp hψ
  tendsto i j hij := (h.tendsto i j hij).comp hψ.tendsto_atTop
  jump i := (h.jump i).imp fun _ hR => hψ.tendsto_atTop.eventually hR

/-- One more sequence in a gap. -/
theorem insertNth (h : HasJumps e ħ φ a) {b : ℕ → ℝ} {j : Fin (k + 1)}
    (h₁ : ∀ i : Fin k, i.castSucc < j → Tendsto (fun n => b n - a n i) atTop atTop)
    (h₂ : ∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a n i - b n) atTop atTop)
    (hb : ∃ R, ∀ᶠ n in atTop, e (φ n) (b n - R) + ħ ≤ e (φ n) (b n + R)) :
    HasJumps e ħ φ fun n => j.insertNth (α := fun _ => ℝ) (b n) (a n) where
  strictMono := h.strictMono
  tendsto i i' hi := by
    rcases j.eq_self_or_eq_succAbove i with h3 | ⟨x, rfl⟩ <;>
      rcases j.eq_self_or_eq_succAbove i' with h4 | ⟨x', rfl⟩
    · exact (hi.ne (h3.trans h4.symm)).elim
    · subst h3
      simpa using h₂ x' ((Fin.lt_succAbove_iff_le_castSucc _ _).1 hi)
    · subst h4
      simpa using h₁ x ((Fin.succAbove_lt_iff_castSucc_lt _ _).1 hi)
    · simpa using h.tendsto x x' (Fin.succAbove_lt_succAbove_iff.1 hi)
  jump i := by
    rcases j.eq_self_or_eq_succAbove i with rfl | ⟨x, rfl⟩
    · simpa using hb
    · simpa using h.jump x

/-- The number of jumps is bounded. -/
theorem card_le (h : HasJumps e ħ φ a) {L : ℝ} (hL : ∀ n s, |e n s| ≤ L)
    (hmono : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t → e n s ≤ e n t + ε) (hħ : 0 < ħ) :
    k * (ħ / 2) ≤ 2 * L := by
  choose R hR using h.jump
  have h1 (i : ℕ) (hi : i < k) : ∀ᶠ n in atTop,
      -L + (i + 1) * (ħ / 2) ≤ e (φ n) (a n ⟨i, hi⟩ + R ⟨i, hi⟩) := by
    induction i with
    | zero =>
      filter_upwards [hR ⟨0, hi⟩] with n hn
      have := (abs_le.1 (hL (φ n) (a n ⟨0, hi⟩ - R ⟨0, hi⟩))).1
      push_cast
      linarith
    | succ i ih =>
      have hi' : i < k := (Nat.lt_succ_self i).trans hi
      filter_upwards [ih hi', hR ⟨i + 1, hi⟩, h.strictMono.tendsto_atTop.eventually
        (hmono (ħ / 2) (half_pos hħ)), (h.tendsto ⟨i, hi'⟩ ⟨i + 1, hi⟩
          (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))).eventually_ge_atTop
            (R ⟨i, hi'⟩ + R ⟨i + 1, hi⟩)] with n h2 h3 h4 h5
      have h6 := h4 (a n ⟨i, hi'⟩ + R ⟨i, hi'⟩) (a n ⟨i + 1, hi⟩ - R ⟨i + 1, hi⟩) (by linarith)
      push_cast
      linarith
  rcases k with _ | k
  · have := (abs_nonneg _).trans (hL 0 0)
    simpa using this
  · obtain ⟨n, hn⟩ := (h1 k (Nat.lt_succ_self k)).exists
    have := (abs_le.1 (hL (φ n) (a n ⟨k, Nat.lt_succ_self k⟩ + R ⟨k, Nat.lt_succ_self k⟩))).2
    push_cast
    linarith

end HasJumps

/-- There is a family of jumps with the largest number. -/
theorem exists_hasJumps {e : ℕ → ℝ → ℝ} {ħ L : ℝ} (hL : ∀ n s, |e n s| ≤ L)
    (hmono : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t → e n s ≤ e n t + ε) (hħ : 0 < ħ) :
    ∃ (k : ℕ) (φ : ℕ → ℕ) (a : ℕ → Fin k → ℝ), HasJumps e ħ φ a ∧
      ∀ (φ' : ℕ → ℕ) (a' : ℕ → Fin (k + 1) → ℝ), ¬ HasJumps e ħ φ' a' := by
  by_contra! h
  have h1 (k : ℕ) : ∃ (φ : ℕ → ℕ) (a : ℕ → Fin k → ℝ), HasJumps e ħ φ a := by
    induction k with
    | zero => exact ⟨id, fun _ => Fin.elim0, strictMono_id, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨φ, a, ha⟩ := ih
      exact h k φ a ha
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * L / (ħ / 2))
  obtain ⟨φ, a, ha⟩ := h1 k
  rw [div_lt_iff₀ (half_pos hħ)] at hk
  linarith [ha.card_le hL hmono hħ]

end EmbeddedContact
