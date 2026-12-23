/-
One subsequence for countably many conditions.
-/
import Mathlib.Data.Countable.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Set

/-!
# One subsequence for countably many conditions

## Main results

* `FarTopology.InstantonClosed.exists_subseq_forall`: the diagonal subsequence.
-/

open Filter

namespace FarTopology.InstantonClosed

/-- **The diagonal subsequence**: countably many properties of subsequences, each stable under
eventual refinement and reached by refining any subsequence, hold for one subsequence. -/
theorem exists_subseq_forall {ι : Type*} [Countable ι] {p : ι → (ℕ → ℕ) → Prop}
    (hext : ∀ i (φ Φ ψ : ℕ → ℕ), p i φ → Tendsto ψ atTop atTop → (∀ᶠ n in atTop, Φ n = φ (ψ n)) →
      p i Φ)
    (hex : ∀ i (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ p i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, p i φ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨id, strictMono_id, fun i => isEmptyElim i⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat ι
  choose ψ hψ hp using fun m (φ : {φ : ℕ → ℕ // StrictMono φ}) => hex (u m) φ.1 φ.2
  set Φ : ℕ → {φ : ℕ → ℕ // StrictMono φ} := fun m =>
    Nat.rec ⟨id, strictMono_id⟩ (fun k φ => ⟨φ.1 ∘ ψ k φ, φ.2.comp (hψ k φ)⟩) m
  have hΦ : ∀ m, (Φ (m + 1)).1 = (Φ m).1 ∘ ψ m (Φ m) := fun _ => rfl
  have hchain : ∀ m n, m ≤ n → ∃ χ : ℕ → ℕ, StrictMono χ ∧ (Φ n).1 = (Φ m).1 ∘ χ := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n _ ih =>
      obtain ⟨χ, hχ, he⟩ := ih
      exact ⟨χ ∘ ψ n (Φ n), hχ.comp (hψ n _), by rw [hΦ, he, Function.comp_assoc]⟩
  refine ⟨fun n => (Φ n).1 n, strictMono_nat_of_lt_succ fun n => ?_, fun i => ?_⟩
  · rw [hΦ]
    exact (Φ n).2 (n.lt_succ_self.trans_le ((hψ n (Φ n)).id_le _))
  · obtain ⟨m, rfl⟩ := hu i
    choose χ hχ he using hchain (m + 1)
    refine hext _ _ _ (fun n => if h : m + 1 ≤ n then χ n h n else 0) (hp m (Φ m))
      (tendsto_atTop_mono' atTop ?_ tendsto_id) ?_
    · filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      show n ≤ _
      rw [dif_pos hn]
      exact (hχ n hn).id_le n
    · filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      rw [dif_pos hn, ← hΦ]
      exact congrFun (he n hn) n

end FarTopology.InstantonClosed
