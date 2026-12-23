/-
Vectors killed by all caps in a tensor power of a two-dimensional space.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Vectors killed by all caps

A function on the words of length `n` in two letters is said to be killed by all caps with
parameter `c` when exchanging an adjacent descent `1 0` into `0 1` divides it by `c`.  Such a
function is determined by its values on the `n + 1` words without a descent.

## Main results

* `Export.finrank_le_of_descentRelation`: such functions form a space of dimension at most
  `n + 1`.
-/

namespace Export

variable {n : ℕ}

/-- The word of length `n` with `j` zeros followed by ones. -/
def wordWithZerosFirst (n j : ℕ) : Fin n → Fin 2 := fun i => if (i : ℕ) < j then 0 else 1

/-- A word without a descent `1 0` at neighbouring places has all its zeros first. -/
theorem exists_eq_wordWithZerosFirst (s : Fin n → Fin 2)
    (h : ∀ (i j : Fin n), (i : ℕ) + 1 = j → s i = 1 → s j = 1) :
    ∃ m : Fin (n + 1), s = wordWithZerosFirst n m := by
  classical
  by_cases he : ∃ i : Fin n, s i = 1
  · have hex : ∃ m, ∃ hm : m < n, s ⟨m, hm⟩ = 1 := he.elim fun i hi => ⟨i, i.2, hi⟩
    obtain ⟨hm, h1⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, Nat.lt_succ_of_lt hm⟩, funext fun i => ?_⟩
    unfold wordWithZerosFirst
    split_ifs with hi
    · have hn : s i ≠ 1 := fun hc => Nat.find_min hex hi ⟨i.2, hc⟩
      omega
    · have key : ∀ m, Nat.find hex ≤ m → ∀ hmn : m < n, s ⟨m, hmn⟩ = 1 := fun m hle => by
        induction m, hle using Nat.le_induction with
        | base => exact fun _ => h1
        | succ m _ ih => exact fun hmn => h ⟨m, by omega⟩ ⟨m + 1, hmn⟩ rfl (ih (by omega))
      exact key i (Nat.le_of_not_lt hi) i.2
  · refine ⟨Fin.last n, funext fun i => ?_⟩
    have hn : s i ≠ 1 := fun hc => he ⟨i, hc⟩
    simp only [wordWithZerosFirst, Fin.val_last, i.2, if_true]
    omega

/-- Exchanging a descent lowers the sum of the distances of the ones from the right end. -/
theorem sum_weight_comp_swap_lt {s : Fin n → Fin 2} {i j : Fin n} (hij : (i : ℕ) + 1 = j)
    (hi : s i = 1) (hj : s j = 0) :
    ∑ l : Fin n, (n - (l : ℕ)) * (s (Equiv.swap i j l) : ℕ) <
      ∑ l : Fin n, (n - (l : ℕ)) * (s l : ℕ) := by
  have hne : i ≠ j := fun e => by subst e; omega
  rw [← Finset.sum_sdiff (Finset.subset_univ {i, j}), Finset.sum_pair hne,
    ← Finset.sum_sdiff (Finset.subset_univ {i, j})
      (f := fun l : Fin n => (n - (l : ℕ)) * (s l : ℕ)), Finset.sum_pair hne,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hi, hj]
  have hrest : ∑ l ∈ Finset.univ \ {i, j}, (n - (l : ℕ)) * (s (Equiv.swap i j l) : ℕ) =
      ∑ l ∈ Finset.univ \ {i, j}, (n - (l : ℕ)) * (s l : ℕ) :=
    Finset.sum_congr rfl fun l hl => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hl
      rw [Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]
  rw [hrest]
  have := j.2
  simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one]
  omega

variable {k : Type*} [Field k]

/-- A space of functions on two-letter words of length `n`, each of which takes at a word with a
descent `1 0` at neighbouring places `c` times its value at the word with `0 1` there instead,
has dimension at most `n + 1`. -/
theorem finrank_le_of_descentRelation (c : k) (P : Submodule k ((Fin n → Fin 2) → k))
    (hP : ∀ v ∈ P, ∀ (s : Fin n → Fin 2) (i j : Fin n), (i : ℕ) + 1 = j → s i = 1 → s j = 0 →
      v s = c * v (s ∘ Equiv.swap i j)) :
    Module.finrank k P ≤ n + 1 := by
  let F : P →ₗ[k] (Fin (n + 1) → k) :=
    (LinearMap.pi fun m : Fin (n + 1) =>
      LinearMap.proj (R := k) (φ := fun _ : Fin n → Fin 2 => k)
        (wordWithZerosFirst n m)).comp P.subtype
  suffices hF : Function.Injective F by
    simpa using LinearMap.finrank_le_finrank_of_injective hF
  refine (injective_iff_map_eq_zero F).2 fun v hv => ?_
  suffices ∀ N, ∀ s : Fin n → Fin 2, ∑ l : Fin n, (n - (l : ℕ)) * (s l : ℕ) = N → v.1 s = 0 from
    Subtype.ext (funext fun s => this _ s rfl)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hs
    by_cases hd : ∃ i j : Fin n, (i : ℕ) + 1 = j ∧ s i = 1 ∧ s j = 0
    · obtain ⟨i, j, hij, hi, hj⟩ := hd
      rw [hP v.1 v.2 s i j hij hi hj,
        ih _ (hs ▸ sum_weight_comp_swap_lt hij hi hj) (s ∘ Equiv.swap i j) rfl, mul_zero]
    · obtain ⟨m, rfl⟩ := exists_eq_wordWithZerosFirst s fun i j hij hi => by
        by_contra hj
        exact hd ⟨i, j, hij, hi, by omega⟩
      exact congrFun hv m

end Export
