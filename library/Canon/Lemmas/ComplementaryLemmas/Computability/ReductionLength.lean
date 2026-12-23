/-
The length of the solutions that a polynomial-time reduction produces.
-/
import Canon.Complexity.Oracle
import Canon.Lemmas.Complexity.OracleRun
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Mathlib.Data.List.TakeWhile

/-!
# Reductions and the length of solutions

If a search problem reduces in polynomial time to another one, then its solvable instances have
solutions of polynomial length, however long the solutions of the other problem are: the answers
of the oracle have to be copied letter by letter.  So no problem with exponentially long solutions
reduces to the problem of doubling a part of a word, although such solutions arise when the answers
to a linear number of questions are used as the next questions without being read.

## Main statements

* `ComplementaryLemmas.exists_solution_length_le`: the bound for the length of solutions.
* `ComplementaryLemmas.doubleTail`: the function that takes `1ᵃ⁺¹0w` to `1ᵃ0ww`.
* `ComplementaryLemmas.iterate_doubleTail`: after `n` applications to `1ⁿ01` it has written `0` and `2ⁿ`
  letters `1`.
* `ComplementaryLemmas.not_polyTimeTuringReducibleRel_doubleTail`: to apply `doubleTail` until the first
  letter is not `1` does not reduce to applying it once.
-/

namespace ComplementaryLemmas

open Complexity StateTransition Turing

/-- **Reductions produce solutions of polynomial length.** -/
theorem exists_solution_length_le {Γ₁ Γ₁' Γ₂ Γ₂' : Type} {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (h : PolyTimeTuringReducibleRel S R) :
    ∃ q : Polynomial ℕ, ∀ w, (∃ v, S w v) → ∃ v, S w v ∧ v.length ≤ q.eval w.length := by
  classical
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, ⟨-, -, -, -, hka, -⟩, -, h⟩ := h
  refine ⟨Polynomial.X + Polynomial.C (TM2.opsBound tm) * p, fun w hw => ?_⟩
  obtain ⟨c, -, hv, ⟨hrun⟩⟩ := h (fun w => if hw : ∃ u, R w u then some hw.choose else none)
    (fun w hw => ⟨hw.choose, dif_pos hw, hw.choose_spec⟩) w hw
  obtain ⟨n, hn, hrun⟩ := nonempty_evalsToInTime_iff.1 ⟨hrun⟩
  have hlen := length_le_of_stepsTo_oracleStep tm kq ka qs as _ hrun hka.symm
  have hinit : ((initList tm (w.map e₀.symm)).stk tm.k₁).length ≤ w.length := by
    rw [TM2.length_initList_stk]
    split_ifs <;> simp
  refine ⟨_, hv, ?_⟩
  rw [List.length_map]
  refine (hlen.trans (Nat.add_le_add_right hinit _)).trans ?_
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  gcongr

/-! ### Doubling -/

/-- One letter `1` at the beginning of a word is removed, and what follows the first letter `0` is
written twice: `1ᵃ⁺¹0w` becomes `1ᵃ0ww`.  A word without the letter `0` is treated as if a `0`
followed it. -/
def doubleTail (y : List Bool) : List Bool :=
  (y.takeWhile id).tail ++ false :: ((y.dropWhile id).tail ++ (y.dropWhile id).tail)

/-- The result is at most about twice as long as the word. -/
theorem length_doubleTail_le (y : List Bool) : (doubleTail y).length ≤ 2 * y.length + 1 := by
  have h := congrArg List.length (y.takeWhile_append_dropWhile (p := id))
  rw [List.length_append] at h
  simp only [doubleTail, List.length_append, List.length_cons, List.length_tail]
  omega

/-- Every application removes one letter `1` from the beginning. -/
theorem takeWhile_doubleTail (y : List Bool) :
    (doubleTail y).takeWhile id = (y.takeWhile id).tail := by
  have h : ∀ b ∈ (y.takeWhile id).tail, id b = true := fun b hb =>
    List.mem_takeWhile_imp (List.mem_of_mem_tail hb)
  rw [doubleTail, List.takeWhile_append_of_pos h, List.takeWhile_cons_of_neg (by simp),
    List.append_nil]

theorem doubleTail_replicate (n k : ℕ) :
    doubleTail (List.replicate (n + 1) true ++ false :: List.replicate k true) =
      List.replicate n true ++ false :: List.replicate (2 * k) true := by
  have h : ∀ b ∈ List.replicate (n + 1) true, id b = true := fun b hb => List.eq_of_mem_replicate hb
  rw [doubleTail, List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h,
    List.takeWhile_cons_of_neg (by simp), List.dropWhile_cons_of_neg (by simp), List.append_nil,
    List.tail_cons, ← List.replicate_add, two_mul, List.tail_replicate, Nat.add_sub_cancel]

/-- **Exponential growth**: `n` applications take `1ⁿ01ᵏ` to `0` followed by `2ⁿk` letters `1`. -/
theorem iterate_doubleTail (n k : ℕ) :
    doubleTail^[n] (List.replicate n true ++ false :: List.replicate k true) =
      false :: List.replicate (2 ^ n * k) true := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, doubleTail_replicate, ih, pow_succ, mul_assoc]

/-- The word `z` arises from `x` by `doubleTail`, applied as long as the first letter is `1`. -/
def IsDoubling (x z : List Bool) : Prop :=
  doubleTail^[(x.takeWhile id).length] x = z

/-- The doubling of `1ⁿ01` has exponential length. -/
theorem length_of_isDoubling {n : ℕ} {z : List Bool}
    (h : IsDoubling (List.replicate n true ++ [false, true]) z) : z.length = 2 ^ n + 1 := by
  have hn : ∀ b ∈ List.replicate n true, id b = true := fun b hb => List.eq_of_mem_replicate hb
  rw [IsDoubling, List.takeWhile_append_of_pos hn, List.takeWhile_cons_of_neg (by simp),
    List.append_nil, List.length_replicate] at h
  rw [← h, show [false, true] = false :: List.replicate 1 true from rfl, iterate_doubleTail]
  simp

/-- **No reduction to a single step**: to apply `doubleTail` as long as the first letter is `1` does
not reduce in polynomial time to applying it once. -/
theorem not_polyTimeTuringReducibleRel_doubleTail :
    ¬ PolyTimeTuringReducibleRel IsDoubling fun y z => doubleTail y = z := by
  intro h
  obtain ⟨q, hq⟩ := exists_solution_length_le h
  obtain ⟨n, hn⟩ := (q.comp (Polynomial.X + 2)).exists_eval_lt_two_pow
  obtain ⟨z, hz, hlen⟩ := hq (List.replicate n true ++ [false, true]) ⟨_, rfl⟩
  have he : (q.comp (Polynomial.X + 2)).eval n = q.eval (n + 2) := by simp
  rw [length_of_isDoubling hz, List.length_append, List.length_replicate] at hlen
  exact absurd (hlen.trans_lt (he ▸ hn)) (by omega)

end ComplementaryLemmas
