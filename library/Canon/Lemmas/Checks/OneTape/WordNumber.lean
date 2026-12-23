/-
Words over a finite alphabet as numbers, written and read in binary notation by machines.
-/
import Canon.Lemmas.TM2.Transducer
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.ZMod.Basic

/-!
# Words as numbers

The letters of an alphabet are numbered.  A word is turned into a number by writing, for every
letter, a binary digit `1` and as many digits `0` as the number of the letter says.  Machines that
read their input letter by letter translate words to these numbers, in binary notation, and back.

## Main definitions

* `Checks.OneTape.wordNumber e w`: the number of the word `w`.

## Main results

* `Checks.OneTape.primrec_wordNumber`: it is a primitive recursive function of the word.
* `Checks.OneTape.exists_toNumber`: a machine translates words to their numbers.
* `Checks.OneTape.exists_ofNumber`: a machine translates the numbers to the words.
* `Checks.OneTape.wordNumber_injective`: distinct words have distinct numbers.
-/

namespace Checks.OneTape

open Turing Turing.PartrecToTM2

/-- The binary notation of an odd number. -/
theorem trNat_two_mul_add_one (n : ℕ) : trNat (2 * n + 1) = Γ'.bit1 :: trNat n := by
  have h : ((2 * n + 1 : ℕ) : Num) = (n : Num).bit1 := by
    rw [← Num.to_nat_inj]
    simp [two_mul]
  rw [trNat, trNat, h]
  cases (n : Num) <;> rfl

/-- The binary notation of an even number. -/
theorem trNat_two_mul {n : ℕ} (hn : n ≠ 0) : trNat (2 * n) = Γ'.bit0 :: trNat n := by
  have h : ((2 * n : ℕ) : Num) = (n : Num).bit0 := by
    rw [← Num.to_nat_inj]
    simp [two_mul]
  have h' : (n : Num) ≠ 0 := fun h => hn (by rw [← Num.to_of_nat n, h]; rfl)
  rw [trNat, trNat, h]
  cases e : (n : Num) with
  | zero => exact absurd e h'
  | pos p => rfl

/-- The binary notation of an odd multiple of a power of two. -/
theorem trNat_two_pow_mul (k n : ℕ) :
    trNat (2 ^ k * (2 * n + 1)) = List.replicate k Γ'.bit0 ++ Γ'.bit1 :: trNat n := by
  induction k with
  | zero => rw [pow_zero, one_mul, trNat_two_mul_add_one]; rfl
  | succ k ih =>
    rw [pow_succ', mul_assoc, trNat_two_mul (by positivity), ih]
    rfl

variable {Γ : Type} {N : ℕ} (e : Γ ≃ Fin N)

/-- The number of a word: in binary notation, every letter is written as a digit `1` and as many
digits `0` as its number says. -/
def wordNumber (w : List Γ) : ℕ :=
  w.foldl (fun n a => 2 ^ (e a : ℕ) * (2 * n + 1)) 0

/-- The number of a word with one more letter. -/
theorem wordNumber_append_singleton (w : List Γ) (a : Γ) :
    wordNumber e (w ++ [a]) = 2 ^ (e a : ℕ) * (2 * wordNumber e w + 1) := by
  simp [wordNumber]

/-- The number of a word is a primitive recursive function of the word. -/
theorem primrec_wordNumber [Primcodable Γ] : Primrec (wordNumber e) := by
  have : Finite Γ := .of_equiv _ e.symm
  have h : Primrec fun a => 2 ^ (e a : ℕ) := .dom_finite _
  exact .list_foldl .id (.const 0) (Primrec.nat_mul.comp (h.comp (.comp .snd .snd))
    (Primrec.nat_double_succ.comp (.comp .fst .snd))).to₂

/-- A machine translates words to their numbers in binary notation. -/
theorem exists_toNumber : ∃ M : TM2ComputableAux Γ Γ',
    ∀ w, ∃ t, Complexity.OutputsWithin M w (trList [wordNumber e w]) t := by
  let _ : Fintype Γ := .ofEquiv _ e.symm
  let _ : DecidableEq Γ := e.decidableEq
  let step (q : Bool) (a : Γ) : Bool × List Γ' :=
    (true, List.replicate (e a) .bit0 ++ .bit1 :: if q then [] else [.cons])
  let out (q : Bool) : List Γ' := if q then [] else [.cons]
  refine ⟨FinTM2.transAux false step out, fun w => ⟨w.length + 1, ?_⟩⟩
  have h : ∀ (w : List Γ) (n : ℕ), FinTM2.transRun step out true w (trNat n ++ [.cons]) =
      trNat (w.foldl (fun n a => 2 ^ (e a : ℕ) * (2 * n + 1)) n) ++ [.cons] := fun w => by
    induction w with
    | nil => exact fun n => rfl
    | cons a w ih =>
      intro n
      rw [List.foldl_cons, ← ih, trNat_two_pow_mul]
      simp [FinTM2.transRun, step]
  have h' : FinTM2.transRun step out false w [] = trList [wordNumber e w] := by
    cases w with
    | nil => simp [FinTM2.transRun, out, wordNumber, trList]
    | cons a w =>
      rw [wordNumber, List.foldl_cons, trList, trList, ← h, trNat_two_pow_mul]
      simp [FinTM2.transRun, step]
  rw [← h']
  exact FinTM2.transAux_outputsInTime false step out w

/-- A machine translates the numbers of words, in binary notation, to the words. -/
theorem exists_ofNumber : ∃ M : TM2ComputableAux Γ' Γ,
    ∀ w, ∃ t, Complexity.OutputsWithin M (trList [wordNumber e w]) w t := by
  let _ : Fintype Γ := .ofEquiv _ e.symm
  let _ : DecidableEq Γ := e.decidableEq
  let step (q : ZMod (N + 1)) : Γ' → ZMod (N + 1) × List Γ
    | .bit0 => (q + 1, [])
    | .bit1 => (0, if h : q.val < N then [e.symm ⟨q.val, h⟩] else [])
    | _ => (0, [])
  let out (_ : ZMod (N + 1)) : List Γ := []
  refine ⟨FinTM2.transAux 0 step out, fun w => ⟨(trList [wordNumber e w]).length + 1, ?_⟩⟩
  have h : ∀ (k : ℕ) (q : ZMod (N + 1)) (l : List Γ') (u : List Γ),
      FinTM2.transRun step out q (List.replicate k .bit0 ++ l) u =
        FinTM2.transRun step out (q + k) l u := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro q l u
      rw [Nat.cast_succ, add_comm (k : ZMod (N + 1)), ← add_assoc, ← ih]
      rfl
  have h' : ∀ u : List Γ, FinTM2.transRun step out 0 (trNat (wordNumber e w) ++ [.cons]) u =
      w ++ u := by
    induction w using List.reverseRecOn with
    | nil => exact fun u => by simp [wordNumber, FinTM2.transRun, step, out]
    | append_singleton w a ih =>
      intro u
      rw [wordNumber_append_singleton, trNat_two_pow_mul, List.append_assoc, h, zero_add]
      have h₁ : ((e a : ℕ) : ZMod (N + 1)).val = e a := ZMod.val_cast_of_lt (by omega)
      simpa [FinTM2.transRun, step, h₁] using ih (a :: u)
  have h₁ := FinTM2.transAux_outputsInTime 0 step out (trList [wordNumber e w])
  rwa [show FinTM2.transRun step out 0 (trList [wordNumber e w]) [] = w from
    (h' []).trans (List.append_nil w)] at h₁

/-- Distinct words have distinct numbers. -/
theorem wordNumber_injective : Function.Injective (wordNumber e) := fun v w h => by
  obtain ⟨M, hM⟩ := exists_ofNumber e
  obtain ⟨s, hs⟩ := hM v
  obtain ⟨t, ht⟩ := hM w
  exact hs.unique (h ▸ ht)

end Checks.OneTape
