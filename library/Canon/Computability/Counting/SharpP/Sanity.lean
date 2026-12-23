import Canon.Complexity.Basic.Sanity
import Canon.Complexity.ClassSharpP
import Canon.Complexity.Oracle.Sanity
import Canon.Computability.Counting.SharpP
import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.Complexity.QueryPost
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Canon.Lemmas.TM2.Countable
import Mathlib.Data.Finsupp.Encodable
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Tests for function problems and counting problems

* `ComputingProblem.eval`: its values on the complement, identity and parity problems; on words
  of length `n` it is the `n`-th map of the family; it determines the problem, and every map
  whose output length depends on the input length only is the map of a problem.
* `ComputingProblem.countValue`: the words `110`, `001`, `100` are six, one and four; the value
  is the sum of the letters weighted by falling powers of two, is less than `2 ^ a(n)`, and
  determines the word; every number below `2 ^ n` is written by a word of length `n`; zeros in
  front change nothing and a zero behind doubles; the numeral of a number is read back as that
  number, for instance the number of letters `1` of the input.
* `classFP`: a problem is in FP exactly when one machine writes its answers in polynomial time;
  the identity, the complement and the parity problems are in FP; the problem of writing `2 ^ n`
  zeros is not; FP is countable.
* `sharpP`: the class in terms of words and a test decided in polynomial time; in #P are the
  problems of counting the words of length `n`, of length `2 n`, of length `p(n)`, no word at
  all, the words `y` of length `n` for which `x y` has a letter `1`, and a decision problem of
  FP with the values `0` and `1`; zeros in front of the answers keep a problem in #P; the values
  are at most `2 ^ p(n)`; the zero problem written with `2 ^ n` digits is not in #P, nor is some
  decision problem, #P being countable; the value of a problem of #P is in
  `Complexity.classSharpP`.
* `ComputingProblem.IsSharpPHard`: the universal problem of a sequence that lists #P is #P-hard,
  so hard problems exist, some with answers of exponential length; a problem to which a hard one
  reduces is hard; a problem solved in polynomial time is hard exactly when #P lies in FP.
-/

namespace Computability.Counting.Sanity

open Turing StateTransition

section Eval

/-- The function problem given by a map `F` on binary words under which the length of `F w`
depends on the length of `w` only. -/
def ofWordMap (a : ℕ → ℕ) (F : List (Fin 2) → List (Fin 2))
    (hF : ∀ w, (F w).length = a w.length) : ComputingProblem where
  outLength := a
  toFun _ x i := (F (List.ofFn x)).get (i.cast (by rw [hF, List.length_ofFn]))

/-- The identity problem: every word is its own output. -/
def identity : ComputingProblem := ⟨fun n => n, fun _ x => x⟩

/-- The complement problem: every letter of the word is flipped. -/
def complement : ComputingProblem := ⟨fun n => n, fun _ x i => (x i).rev⟩

/-- The parity problem, a decision problem: the output is the sum of the letters modulo 2. -/
def parity : ComputingProblem := ⟨fun _ => 1, fun _ x _ => ∑ i, x i⟩

/-- The word `f(w)` has the length that `f` prescribes for the length of `w`. -/
theorem length_eval (f : ComputingProblem) (w : List (Fin 2)) :
    (f.eval w).length = f.outLength w.length := by
  simp [ComputingProblem.eval]

/-- On the word of a tuple `x` of length `n`, the map `f.eval` is the `n`-th map of the family:
the restriction of the single map to words of length `n` is `f_n`. -/
theorem eval_ofFn (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2) :
    f.eval (List.ofFn x) = List.ofFn (f.toFun n x) := by
  have key : ∀ (w : List (Fin 2)) (h : w.length = n),
      f.eval w = List.ofFn (f.toFun n fun i => w.get (i.cast h.symm)) := by
    intro w h
    subst h
    rfl
  rw [key (List.ofFn x) (List.length_ofFn)]
  congr 2
  funext i
  simp

/-- The complement of the word `100` is `011`: letters are flipped in place, in order. -/
theorem eval_complement_example : complement.eval [1, 0, 0] = [0, 1, 1] := by
  decide

/-- The identity problem returns the word `110` as it is. -/
theorem eval_identity_example : identity.eval [1, 1, 0] = [1, 1, 0] := by
  decide

/-- The parity of `1101` is odd and that of the empty word is even: a decision problem
returns a word of one letter. -/
theorem eval_parity_example : parity.eval [1, 1, 0, 1] = [1] ∧ parity.eval [] = [0] := by
  decide

/-- The map of a problem given by a word map is that word map: every map on binary words under
which the output length depends on the input length only is the map of a function problem. -/
theorem eval_ofWordMap (a : ℕ → ℕ) (F : List (Fin 2) → List (Fin 2))
    (hF : ∀ w, (F w).length = a w.length) : (ofWordMap a F hF).eval = F := by
  funext w
  apply List.ext_getElem
  · rw [length_eval, hF]
    rfl
  · intro i h₁ h₂
    simp [ComputingProblem.eval, ofWordMap]

/-- A function problem is determined by its map on binary words. -/
theorem eval_injective : Function.Injective ComputingProblem.eval := by
  intro f g h
  have hlen : f.outLength = g.outLength := by
    funext n
    have := congrArg List.length (congrFun h (List.replicate n 0))
    simpa [length_eval] using this
  obtain ⟨a, F⟩ := f
  obtain ⟨a', G⟩ := g
  dsimp only at hlen
  subst hlen
  congr 1
  funext n x
  have := congrFun h (List.ofFn x)
  rw [eval_ofFn, eval_ofFn] at this
  exact List.ofFn_injective this

/-- The map of a function problem is not any map: it never sends two words of one length to
words of different lengths. -/
theorem length_eval_eq_of_length_eq (f : ComputingProblem) {w w' : List (Fin 2)}
    (h : w.length = w'.length) : (f.eval w).length = (f.eval w').length := by
  rw [length_eval, length_eval, h]

end Eval

section CountValue

/-- The problem `f` with `k` zeros written in front of every output. -/
def padLeft (k : ℕ) (f : ComputingProblem) : ComputingProblem :=
  ⟨fun n => k + f.outLength n, fun n x => Fin.append (fun _ : Fin k => 0) (f.toFun n x)⟩

/-- The problem `f` with one zero written behind every output. -/
def zeroBehind (f : ComputingProblem) : ComputingProblem :=
  ⟨fun n => f.outLength n + 1, fun n x => Fin.append (f.toFun n x) fun _ : Fin 1 => 0⟩

/-- The problem whose output on `x` is the numeral of `a(n)` digits of the number `c(x)`, most
significant digit first: the digit at place `i` is the binary digit of `c(x)` of weight
`2 ^ (a(n) - 1 - i)`. -/
def numeral (a : ℕ → ℕ) (c : ∀ n, (Fin n → Fin 2) → ℕ) : ComputingProblem :=
  ⟨a, fun n x i => if (c n x).testBit (a n - 1 - i) then 1 else 0⟩

/-- The problem that counts the binary words of the length of its input: the output on a word
of length `n` is the letter `1` followed by `n` letters `0`. -/
def countWords : ComputingProblem := ⟨fun n => n + 1, fun _ _ i => if i = 0 then 1 else 0⟩

/-- The number written by a tuple of digits, most significant first, is the sum of the digits
weighted by the powers of two that fall from `2 ^ (a - 1)` to `1`. -/
theorem ofDigits_reverse_ofFn (a : ℕ) (d : Fin a → ℕ) :
    Nat.ofDigits 2 (List.ofFn d).reverse = ∑ i : Fin a, d i * 2 ^ (a - 1 - i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, ih,
      Fin.sum_univ_succ, List.length_reverse, List.length_ofFn]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
    rw [add_comm, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    omega

/-- The value of a counting problem is the sum of the letters of the output word, the letter at
place `i` weighted by `2 ^ (a(n) - 1 - i)`: the first letter is the most significant digit. -/
theorem countValue_eq_sum (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2) :
    f.countValue x = ∑ i : Fin (f.outLength n), (f.toFun n x i : ℕ) * 2 ^ (f.outLength n - 1 - i) :=
  ofDigits_reverse_ofFn _ _

/-- Reading the output word from left to right: each letter doubles the number read so far and
adds itself. -/
theorem countValue_eq_foldl (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2) :
    f.countValue x =
      (f.eval (List.ofFn x)).foldl (fun (m : ℕ) (b : Fin 2) => 2 * m + b.val) 0 := by
  have key : ∀ L : List (Fin 2), Nat.ofDigits 2 (L.map Fin.val).reverse =
      L.foldl (fun (m : ℕ) (b : Fin 2) => 2 * m + b.val) 0 := by
    intro L
    induction L using List.reverseRecOn with
    | nil => rfl
    | append_singleton L b ih =>
      rw [List.map_append, List.reverse_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, Nat.ofDigits_cons, List.foldl_cons, List.foldl_nil]
      rw [ih, add_comm]
  rw [eval_ofFn, ← key, List.map_ofFn]
  rfl

/-- The word `110` is the number six, `001` is one and `100` is four. -/
theorem countValue_identity_example :
    identity.countValue ![1, 1, 0] = 6 ∧ identity.countValue ![0, 0, 1] = 1 ∧
      identity.countValue ![1, 0, 0] = 4 := by
  decide

/-- The empty output word is the number zero. -/
theorem countValue_eq_zero_of_outLength (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2)
    (h : f.outLength n = 0) : f.countValue x = 0 := by
  rw [countValue_eq_sum]
  exact Finset.sum_eq_zero fun i _ => (h ▸ i).elim0

/-- A word of `a(n)` letters is a number below `2 ^ a(n)`. -/
theorem countValue_lt (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2) :
    f.countValue x < 2 ^ f.outLength n := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2)
    (l := (List.ofFn fun i => (f.toFun n x i : ℕ)).reverse) one_lt_two (by
      intro d hd
      rw [List.mem_reverse, List.mem_ofFn] at hd
      obtain ⟨i, rfl⟩ := hd
      exact (f.toFun n x i).isLt)
  rw [List.length_reverse, List.length_ofFn] at h
  exact h

/-- Two output words of one length that are the same number are the same word. -/
theorem toFun_eq_of_countValue_eq (f : ComputingProblem) {n : ℕ} (x y : Fin n → Fin 2)
    (h : f.countValue x = f.countValue y) : f.toFun n x = f.toFun n y := by
  have hd : ∀ (z : Fin n → Fin 2), ∀ d ∈ (List.ofFn fun i => (f.toFun n z i : ℕ)).reverse,
      d < 2 := by
    intro z d hd
    rw [List.mem_reverse, List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    exact (f.toFun n z i).isLt
  have h' := Nat.ofDigits_inj_of_len_eq one_lt_two (by simp) (hd x) (hd y) h
  have h'' := List.ofFn_injective (List.reverse_injective h')
  funext i
  exact Fin.val_injective (congrFun h'' i)

/-- Every number below `2 ^ n` is written by a word of `n` letters. -/
theorem exists_countValue_identity_eq {n m : ℕ} (hm : m < 2 ^ n) :
    ∃ x : Fin n → Fin 2, identity.countValue x = m := by
  have hinj : Function.Injective fun x : Fin n → Fin 2 =>
      (⟨identity.countValue x, countValue_lt identity x⟩ : Fin (2 ^ n)) := by
    intro x y h
    exact toFun_eq_of_countValue_eq identity x y (congrArg Fin.val h)
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  obtain ⟨x, hx⟩ := hbij.2 ⟨m, hm⟩
  exact ⟨x, congrArg Fin.val hx⟩

/-- Zeros written in front of the output word do not change the number: answers may be padded
on the left. -/
theorem countValue_padLeft (k : ℕ) (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2) :
    (padLeft k f).countValue x = f.countValue x := by
  have h₁ : (fun i : Fin (k + f.outLength n) =>
      ((Fin.append (fun _ : Fin k => (0 : Fin 2)) (f.toFun n x) i : Fin 2) : ℕ)) =
        Fin.append (fun _ : Fin k => 0) fun i => (f.toFun n x i : ℕ) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  show Nat.ofDigits 2 (List.ofFn fun i : Fin (k + f.outLength n) =>
    ((Fin.append (fun _ : Fin k => (0 : Fin 2)) (f.toFun n x) i : Fin 2) : ℕ)).reverse = _
  rw [h₁, List.ofFn_fin_append, List.ofFn_const, List.reverse_append, Nat.ofDigits_append,
    List.reverse_replicate, Nat.ofDigits_replicate_zero, mul_zero, add_zero]
  rfl

/-- A zero written behind the output word doubles the number. -/
theorem countValue_zeroBehind (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2) :
    (zeroBehind f).countValue x = 2 * f.countValue x := by
  have h₁ : (fun i : Fin (f.outLength n + 1) =>
      ((Fin.append (f.toFun n x) (fun _ : Fin 1 => (0 : Fin 2)) i : Fin 2) : ℕ)) =
        Fin.append (fun i => (f.toFun n x i : ℕ)) fun _ : Fin 1 => 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  show Nat.ofDigits 2 (List.ofFn fun i : Fin (f.outLength n + 1) =>
    ((Fin.append (f.toFun n x) (fun _ : Fin 1 => (0 : Fin 2)) i : Fin 2) : ℕ)).reverse = _
  rw [h₁, List.ofFn_fin_append, List.reverse_append]
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, Nat.ofDigits_cons, zero_add]
  rfl

/-- The binary digits of `m` below the place `k`, each with its weight, add up to `m` modulo
`2 ^ k`. -/
theorem sum_testBit_mul_two_pow (k m : ℕ) :
    ∑ j : Fin k, (if m.testBit j then 1 else 0) * 2 ^ (j : ℕ) = m % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h0 | h1
    · simp [Nat.testBit_eq_decide_div_mod_eq, h0]
    · simp [Nat.testBit_eq_decide_div_mod_eq, h1]

/-- The numeral of `a(n)` digits of the number `c(x)` is read back as `c(x)` modulo
`2 ^ a(n)`. -/
theorem countValue_numeral (a : ℕ → ℕ) (c : ∀ n, (Fin n → Fin 2) → ℕ) {n : ℕ}
    (x : Fin n → Fin 2) : (numeral a c).countValue x = c n x % 2 ^ a n := by
  rw [countValue_eq_sum, ← sum_testBit_mul_two_pow]
  show ∑ i : Fin (a n), ((if (c n x).testBit (a n - 1 - (i : ℕ)) then (1 : Fin 2) else 0 :
    Fin 2) : ℕ) * 2 ^ (a n - 1 - (i : ℕ)) =
      ∑ j : Fin (a n), (if (c n x).testBit j then 1 else 0) * 2 ^ (j : ℕ)
  rw [← Equiv.sum_comp Fin.revPerm
    fun j : Fin (a n) => (if (c n x).testBit j then 1 else 0) * 2 ^ (j : ℕ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ((Fin.revPerm i : Fin (a n)) : ℕ) = a n - 1 - (i : ℕ) := by
    have := i.isLt
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [e]
  split_ifs <;> rfl

/-- A real counting problem: the number of letters `1` of the input, written with as many
digits as the input has letters, is read back as that number. -/
theorem countValue_numeral_card (n : ℕ) (x : Fin n → Fin 2) :
    (numeral (fun n => n) fun _ y => (Finset.univ.filter fun i => y i = 1).card).countValue x =
      (Finset.univ.filter fun i => x i = 1).card := by
  rw [countValue_numeral]
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ n.lt_two_pow_self)
  exact (Finset.card_le_univ _).trans (by simp)

/-- The letter `1` followed by `n` letters `0` is the number `2 ^ n`, the number of binary
words of length `n`. -/
theorem countValue_countWords {n : ℕ} (x : Fin n → Fin 2) :
    countWords.countValue x = Fintype.card (Fin n → Fin 2) := by
  rw [countValue_eq_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  show ∑ i : Fin (n + 1), ((if i = 0 then (1 : Fin 2) else 0 : Fin 2) : ℕ) * 2 ^ (n + 1 - 1 - i) = _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

end CountValue

open Complexity

section ClassFP

/-- The problem that writes `2 ^ n` zeros on every input of length `n`. -/
def expZeros : ComputingProblem := ⟨fun n => 2 ^ n, fun _ _ _ => 0⟩

/-- The complement problem flips every letter of a word. -/
theorem eval_complement (w : List (Fin 2)) : complement.eval w = w.map Fin.rev := by
  apply List.ext_getElem
  · simp [length_eval, complement]
  · intro i h₁ h₂
    simp [ComputingProblem.eval, complement]

/-- Membership in the class FP with one machine and one polynomial: a function problem is in the
class exactly when one stack machine writes `f(w)` on every word `w` within `p(|w|)` steps. -/
theorem mem_classFP_iff_polyFun (f : ComputingProblem) :
    f.eval ∈ Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id ↔ PolyFun f.eval := by
  refine Iff.trans (inFP_iff_nonempty_computableInPolyTime _ _ _) ?_
  rw [polyFun_iff]
  constructor
  · rintro ⟨-, -, ⟨h⟩⟩
    exact ⟨h.toTM2ComputableAux, h.time, fun a => ⟨h.outputsFun a⟩⟩
  · rintro ⟨M, p, h⟩
    exact ⟨Function.injective_id, Function.injective_id,
      ⟨⟨M, p, fun a => Classical.choice (h a)⟩⟩⟩

/-- Membership in the class FP is Mathlib's polynomial-time computability of the map on words. -/
theorem mem_classFP_iff_nonempty (f : ComputingProblem) :
    f.eval ∈ Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id ↔
      Nonempty (TM2ComputableInPolyTime id id f.eval) :=
  (inFP_iff_nonempty_computableInPolyTime _ _ _).trans
    ⟨fun h => h.2.2, fun h => ⟨Function.injective_id, Function.injective_id, h⟩⟩

/-- The identity problem returns every word as it is. -/
theorem eval_identity (w : List (Fin 2)) : identity.eval w = w := by
  apply List.ext_getElem
  · simp [length_eval, identity]
  · intro i h₁ h₂
    simp [ComputingProblem.eval, identity]

/-- Example: the identity problem is in FP. -/
theorem identity_mem_classFP : identity ∈
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) :=
  (mem_classFP_iff_polyFun identity).2
    ((polyFun_map (id : Fin 2 → Fin 2)).congr fun w => by rw [eval_identity, List.map_id])

/-- Example: the complement problem is in FP, by a machine that flips letter after letter. -/
theorem complement_mem_classFP : complement ∈
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) :=
  (mem_classFP_iff_polyFun complement).2
    ((polyFun_map Fin.rev).congr fun w => (eval_complement w).symm)

/-- The parity problem returns the sum of the letters modulo 2, as a word of one letter. -/
theorem eval_parity (w : List (Fin 2)) : parity.eval w = [w.sum] := by
  have h : parity.eval w = [∑ i : Fin w.length, w.get i] := by
    apply List.ext_getElem
    · simp [length_eval, parity]
    · intro i h₁ h₂
      simp [ComputingProblem.eval, parity]
  rw [h]
  congr 1
  conv_rhs => rw [← List.ofFn_get w]
  rw [List.sum_ofFn]

/-- Example: the parity problem is in FP, by a machine with two states that reads the word
once. -/
theorem parity_mem_classFP : parity ∈
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) := by
  refine (mem_classFP_iff_polyFun parity).2
    ((polyFun_fwdRun (fun (q a : Fin 2) => (q + a, ([] : List (Fin 2)))) (fun q => [q]) 0).congr
      fun w => ?_)
  rw [eval_parity]
  have key : ∀ (q : Fin 2) (w : List (Fin 2)),
      fwdRun (fun (q a : Fin 2) => (q + a, ([] : List (Fin 2)))) (fun q => [q]) q w =
        [q + w.sum] := by
    intro q w
    induction w generalizing q with
    | nil => simp
    | cons a w ih => simp [ih, add_assoc]
  rw [key, zero_add]

/-- Non-example: the problem that writes `2 ^ n` zeros is not in FP, since every letter of the
output costs a step. -/
theorem expZeros_notMem_classFP : expZeros ∉
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) := by
  rintro ⟨-, -, M, p, h⟩
  obtain ⟨n, hn⟩ := Polynomial.exists_eval_lt_two_pow
    (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * p)
  have h₁ := (h (List.replicate n 0)).length_le
  have h₂ : (expZeros.eval (List.replicate n 0)).length = 2 ^ n := by
    rw [length_eval, List.length_replicate]
    rfl
  simp only [id, h₂, List.length_replicate] at h₁
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hn
  omega

/-- The class FP of function problems on binary words holds the identity problem and not the
problem that writes `2 ^ n` zeros, and is the preimage of `Complexity.classFP` under the map on
words. -/
theorem classFP_word_problems :
    identity ∈ (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) ∧
    expZeros ∉ (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) ∧
    ∀ f : ComputingProblem,
      f.eval ∈ Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id ↔
      Nonempty (TM2ComputableInPolyTime id id f.eval) :=
  ⟨identity_mem_classFP, expZeros_notMem_classFP, mem_classFP_iff_nonempty⟩

/-- The function problems solved in polynomial time: the identity, the complement and the parity
problem are among them, and the problem that writes `2 ^ n` zeros, whose answer alone takes
exponential time, is not. -/
theorem classFP_examples :
    identity ∈ Computability.classFP ∧ complement ∈ Computability.classFP ∧
      parity ∈ Computability.classFP ∧ expZeros ∉ Computability.classFP :=
  ⟨identity_mem_classFP, complement_mem_classFP, parity_mem_classFP, expZeros_notMem_classFP⟩

/-- A function problem is solved in polynomial time exactly when one machine with a polynomial
clock writes its answer on every word. -/
theorem mem_computabilityClassFP_iff (f : ComputingProblem) :
    f ∈ Computability.classFP ↔ Nonempty (TM2ComputableInPolyTime id id f.eval) :=
  mem_classFP_iff_nonempty f

end ClassFP

section SharpP

/-- The decision problem of a test `A` on binary words: the answer on the word `w` is the letter
`1` if `A w` holds and the letter `0` otherwise. -/
def decisionOf (A : List (Fin 2) → Bool) : ComputingProblem :=
  ⟨fun _ => 1, fun _ x _ => if A (List.ofFn x) then 1 else 0⟩

/-- The problem of a test is a decision problem. -/
theorem isDecision_decisionOf (A : List (Fin 2) → Bool) : (decisionOf A).IsDecision :=
  fun _ => rfl

/-- The answer of the decision problem of a test, as a word of one letter. -/
theorem eval_decisionOf (A : List (Fin 2) → Bool) (w : List (Fin 2)) :
    (decisionOf A).eval w = [if A w then 1 else 0] := by
  have h : List.ofFn w.get = w := List.ofFn_get w
  simp [ComputingProblem.eval, decisionOf, h]

/-- Every decision problem is the problem of a test: of the test that its answer is the letter
`1`. -/
theorem decisionOf_eval_eq {R : ComputingProblem} (hR : R.IsDecision) :
    decisionOf (fun w => decide (R.eval w = [1])) = R := by
  apply eval_injective
  funext w
  rw [eval_decisionOf]
  have hlen : (R.eval w).length = 1 := by rw [length_eval, hR]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hlen
  rw [hb]
  fin_cases b <;> simp

/-- A decision problem accepts a word, all the letters of its answer being `1`, exactly when its
answer is the word `1`. -/
theorem forall_toFun_eq_one_iff {R : ComputingProblem} (hR : R.IsDecision) {m : ℕ}
    (v : Fin m → Fin 2) : (∀ i, R.toFun m v i = 1) ↔ R.eval (List.ofFn v) = [1] := by
  rw [eval_ofFn]
  have key : ∀ (k : ℕ) (g : Fin k → Fin 2), k = 1 → ((∀ i, g i = 1) ↔ List.ofFn g = [1]) := by
    rintro k g rfl
    simp [List.ofFn_succ, Fin.forall_fin_one]
  exact key _ _ (hR m)

/-- The class #P in terms of words: a counting problem `f` is in #P exactly when its answers
have polynomial length `q(n)` and there are a polynomial `p` and a test `A` on words, decided in
polynomial time, such that `f(x)` is the number of the words `y` of length `p(|x|)` for which `A`
accepts the word `x y`, the word `x` followed by the word `y`. -/
theorem mem_sharpP_iff (f : ComputingProblem) :
    f ∈ sharpP ↔ ∃ (q p : Polynomial ℕ) (A : List (Fin 2) → Bool),
      (∀ n, f.outLength n = q.eval n) ∧ decisionOf A ∈
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) ∧
      ∀ (n : ℕ) (x : Fin n → Fin 2), f.countValue x =
        Fintype.card {y : Fin (p.eval n) → Fin 2 // A (List.ofFn x ++ List.ofFn y) = true} := by
  constructor
  · rintro ⟨⟨q, hq⟩, p, R, hR, hFP, hf⟩
    refine ⟨q, p, fun w => decide (R.eval w = [1]), hq, ?_, fun n x => ?_⟩
    · rw [decisionOf_eval_eq hR]
      exact hFP
    · rw [hf n x]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun y => ?_)
      rw [forall_toFun_eq_one_iff hR, List.ofFn_fin_append]
      simp
  · rintro ⟨q, p, A, hq, hA, hf⟩
    refine ⟨⟨q, hq⟩, p, decisionOf A, isDecision_decisionOf A, hA, fun n x => ?_⟩
    rw [hf n x]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun y => ?_)
    rw [forall_toFun_eq_one_iff (isDecision_decisionOf A), List.ofFn_fin_append, eval_decisionOf]
    by_cases h : A (List.ofFn x ++ List.ofFn y) <;> simp [h]

/-- The decision problem of a test is in FP as soon as one machine writes the verdict of the test
in polynomial time. -/
theorem decisionOf_mem_classFP {A : List (Fin 2) → Bool}
    (h : PolyFun fun w : List (Fin 2) => [if A w then (1 : Fin 2) else 0]) :
    decisionOf A ∈ (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) :=
  (mem_classFP_iff_polyFun _).2 (h.congr fun w => (eval_decisionOf A w).symm)

/-- The decision problem of a constant test is in FP. -/
theorem decisionOf_const_mem_classFP (b : Bool) : decisionOf (fun _ => b) ∈
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) :=
  decisionOf_mem_classFP (polyFun_const _)

/-- Example: the problem of counting the binary words of the length of the input is in #P: the
certificates are the words of that length, and the verifier accepts all of them. -/
theorem countWords_mem_sharpP : countWords ∈ sharpP := by
  refine (mem_sharpP_iff _).2 ⟨Polynomial.X + 1, Polynomial.X, fun _ => true,
    fun n => by simp [countWords], decisionOf_const_mem_classFP true, fun n x => ?_⟩
  rw [countValue_countWords]
  simp

/-- Example: for every polynomial `p`, the problem that writes the numeral of `2 ^ p(n)`, the
number of the words of length `p(n)`, is in #P: certificates may be polynomially longer than
the input. -/
theorem numeral_two_pow_mem_sharpP (p : Polynomial ℕ) :
    numeral (fun n => p.eval n + 1) (fun n _ => 2 ^ p.eval n) ∈ sharpP := by
  refine (mem_sharpP_iff _).2 ⟨p + 1, p, fun _ => true, fun n => by simp [numeral],
    decisionOf_const_mem_classFP true, fun n x => ?_⟩
  rw [countValue_numeral, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))]
  simp

/-- Example: the problem that writes the numeral of `4 ^ n`, the number of the words of twice the
length of the input, is in #P, although there are only `2 ^ n` words of the length of the
input. -/
theorem numeral_four_pow_mem_sharpP :
    numeral (fun n => 2 * n + 1) (fun n _ => 4 ^ n) ∈ sharpP := by
  have h := numeral_two_pow_mem_sharpP (2 * Polynomial.X)
  have e : numeral (fun n => (2 * Polynomial.X : Polynomial ℕ).eval n + 1)
      (fun n _ => 2 ^ (2 * Polynomial.X : Polynomial ℕ).eval n) =
        numeral (fun n => 2 * n + 1) fun n _ => 4 ^ n := by
    have e₁ : ∀ n : ℕ, (2 * Polynomial.X : Polynomial ℕ).eval n = 2 * n := fun n => by simp
    have e₂ : ∀ n : ℕ, (4 : ℕ) ^ n = 2 ^ (2 * n) := fun n => by rw [pow_mul]; norm_num
    simp only [e₁, e₂]
  rwa [e] at h

/-- Example: the zero problem, written with `q(n)` digits for any polynomial `q`, is in #P: the
verifier accepts no certificate. -/
theorem numeral_zero_mem_sharpP (q : Polynomial ℕ) :
    numeral (fun n => q.eval n) (fun _ _ => 0) ∈ sharpP := by
  refine (mem_sharpP_iff _).2 ⟨q, 0, fun _ => false, fun n => rfl,
    decisionOf_const_mem_classFP false, fun n x => ?_⟩
  rw [countValue_numeral]
  simp

/-- The value of a decision problem is `1` on the words that it accepts and `0` on the others. -/
theorem countValue_of_isDecision {f : ComputingProblem} (hf : f.IsDecision) {n : ℕ}
    (x : Fin n → Fin 2) :
    f.countValue x = if f.eval (List.ofFn x) = [1] then 1 else 0 := by
  rw [countValue_eq_foldl]
  have hlen : (f.eval (List.ofFn x)).length = 1 := by rw [length_eval, hf]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hlen
  rw [hb]
  fin_cases b <;> simp

/-- Example: a decision problem in FP, read as the counting problem with the values `0` and `1`,
is in #P: no certificate is needed, the verifier is the problem itself. -/
theorem mem_sharpP_of_isDecision_of_mem_classFP {f : ComputingProblem} (hd : f.IsDecision)
    (hf : f ∈
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id)) : f ∈ sharpP := by
  refine (mem_sharpP_iff _).2 ⟨1, 0, fun w => decide (f.eval w = [1]),
    fun n => by rw [hd n, Polynomial.eval_one], by rw [decisionOf_eval_eq hd]; exact hf,
    fun n x => ?_⟩
  rw [countValue_of_isDecision hd]
  have key : ∀ (k : ℕ), k = 0 → ∀ (P : List (Fin 2) → Prop) [DecidablePred P],
      Fintype.card {y : Fin k → Fin 2 // P (List.ofFn x ++ List.ofFn y)} =
        if P (List.ofFn x) then 1 else 0 := by
    rintro k rfl P _
    by_cases h : P (List.ofFn x)
    · rw [if_pos h]
      exact Fintype.card_eq_one_iff.2 ⟨⟨Fin.elim0, by simpa using h⟩, fun y =>
        Subtype.ext (funext fun i => i.elim0)⟩
    · rw [if_neg h]
      exact Fintype.card_eq_zero_iff.2 ⟨fun y => h (by simpa using y.2)⟩
  rw [key _ (Polynomial.eval_zero) fun w => decide (f.eval w = [1]) = true]
  simp

/-- Example: the parity problem is in #P, with the values `0` and `1`. -/
theorem parity_mem_sharpP : parity ∈ sharpP :=
  mem_sharpP_of_isDecision_of_mem_classFP (fun _ => rfl) parity_mem_classFP

/-- The test that a word has a letter `1` is decided in polynomial time, by a machine with two
states that reads the word once. -/
theorem decisionOf_mem_one_mem_classFP :
    decisionOf (fun w => decide ((1 : Fin 2) ∈ w)) ∈
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id) := by
  refine decisionOf_mem_classFP ((polyFun_fwdRun
    (fun (q : Bool) (a : Fin 2) => (q || decide (a = 1), ([] : List (Fin 2))))
    (fun q => [if q then 1 else 0]) false).congr fun w => ?_)
  have key : ∀ (q : Bool) (w : List (Fin 2)),
      fwdRun (fun (q : Bool) (a : Fin 2) => (q || decide (a = 1), ([] : List (Fin 2))))
        (fun q => [if q then 1 else 0]) q w =
          [if q || decide ((1 : Fin 2) ∈ w) then 1 else 0] := by
    intro q w
    induction w generalizing q with
    | nil => simp
    | cons a w ih =>
      have e : ((q || decide (a = 1)) || decide ((1 : Fin 2) ∈ w)) =
          (q || decide ((1 : Fin 2) ∈ a :: w)) := by
        simp only [List.mem_cons, Bool.decide_or, Bool.or_assoc]
        rw [show decide (a = 1) = decide (1 = a) from decide_eq_decide.2 eq_comm]
      rw [fwdRun_cons, ih, List.nil_append, e]
  rw [key, Bool.false_or]

/-- Example: the problem that counts the words `y` of the length of the input `x` for which the
word `x y` has a letter `1` is in #P. Its value on a word of length `n` is `2 ^ n` if `x` has a
letter `1` and `2 ^ n - 1` otherwise: the value depends on the input. -/
theorem numeral_card_mem_one_mem_sharpP :
    numeral (fun n => n + 1) (fun n x => if ∃ i, x i = 1 then 2 ^ n else 2 ^ n - 1) ∈ sharpP := by
  refine (mem_sharpP_iff _).2 ⟨Polynomial.X + 1, Polynomial.X,
    fun w => decide ((1 : Fin 2) ∈ w), fun n => by simp [numeral],
    decisionOf_mem_one_mem_classFP, fun n x => ?_⟩
  have key : ∀ k, k = n → Fintype.card {y : Fin k → Fin 2 //
      decide ((1 : Fin 2) ∈ List.ofFn x ++ List.ofFn y) = true} =
        if ∃ i, x i = 1 then 2 ^ n else 2 ^ n - 1 := by
    rintro k rfl
    by_cases h : ∃ i, x i = 1
    · rw [if_pos h]
      have e : ∀ y : Fin k → Fin 2,
          decide ((1 : Fin 2) ∈ List.ofFn x ++ List.ofFn y) = true ↔ True := fun y => by
        simp only [decide_eq_true_eq, List.mem_append, List.mem_ofFn, iff_true]
        exact Or.inl h
      rw [Fintype.card_congr (Equiv.subtypeEquivRight e)]
      simp
    · rw [if_neg h]
      have e : ∀ y : Fin k → Fin 2,
          decide ((1 : Fin 2) ∈ List.ofFn x ++ List.ofFn y) = true ↔ ¬ y = fun _ => 0 := fun y => by
        simp only [decide_eq_true_eq, List.mem_append, List.mem_ofFn]
        constructor
        · rintro (h' | ⟨i, hi⟩) hy
          · exact h h'
          · rw [hy] at hi
            exact absurd hi (show ¬ ((0 : Fin 2) = 1) by decide)
        · intro hy
          by_contra hn
          refine hy (funext fun i => ?_)
          have hi : y i ≠ 1 := fun hi => hn (Or.inr ⟨i, hi⟩)
          revert hi
          generalize y i = b
          revert b
          decide
      rw [Fintype.card_congr (Equiv.subtypeEquivRight e), Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
      simp
  rw [countValue_numeral, Nat.mod_eq_of_lt]
  · exact (key _ (by simp)).symm
  · have h₁ : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self n)
    split_ifs <;> omega

/-- Zeros written in front of the answers keep a problem in #P: the answers may be padded on the
left. -/
theorem padLeft_mem_sharpP (k : ℕ) {f : ComputingProblem} (hf : f ∈ sharpP) :
    padLeft k f ∈ sharpP := by
  obtain ⟨⟨q, hq⟩, p, R, hR, hFP, hc⟩ := hf
  exact ⟨⟨Polynomial.C k + q, fun n => by simp [padLeft, hq]⟩, p, R, hR, hFP, fun n x => by
    rw [countValue_padLeft, hc]⟩

/-- Property: a problem in #P counts words of polynomial length, so its values are at most
exponential in a polynomial of the length of the input. -/
theorem exists_countValue_le_two_pow_of_mem_sharpP {f : ComputingProblem} (hf : f ∈ sharpP) :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (x : Fin n → Fin 2), f.countValue x ≤ 2 ^ p.eval n := by
  obtain ⟨-, p, R, -, -, h⟩ := hf
  refine ⟨p, fun n x => ?_⟩
  rw [h n x]
  refine (Fintype.card_subtype_le _).trans ?_
  simp

/-- Non-example: the zero problem written with `2 ^ n` digits is not in #P, although the zero
problem written with polynomially many digits is: the answers of a problem in #P have polynomial
length. -/
theorem expZeros_notMem_sharpP : expZeros ∉ sharpP := by
  rintro ⟨⟨q, hq⟩, -⟩
  obtain ⟨n, hn⟩ := Polynomial.exists_eval_lt_two_pow q
  exact absurd (hq n) (ne_of_gt hn)

/-- Two counting problems with the same lengths of answers and the same values are the same
problem. -/
theorem eq_of_outLength_eq_of_countValue_eq {f g : ComputingProblem}
    (h₁ : f.outLength = g.outLength)
    (h₂ : ∀ (n : ℕ) (x : Fin n → Fin 2), f.countValue x = g.countValue x) : f = g := by
  obtain ⟨a, F⟩ := f
  obtain ⟨a', G⟩ := g
  dsimp only at h₁
  subst h₁
  congr 1
  funext n x
  have hd : ∀ (H : Fin (a n) → Fin 2), ∀ d ∈ (List.ofFn fun i => (H i : ℕ)).reverse, d < 2 := by
    intro H d hd
    rw [List.mem_reverse, List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    exact (H i).isLt
  have h' := Nat.ofDigits_inj_of_len_eq one_lt_two (by simp) (hd (F n x)) (hd (G n x)) (h₂ n x)
  have h'' := List.ofFn_injective (List.reverse_injective h')
  funext i
  exact Fin.val_injective (congrFun h'' i)

/-- Property: the class FP is a countable set of function problems, since there are countably
many machines. -/
theorem countable_classFP :
    (ComputingProblem.eval ⁻¹' Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id).Countable := by
  have h := TM2ComputableAux.countable_computed (Γ₀ := Fin 2) (Γ₁ := Fin 2)
    (id : List (Fin 2) → List (Fin 2)) (id : List (Fin 2) → List (Fin 2)) Function.injective_id
  refine (h.preimage_of_injOn (f := ComputingProblem.eval)
    (eval_injective.injOn)).mono ?_
  intro f hf
  obtain ⟨C⟩ := (mem_classFP_iff_nonempty f).1 hf
  exact ⟨C.toTM2ComputableAux, fun w => ⟨_, ⟨C.outputsFun w⟩⟩⟩

/-- Property: the class #P is a countable set of counting problems: a problem of the class is
determined by the polynomial that gives the length of its answers, the polynomial that gives the
length of the certificates, and the verifier, a problem of FP. -/
theorem countable_sharpP : sharpP.Countable := by
  have : Countable (Polynomial ℕ) :=
    (AddMonoidAlgebra.coeffEquiv.injective.comp Polynomial.toFinsupp_injective).countable
  have h := ((Set.countable_univ (α := Polynomial ℕ)).prod
    ((Set.countable_univ (α := Polynomial ℕ)).prod countable_classFP)).image
    fun t : Polynomial ℕ × Polynomial ℕ × ComputingProblem =>
      numeral (fun n => t.1.eval n) fun n x =>
        Fintype.card {y : Fin (t.2.1.eval n) → Fin 2 //
          ∀ i, t.2.2.toFun (n + t.2.1.eval n) (Fin.append x y) i = 1}
  refine h.mono ?_
  rintro f ⟨⟨q, hq⟩, p, R, -, hFP, hf⟩
  refine ⟨(q, p, R), ⟨Set.mem_univ _, Set.mem_univ _, hFP⟩, ?_⟩
  refine eq_of_outLength_eq_of_countValue_eq (funext fun n => (hq n).symm) fun n x => ?_
  rw [countValue_numeral, ← hf n x]
  refine Nat.mod_eq_of_lt ?_
  have := countValue_lt f x
  rwa [hq n] at this

/-- Non-example: some decision problem, read as a counting problem with the values `0` and `1`,
is not in #P, although its answers have length one: the decision problems cannot be listed, and
the problems of #P can. -/
theorem exists_isDecision_notMem_sharpP : ∃ f : ComputingProblem, f.IsDecision ∧ f ∉ sharpP := by
  by_contra hall
  have hall' : ∀ f : ComputingProblem, f.IsDecision → f ∈ sharpP := fun f hf =>
    by_contra fun hn => hall ⟨f, hf, hn⟩
  have hc : {f : ComputingProblem | f.IsDecision}.Countable := countable_sharpP.mono hall'
  obtain ⟨G, hG⟩ := hc.exists_eq_range ⟨decisionOf fun _ => true, isDecision_decisionOf _⟩
  -- the diagonal problem answers on a word of length `k` the opposite of the `k`-th problem
  have hd : decisionOf (fun w => decide ((G w.length).eval w ≠ [1])) ∈ Set.range G := by
    rw [← hG]
    exact isDecision_decisionOf _
  obtain ⟨k, hk⟩ := hd
  have h := eval_decisionOf (fun w => decide ((G w.length).eval w ≠ [1])) (List.replicate k 0)
  rw [← hk, List.length_replicate] at h
  by_cases h1 : (G k).eval (List.replicate k 0) = [1]
  · rw [h1] at h
    simp at h
  · have h2 : decide ((G k).eval (List.replicate k 0) ≠ [1]) = true := by simpa using h1
    rw [h2] at h
    exact h1 (by simpa using h)

/-- The tuples of `k` letters with a property correspond to the words of `k` truth values whose
word of letters has the property. -/
theorem card_tuples_eq_card_words (k : ℕ) (P : List (Fin 2) → Prop) [DecidablePred P] :
    Fintype.card {y : Fin k → Fin 2 // P (List.ofFn y)} =
      Nat.card {y : List Bool // y.length = k ∧
        P (y.map fun b => if b then (1 : Fin 2) else 0)} := by
  rw [← Nat.card_eq_fintype_card]
  have hb : ∀ c : Fin 2, (if decide (c = 1) = true then (1 : Fin 2) else 0) = c := by decide
  refine Nat.card_congr (Equiv.ofBijective
    (fun y : {y : Fin k → Fin 2 // P (List.ofFn y)} =>
      (⟨List.ofFn fun i => decide (y.1 i = 1), by simp, by
        rw [List.map_ofFn]
        have e : ((fun b => if b then (1 : Fin 2) else 0) ∘ fun i => decide (y.1 i = 1)) = y.1 :=
          funext fun i => hb (y.1 i)
        rw [e]
        exact y.2⟩ : {y : List Bool // y.length = k ∧
          P (y.map fun b => if b then (1 : Fin 2) else 0)})) ⟨?_, ?_⟩)
  · intro y y' h
    have h' := List.ofFn_injective (congrArg Subtype.val h)
    refine Subtype.ext (funext fun i => ?_)
    have hi := congrFun h' i
    rw [← hb (y.1 i), ← hb (y'.1 i)]
    simp only [hi]
  · rintro ⟨l, rfl, hl⟩
    refine ⟨⟨fun i => if l.get i then 1 else 0, ?_⟩, ?_⟩
    · have e : (List.ofFn fun i : Fin l.length => if l.get i then (1 : Fin 2) else 0) =
          l.map fun b => if b then (1 : Fin 2) else 0 := by
        conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
        rfl
      rw [e]
      exact hl
    · refine Subtype.ext ?_
      show (List.ofFn fun i : Fin l.length => decide ((if l.get i then (1 : Fin 2) else 0) = 1)) = l
      conv_rhs => rw [← List.ofFn_get l]
      congr 1
      funext i
      cases l.get i <;> simp

/-- Link with `Complexity.classSharpP`, the class #P of the functions from binary words to
natural numbers: the value of a counting problem of the class #P of this file, as a function of
the input word, is in that class. The verifier there reads the pair of the input and the
certificate; it strips the marks and runs the verifier of the problem. -/
theorem countValue_mem_classSharpP {f : ComputingProblem} (hf : f ∈ sharpP) :
    (fun x : List Bool => f.countValue fun i : Fin x.length =>
      if x.get i then (1 : Fin 2) else 0) ∈ Complexity.classSharpP := by
  obtain ⟨q, p, A, -, hA, hcount⟩ := (mem_sharpP_iff f).1 hf
  refine ⟨p, fun x y => A ((x.map fun b => if b then (1 : Fin 2) else 0) ++
    y.map fun b => if b then (1 : Fin 2) else 0), ?_, fun x => ?_⟩
  · refine ⟨Computability.Encoding.encode_injective _, fun b b' e => by simpa using e, ?_⟩
    have h₁ : PolyFun (List.map ((fun b => if b then (1 : Fin 2) else 0) ∘ Sum.elim id id) :
        List (Bool ⊕ Bool) → List (Fin 2)) := polyFun_map _
    have h₂ : PolyFun (List.map (fun c : Fin 2 => decide (c = 1)) : List (Fin 2) → List Bool) :=
      polyFun_map _
    obtain ⟨M, P, hM⟩ := polyFun_iff.1 (h₂.comp (((mem_classFP_iff_polyFun _).1 hA).comp h₁))
    refine ⟨M, P, fun a => ?_⟩
    have h := hM ((Computability.encodingProd (Computability.encodingList Bool)
      (Computability.encodingList Bool)).encode a)
    have e : List.map (fun c : Fin 2 => decide (c = 1)) ((decisionOf A).eval
        (List.map ((fun b => if b then (1 : Fin 2) else 0) ∘ Sum.elim id id)
          ((Computability.encodingProd (Computability.encodingList Bool)
            (Computability.encodingList Bool)).encode a))) =
        [A ((a.1.map fun b => if b then (1 : Fin 2) else 0) ++
          a.2.map fun b => if b then (1 : Fin 2) else 0)] := by
      obtain ⟨x, y⟩ := a
      rw [Complexity.encodingProd_encode_eq]
      simp only [List.map_append, List.map_map, eval_decisionOf]
      have e₁ : ((fun b => if b then (1 : Fin 2) else 0) ∘ Sum.elim id id) ∘
          (Sum.inl : Bool → Bool ⊕ Bool) = fun b => if b then (1 : Fin 2) else 0 := rfl
      have e₂ : ((fun b => if b then (1 : Fin 2) else 0) ∘ Sum.elim id id) ∘
          (Sum.inr : Bool → Bool ⊕ Bool) = fun b => if b then (1 : Fin 2) else 0 := rfl
      rw [e₁, e₂]
      cases A ((x.map fun b => if b then (1 : Fin 2) else 0) ++
        y.map fun b => if b then (1 : Fin 2) else 0) <;> simp
    rw [e] at h
    exact h
  · show f.countValue (fun i : Fin x.length => if x.get i then (1 : Fin 2) else 0) =
      Nat.card {y : List Bool // y.length = p.eval x.length ∧
        A ((x.map fun b => if b then (1 : Fin 2) else 0) ++
          y.map fun b => if b then (1 : Fin 2) else 0) = true}
    rw [hcount]
    have e : (List.ofFn fun i : Fin x.length => if x.get i then (1 : Fin 2) else 0) =
        x.map fun b => if b then (1 : Fin 2) else 0 := by
      conv_rhs => rw [← List.ofFn_get x, List.map_ofFn]
      rfl
    rw [e]
    exact card_tuples_eq_card_words (p.eval x.length) fun v =>
      A ((x.map fun b => if b then (1 : Fin 2) else 0) ++ v) = true

end SharpP

section Universal

/-- The word `x` followed by zeros up to the length `2 ^ k * (2 * |x| + 1)`: the number `k` and
the length of `x` are read back from the length of this word. -/
def tagged (k : ℕ) (x : List (Fin 2)) : List (Fin 2) :=
  x ++ List.replicate (2 ^ k * (2 * x.length + 1) - x.length) 0

/-- The length of a tagged word. -/
theorem length_tagged (k : ℕ) (x : List (Fin 2)) :
    (tagged k x).length = 2 ^ k * (2 * x.length + 1) := by
  have h₁ : x.length ≤ 2 ^ k * (2 * x.length + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  rw [tagged, List.length_append, List.length_replicate, Nat.add_sub_of_le h₁]

/-- Tagging a word is computed in polynomial time: the word is copied, and a fixed number of
zeros is written for each of its letters. -/
theorem polyFun_tagged (k : ℕ) : PolyFun (tagged k) := by
  have h : PolyFun fun x : List (Fin 2) => x.map id ++
      (x.flatMap (fun _ => List.replicate (2 ^ (k + 1) - 1) (0 : Fin 2)) ++
        List.replicate (2 ^ k) 0) :=
    PolyFunOn.append (polyFun_map id) (PolyFunOn.append (polyFun_flatMap _) (polyFun_const _))
  refine h.congr fun x => ?_
  rw [List.map_id, tagged]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨?_, fun b hb => ?_⟩
  · simp only [List.length_append, List.length_flatMap, List.length_replicate, List.map_const',
      List.sum_replicate, smul_eq_mul]
    refine Nat.eq_sub_of_add_eq ?_
    have hc : 2 ^ (k + 1) - 1 + 1 = 2 * 2 ^ k := by
      have := Nat.two_pow_pos k
      rw [pow_succ]
      omega
    calc x.length * (2 ^ (k + 1) - 1) + 2 ^ k + x.length
        = x.length * (2 ^ (k + 1) - 1 + 1) + 2 ^ k := by ring
      _ = 2 ^ k * (2 * x.length + 1) := by rw [hc]; ring
  · simp only [List.mem_append, List.mem_flatMap, List.mem_replicate] at hb
    rcases hb with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- The exponent of two in `2 ^ k * (2 * n + 1)` is `k`. -/
theorem padicValNat_two_pow_mul (k n : ℕ) : padicValNat 2 (2 ^ k * (2 * n + 1)) = k := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- The odd part of `2 ^ k * (2 * n + 1)`, halved, is `n`. -/
theorem two_pow_mul_div (k n : ℕ) : 2 ^ k * (2 * n + 1) / 2 ^ (k + 1) = n := by
  rw [pow_succ, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k)]
  omega

/-- The universal problem of a sequence `G` of function problems: on a word of length
`2 ^ k * (2 * n + 1)` it answers what the problem `G k` answers on the first `n` letters. -/
def universal (G : ℕ → ComputingProblem) : ComputingProblem :=
  ofWordMap (fun m => (G (padicValNat 2 m)).outLength (m / 2 ^ (padicValNat 2 m + 1)))
    (fun w => (G (padicValNat 2 w.length)).eval
      (w.take (w.length / 2 ^ (padicValNat 2 w.length + 1))))
    fun w => by rw [length_eval, List.length_take, min_eq_left (Nat.div_le_self _ _)]

/-- The length of the answers of the universal problem on the words of length
`2 ^ k * (2 * n + 1)` is that of the problem `G k` on the words of length `n`. -/
theorem outLength_universal (G : ℕ → ComputingProblem) (k n : ℕ) :
    (universal G).outLength (2 ^ k * (2 * n + 1)) = (G k).outLength n := by
  show (G (padicValNat 2 (2 ^ k * (2 * n + 1)))).outLength
    (2 ^ k * (2 * n + 1) / 2 ^ (padicValNat 2 (2 ^ k * (2 * n + 1)) + 1)) = _
  rw [padicValNat_two_pow_mul, two_pow_mul_div]

/-- On the word `x` tagged by `k`, the universal problem answers what `G k` answers on `x`. -/
theorem eval_universal_tagged (G : ℕ → ComputingProblem) (k : ℕ) (x : List (Fin 2)) :
    (universal G).eval (tagged k x) = (G k).eval x := by
  rw [universal, eval_ofWordMap, length_tagged, padicValNat_two_pow_mul, two_pow_mul_div, tagged,
    List.take_left' rfl]

/-- A many-one reduction is a Turing reduction: if `F` is computed in polynomial time and
`g(w) = f(F(w))` for every word `w`, the answers of `g` being polynomially long, then `g` reduces
to `f`. The machine computes `F(w)`, asks it, and outputs the answer. -/
theorem polyTimeTuringReducible_of_eval_eq_comp (g f : ComputingProblem)
    (F : List (Fin 2) → List (Fin 2)) (hF : PolyFun F) (q : Polynomial ℕ)
    (hq : ∀ n, g.outLength n ≤ q.eval n) (h : ∀ w, g.eval w = f.eval (F w)) :
    PolyTimeTuringReducible (id : List (Fin 2) → List (Fin 2)) id g.eval
      (id : List (Fin 2) → List (Fin 2)) id f.eval := by
  have hr : PolyFun fun w : List (Fin 2 ⊕ Fin 2) => w.filterMap Sum.getRight? :=
    (polyFun_flatMap fun c : Fin 2 ⊕ Fin 2 => (Sum.getRight? c).toList).congr fun w => by
      induction w with
      | nil => rfl
      | cons c w ih => cases c <;> simp [List.filterMap_cons, ih]
  refine polyTimeTuringReducible_of_query_post hF hr q (fun _ => Set.mem_univ _)
    (fun w => ⟨F w, rfl⟩) (fun w u hu => ?_) (fun _ _ _ => Set.mem_univ _) fun w u hu => ?_
  · obtain rfl : u = F w := hu
    show (f.eval (F w)).length ≤ _
    rw [← h w, length_eval]
    exact hq _
  · obtain rfl : u = F w := hu
    rw [List.filterMap_append, filterMap_getRight?_map_inl, filterMap_getRight?_map_inr,
      List.nil_append]
    exact (h w).symm

/-- Every problem of the sequence with polynomially long answers reduces to the universal
problem, by one question: the input, tagged. -/
theorem polyTimeTuringReducible_universal (G : ℕ → ComputingProblem) (k : ℕ) (q : Polynomial ℕ)
    (hq : ∀ n, (G k).outLength n ≤ q.eval n) :
    PolyTimeTuringReducible (id : List (Fin 2) → List (Fin 2)) id (G k).eval
      (id : List (Fin 2) → List (Fin 2)) id (universal G).eval :=
  polyTimeTuringReducible_of_eval_eq_comp (G k) (universal G) (tagged k) (polyFun_tagged k) q hq
    fun w => (eval_universal_tagged G k w).symm

end Universal

section Hard

/-- The universal problem of a sequence that lists the problems of #P is #P-hard. -/
theorem isSharpPHard_universal (G : ℕ → ComputingProblem) (hG : ∀ g ∈ sharpP, ∃ k, G k = g) :
    (universal G).IsSharpPHard := by
  intro g hg
  obtain ⟨k, rfl⟩ := hG g hg
  obtain ⟨⟨q, hq⟩, -⟩ := hg
  exact polyTimeTuringReducible_universal G k q fun n => (hq n).le

/-- Example: some function problem is #P-hard, namely the universal problem of a sequence that
lists #P, a countable class. -/
theorem exists_isSharpPHard : ∃ f : ComputingProblem, f.IsSharpPHard := by
  obtain ⟨G, hG⟩ := countable_sharpP.exists_eq_range ⟨countWords, countWords_mem_sharpP⟩
  exact ⟨universal G, isSharpPHard_universal G fun g hg => by rwa [hG] at hg⟩

/-- Hardness bounds a problem from below only: some #P-hard problem has answers whose length no
polynomial bounds. -/
theorem exists_isSharpPHard_not_polynomial :
    ∃ f : ComputingProblem, f.IsSharpPHard ∧
      ¬ ∃ q : Polynomial ℕ, ∀ n, f.outLength n ≤ q.eval n := by
  obtain ⟨G, hG⟩ := countable_sharpP.exists_eq_range ⟨countWords, countWords_mem_sharpP⟩
  refine ⟨universal fun k => Nat.casesOn k expZeros G, isSharpPHard_universal _ fun g hg => ?_, ?_⟩
  · rw [hG] at hg
    obtain ⟨k, rfl⟩ := hg
    exact ⟨k + 1, rfl⟩
  · rintro ⟨q, hq⟩
    obtain ⟨n, hn⟩ := Polynomial.exists_eval_lt_two_pow (q.comp (2 * Polynomial.X + 1))
    have h := hq (2 ^ 0 * (2 * n + 1))
    rw [outLength_universal] at h
    have e : (q.comp (2 * Polynomial.X + 1)).eval n = q.eval (2 ^ 0 * (2 * n + 1)) := by
      simp
    rw [e] at hn
    exact absurd h (not_le.2 hn)

/-- A #P-hard problem need not be in #P. -/
theorem exists_isSharpPHard_notMem_sharpP :
    ∃ f : ComputingProblem, f.IsSharpPHard ∧ f ∉ sharpP := by
  obtain ⟨f, hf, hq⟩ := exists_isSharpPHard_not_polynomial
  exact ⟨f, hf, fun ⟨⟨q, h⟩, _⟩ => hq ⟨q, fun n => (h n).le⟩⟩

/-- Property: a problem solved in polynomial time is #P-hard only if every problem of #P is solved
in polynomial time: the questions of a reduction have polynomial length, so that the machine of
the problem can take the place of the oracle. -/
theorem mem_classFP_of_isSharpPHard {f g : ComputingProblem} (h : f.IsSharpPHard)
    (hf : f ∈ Computability.classFP) (hg : g ∈ sharpP) : g ∈ Computability.classFP :=
  (h g hg).inFP Function.injective_id Function.injective_id Function.surjective_id hf

/-- If every problem of #P is solved in polynomial time, every function problem is #P-hard: no
question is needed. -/
theorem isSharpPHard_of_subset_classFP (h : sharpP ⊆ Computability.classFP)
    (f : ComputingProblem) : f.IsSharpPHard :=
  fun _ hg => polyTimeTuringReducible_of_inFP _ _ f.eval (h hg)

/-- Non-example, as far as one can be proved: a problem solved in polynomial time, for instance
the identity problem, is #P-hard exactly when every problem of #P is solved in polynomial
time. -/
theorem isSharpPHard_iff_of_mem_classFP {f : ComputingProblem} (hf : f ∈ Computability.classFP) :
    f.IsSharpPHard ↔ sharpP ⊆ Computability.classFP :=
  ⟨fun h _ hg => mem_classFP_of_isSharpPHard h hf hg, fun h => isSharpPHard_of_subset_classFP h f⟩

/-- Property: a problem to which a #P-hard problem reduces is #P-hard. -/
theorem isSharpPHard_of_polyTimeTuringReducible {f f' : ComputingProblem} (h : f.IsSharpPHard)
    (hf : PolyTimeTuringReducible (id : List (Fin 2) → List (Fin 2)) id f.eval
      (id : List (Fin 2) → List (Fin 2)) id f'.eval) : f'.IsSharpPHard :=
  fun g hg => (h g hg).trans Function.surjective_id hf

end Hard

end Computability.Counting.Sanity
