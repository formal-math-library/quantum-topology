import Canon.Complexity.Counting
import Canon.Complexity.Oracle.Sanity
import Canon.Lemmas.Complexity.FactorOracle
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.Complexity.Words
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Canon.Lemmas.TM2.Const
import Canon.Lemmas.TM2.Countable
import Canon.Lemmas.TM2.Submask
import Mathlib.Data.Finsupp.Encodable
import Mathlib.NumberTheory.Divisors

/-!
# Tests for #P and #P-hardness

For `Complexity.SharpP`: the functions `0`, `2 ^ |x|` and `2 ^ |x| ^ 2` (verifiers that accept
nothing or everything), the function `2 ^ k` with `k` the number of letters `true` of `x` (a
verifier that compares the certificate with the input letter by letter), the number of
factorisations of a number given in binary and with it the number of divisors (a verifier that
multiplies the two factors held by the certificate), the bound `g x ≤ 2 ^ q |x|`, the doubly
exponential function as a non-example, and the countability of #P.

For `Complexity.SharpPHard`: on functions of words it is the textbook notion; hardness passes to
larger problems and, from a problem of which every word is a code, along reductions; such a
problem, if #P-hard and in FP, puts #P into FP, and so does any #P-hard problem solved by a
polynomial-time machine that halts on every word; a problem without instances is hard exactly
when #P is contained in FP, and then every problem is hard; the universal problem of a list of
all functions in #P is #P-hard.
-/

namespace Complexity

open Turing

section SharpP

/-- A verifier that ignores its two words and answers `b` runs in linear time: it erases its
input and writes `b`. -/
theorem inFP_pair_const (b : Bool) :
    InFP (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      (fun b : Bool => [b]) (fun _ => b) := by
  refine ⟨Computability.Encoding.encode_injective _, fun b b' e => by simpa using e,
    FinTM2.constAux (Bool ⊕ Bool) [b], Polynomial.X + 1, fun xy => ?_⟩
  have h := FinTM2.constAux_outputsInTime (αΓ := Bool ⊕ Bool) [b]
    ((Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode xy)
  exact FinTM2.nonempty_outputsInTime_mono h (by simp)

/-- Example: the number of all certificates, `x ↦ 2 ^ |x|`, is in #P: the verifier accepts every
certificate of length `|x|`. -/
theorem sharpP_two_pow_length : SharpP fun x => 2 ^ x.length := by
  refine ⟨fun _ _ => true, Polynomial.X, inFP_pair_const true, fun x => ?_⟩
  rw [Polynomial.eval_X, List.card_length_eq_and_of_forall Bool x.length _ fun _ _ => rfl,
    Fintype.card_bool]

/-- Example: certificates may be polynomially longer than the input: `x ↦ 2 ^ |x| ^ 2` is in
#P. -/
theorem sharpP_two_pow_length_sq : SharpP fun x => 2 ^ x.length ^ 2 := by
  refine ⟨fun _ _ => true, Polynomial.X ^ 2, inFP_pair_const true, fun x => ?_⟩
  rw [Polynomial.eval_pow, Polynomial.eval_X,
    List.card_length_eq_and_of_forall Bool (x.length ^ 2) _ fun _ _ => rfl, Fintype.card_bool]

/-- Example: the zero function is in #P: the verifier accepts nothing. -/
theorem sharpP_zero : SharpP fun _ => 0 := by
  refine ⟨fun _ _ => false, 0, inFP_pair_const false, fun x => ?_⟩
  have : IsEmpty {y : List Bool // y.length = (0 : Polynomial ℕ).eval x.length ∧ false = true} :=
    ⟨fun y => Bool.false_ne_true y.2.2⟩
  exact Nat.card_of_isEmpty.symm

/-- Example with a verifier that reads both words: a word with `k` letters `true` has `2 ^ k`
submasks (words of the same length with letters `true` only where the word has them), and
`x ↦ 2 ^ k` is in #P. The verifier `Turing.FinTM2.submaskComputer` moves `x` to a work stack and
compares it with the certificate letter by letter. -/
theorem sharpP_two_pow_count_true : SharpP fun x => 2 ^ x.count true := by
  refine ⟨fun x y => submask x.reverse y, Polynomial.X, ?_, fun x => ?_⟩
  · refine ⟨Computability.Encoding.encode_injective _, fun b b' e => by simpa using e,
      FinTM2.submaskAux, 2 * Polynomial.X + 2, fun xy => ?_⟩
    have h := FinTM2.submaskAux_outputsInTime xy.1 xy.2
    have e : (2 * Polynomial.X + 2 : Polynomial ℕ).eval
        ((Computability.encodingProd (Computability.encodingList Bool)
          (Computability.encodingList Bool)).encode xy).length =
        2 * (xy.1.length + xy.2.length) + 2 := by
      rw [encodingProd_encode_eq]
      simp
    unfold OutputsWithin
    rw [e, encodingProd_encode_eq]
    exact h
  · have h := card_submask x.reverse
    rw [List.count_reverse, List.length_reverse] at h
    rw [Polynomial.eval_X]
    exact h.symm

/-- Example of a natural counting problem: the number of ways to write the number with the
binary numeral `x`, highest digit first, as a product of two numbers is a function in #P. A
certificate of `2 * |x|` bits holds the binary digits of the two factors at its even and odd
places, and the verifier multiplies them: checking a factorisation is in FP (`inFP_factor`),
by a reduction to multiplication, which is in FP. The function counts the pairs
`(a, b)` of numbers below `2 ^ |x|` whose product has the binary numeral `x`; it is `0` when `x`
begins with the digit `0`. -/
theorem sharpP_card_factorisations :
    SharpP fun x => Nat.card {p : ℕ × ℕ //
      p.1 < 2 ^ x.length ∧ p.2 < 2 ^ x.length ∧ Nat.bits (p.1 * p.2) = x.reverse} := by
  refine ⟨fun x y => decide (Nat.bits (TM2.bitsVal (evens y) * TM2.bitsVal (odds y)) =
    x.reverse), 2 * Polynomial.X,
    inFP_factor, fun x => ?_⟩
  change Nat.card _ = Nat.card _
  rw [← card_interleaved x.length fun a b => Nat.bits (a * b) = x.reverse]
  simp

/-- Example: the number of divisors is in #P. Some function in #P sends the binary numeral of
every positive number `n`, highest digit first, to the number of divisors of `n`: a divisor `a`
of `n` is counted by the one certificate that holds the digits of `a` and of `n / a`. -/
theorem exists_sharpP_card_divisors :
    ∃ g, SharpP g ∧ ∀ n : ℕ, 0 < n → g (Nat.bits n).reverse = n.divisors.card := by
  refine ⟨_, sharpP_card_factorisations, fun n hn => ?_⟩
  have hc : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  rw [← hc]
  refine Nat.subtype_card _ fun p => ?_
  rw [Nat.mem_divisorsAntidiagonal, List.reverse_reverse, List.length_reverse,
    Nat.size_eq_bits_len]
  constructor
  · rintro ⟨h, -⟩
    have hdvd₁ : p.1 ≤ n := Nat.le_of_dvd hn ⟨p.2, h.symm⟩
    have hdvd₂ : p.2 ≤ n := Nat.le_of_dvd hn ⟨p.1, by rw [← h, Nat.mul_comm]⟩
    exact ⟨hdvd₁.trans_lt (Nat.lt_size_self n), hdvd₂.trans_lt (Nat.lt_size_self n), by rw [h]⟩
  · rintro ⟨-, -, h⟩
    have := congrArg TM2.bitsVal h
    rw [TM2.bitsVal_bits, TM2.bitsVal_bits] at this
    exact ⟨this, hn.ne'⟩

/-- Property: a function in #P is at most exponential in a polynomial of the length of its
argument, since it counts words of polynomial length. -/
theorem SharpP.exists_le_two_pow {g : List Bool → ℕ} (h : SharpP g) :
    ∃ q : Polynomial ℕ, ∀ x, g x ≤ 2 ^ q.eval x.length := by
  obtain ⟨R, q, -, hg⟩ := h
  refine ⟨q, fun x => ?_⟩
  rw [hg x]
  exact List.card_length_eq_and_le Bool (q.eval x.length) fun y => R x y = true

/-- Non-example: the doubly exponential function `x ↦ 2 ^ 2 ^ |x|` is not in #P. -/
theorem not_sharpP_two_pow_two_pow : ¬ SharpP fun x => 2 ^ 2 ^ x.length := by
  intro h
  obtain ⟨q, hq⟩ := h.exists_le_two_pow
  obtain ⟨n, hn⟩ := q.exists_eval_lt_two_pow
  have h₁ := hq (List.replicate n true)
  rw [List.length_replicate] at h₁
  have h₂ : 2 ^ n ≤ q.eval n := (Nat.pow_le_pow_iff_right (by norm_num)).1 h₁
  omega

/-- Property: the binary expansions of the values of a function in #P are polynomially long. -/
theorem SharpP.exists_length_encodeNat_le {g : List Bool → ℕ} (hg : SharpP g) :
    ∃ b : Polynomial ℕ, ∀ x, (Computability.encodeNat (g x)).length ≤ b.eval x.length := by
  obtain ⟨q, hq⟩ := hg.exists_le_two_pow
  refine ⟨q + 1, fun x => ?_⟩
  rw [Computability.encodeNat_eq_bits, Nat.size_eq_bits_len, Polynomial.eval_add,
    Polynomial.eval_one, Nat.size_le]
  exact (hq x).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

/-- Property: there are countably many functions in #P, since machines compute countably many
verifiers. -/
theorem countable_setOf_sharpP : {g | SharpP g}.Countable := by
  have h₁ : {R : List Bool × List Bool → Bool | InFP
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      (fun b : Bool => [b]) R}.Countable := by
    refine (TM2ComputableAux.countable_computed
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode (fun b : Bool => [b])
      fun b b' h => by simpa using h).mono ?_
    rintro R ⟨-, -, M, p, h⟩
    exact ⟨M, fun a => ⟨_, h a⟩⟩
  have : Countable (Polynomial ℕ) :=
    (AddMonoidAlgebra.coeffEquiv.injective.comp Polynomial.toFinsupp_injective).countable
  refine ((h₁.prod (Set.countable_univ (α := Polynomial ℕ))).image fun Rq x =>
    Nat.card {y : List Bool // y.length = Rq.2.eval x.length ∧ Rq.1 (x, y) = true}).mono ?_
  rintro g ⟨R, q, hR, hg⟩
  exact ⟨(fun xy => R xy.1 xy.2, q), ⟨hR, Set.mem_univ _⟩, funext fun x => (hg x).symm⟩

/-- Property: the functions in #P can be listed. -/
theorem exists_enumeration_sharpP : ∃ G : ℕ → List Bool → ℕ, ∀ g, SharpP g ↔ ∃ n, G n = g := by
  obtain ⟨G, hG⟩ := countable_setOf_sharpP.exists_eq_range ⟨_, sharpP_zero⟩
  exact ⟨G, fun g => by rw [← Set.mem_range, ← hG]; rfl⟩

end SharpP

section SharpPHard

variable {α α' β Γ Γ' : Type}

/-- In terms of search problems on words, #P-hardness reads: for every `g` in #P, the problem of
finding the binary expansion of `g x` from `x` is polynomial-time Turing reducible to the
problem of finding, from a code of an instance, the word of the value of an instance with that
code. Here the code of an instance has to determine the word of its value. -/
theorem sharpPHard_iff_rel (enc : α → List Γ) (out : β → List Γ') (f : α → β)
    (henc : ∀ a b, enc a = enc b → out (f a) = out (f b)) :
    SharpPHard enc out f ↔ ∀ g, SharpP g →
      PolyTimeTuringReducibleRel (fun x u => u = Computability.encodeNat (g x))
        (fun w u => ∃ a, enc a = w ∧ out (f a) = u) := by
  refine forall₂_congr fun g _ => ?_
  rw [polyTimeTuringReducible_iff_rel]
  · simp [eq_comm]
  · exact henc

/-- Property: the values of a #P-hard problem are written over a finite alphabet. -/
theorem SharpPHard.finite_answer {enc : α → List Γ} {out : β → List Γ'} {f : α → β}
    (h : SharpPHard enc out f) : Finite Γ' :=
  (h _ sharpP_zero).finite_answer

/-- Property: hardness passes to larger problems. If the instances `ι a'` alone already make a
#P-hard problem, and the code of an instance determines the word of its value, then the whole
problem is #P-hard. -/
theorem SharpPHard.of_subproblem {enc : α → List Γ} {out : β → List Γ'} {f : α → β}
    (ι : α' → α) (h : SharpPHard (fun a' => enc (ι a')) out fun a' => f (ι a'))
    (henc : ∀ a b, enc a = enc b → out (f a) = out (f b)) : SharpPHard enc out f :=
  fun g hg => (h g hg).of_subproblem ι henc

/-- Property: hardness passes along reductions: a problem to which a #P-hard problem, every
word being the code of one of its instances, is polynomial-time Turing reducible is #P-hard.
The reductions to the hard problem may ask any word, and on a word that is no code the second
reduction need not halt: without the hypothesis on the code nothing is claimed. -/
theorem SharpPHard.of_reducible {α' β' Δ Δ' : Type} {enc : α → List Γ} {out : β → List Γ'}
    {f : α → β} {enc' : α' → List Δ} {out' : β' → List Δ'} {f' : α' → β'}
    (henc : Function.Surjective enc) (h : SharpPHard enc out f)
    (hred : PolyTimeTuringReducible enc out f enc' out' f') : SharpPHard enc' out' f' :=
  fun g hg => (h g hg).trans henc hred

/-- Property: if a #P-hard problem, every word being the code of one of its instances, is in FP,
then every function in #P is computed in polynomial time: the reduction calls the machine of
the problem instead of the oracle. -/
theorem SharpPHard.inFP_of_inFP {enc : α → List Γ} {out : β → List Γ'} {f : α → β}
    (henc : Function.Surjective enc) (h : SharpPHard enc out f) (hf : InFP enc out f)
    {g : List Bool → ℕ} (hg : SharpP g) : InFP (fun x => x) Computability.encodeNat g :=
  (h g hg).inFP Function.injective_id Computability.encodingNatBool.encode_injective henc hf

/-- Property: a polynomial-time algorithm for a #P-hard problem puts #P into FP, whatever the
code, as long as the algorithm halts on every word: if `F`, a function of all words, is computed
in polynomial time and sends the code of every instance to the word of its value, then every
function in #P is computed in polynomial time. The reduction calls the machine of `F` instead of
the oracle, also on the words that code no instance. -/
theorem SharpPHard.inFP_of_inFP_extension {enc : α → List Γ} {out : β → List Γ'} {f : α → β}
    (h : SharpPHard enc out f) {F : List Γ → List Γ'}
    (hF : InFP (fun w : List Γ => w) (fun u : List Γ' => u) F)
    (hFf : ∀ a, F (enc a) = out (f a)) {g : List Bool → ℕ} (hg : SharpP g) :
    InFP (fun x => x) Computability.encodeNat g := by
  refine SharpPHard.inFP_of_inFP (enc := fun w : List Γ => w) Function.surjective_id
    (SharpPHard.of_subproblem enc ?_ fun a b e => by rw [show a = b from e]) hF hg
  rw [sharpPHard_iff_rel] at h ⊢
  · simpa only [hFf] using h
  · exact fun _ _ e => congrArg F e
  · exact fun a b e => (hFf a).symm.trans ((congrArg F e).trans (hFf b))

/-- Property: if a problem without instances is #P-hard, then every function in #P is computed
in polynomial time, since the reductions cannot use their oracle. -/
theorem SharpPHard.inFP_of_isEmpty [IsEmpty α] {enc : α → List Γ} {out : β → List Γ'} {f : α → β}
    (h : SharpPHard enc out f) {g : List Bool → ℕ} (hg : SharpP g) :
    InFP (fun x => x) Computability.encodeNat g :=
  (h g hg).inFP_of_isEmpty Function.injective_id Computability.encodingNatBool.encode_injective

/-- Property: if every function in #P is computed in polynomial time, then every problem with a
finite alphabet of values is #P-hard, since the reductions need no oracle. -/
theorem sharpPHard_of_forall_inFP [Finite Γ'] (enc : α → List Γ) (out : β → List Γ') (f : α → β)
    (h : ∀ g, SharpP g → InFP (fun x => x) Computability.encodeNat g) :
    SharpPHard enc out f :=
  fun g hg => polyTimeTuringReducible_of_inFP enc out f (h g hg)

/-- Non-example, as far as one can be proved: a problem without instances is #P-hard exactly when
every function in #P is computed in polynomial time. -/
theorem sharpPHard_iff_forall_inFP_of_isEmpty [IsEmpty α] [Finite Γ'] (enc : α → List Γ)
    (out : β → List Γ') (f : α → β) :
    SharpPHard enc out f ↔
      ∀ g, SharpP g → InFP (fun x => x) Computability.encodeNat g :=
  ⟨fun h _ hg => h.inFP_of_isEmpty hg, sharpPHard_of_forall_inFP enc out f⟩

/-- The word `1ⁿ 0 x` determines the number `n` and the word `x`. -/
theorem replicate_append_cons_injective {m n : ℕ} {x y : List Bool}
    (h : List.replicate m true ++ false :: x = List.replicate n true ++ false :: y) :
    m = n ∧ x = y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using h
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- Example: a universal problem is #P-hard. If the list `G` contains every function in #P,
then the problem of finding the binary expansion of `G n x` from the word `1ⁿ 0 x` is #P-hard:
the reduction of the `n`-th function writes `1ⁿ 0` in front of its input, asks once and copies
the answer. -/
theorem sharpPHard_of_forall_exists_eq (G : ℕ → List Bool → ℕ)
    (hG : ∀ g, SharpP g → ∃ n, G n = g) :
    SharpPHard (fun a : ℕ × List Bool => List.replicate a.1 true ++ false :: a.2)
      Computability.encodeNat fun a => G a.1 a.2 := by
  intro g hg
  obtain ⟨b, hb⟩ := hg.exists_length_encodeNat_le
  obtain ⟨n, rfl⟩ := hG g hg
  refine (polyTimeTuringReducible_iff_rel ?_).2 ⟨fun a a' e => by rw [show a = a' from e],
    polyTimeTuringReducibleRel_of_tag id (List.replicate n true ++ [false]) b
      (fun w _ => ⟨_, (n, w), by simp, rfl⟩) ?_⟩
  · intro a a' e
    obtain ⟨h₁, h₂⟩ := replicate_append_cons_injective e
    have h : a = a' := Prod.ext h₁ h₂
    rw [h]
  rintro w u - ⟨⟨k, y⟩, ha, rfl⟩
  have ha' : List.replicate k true ++ false :: y = List.replicate n true ++ false :: w := by
    simpa using ha
  obtain ⟨rfl, rfl⟩ := replicate_append_cons_injective ha'
  exact ⟨⟨y, rfl, rfl⟩, hb y⟩

/-- Example: there is a #P-hard problem, the universal problem of a list of all functions in
#P. -/
theorem exists_sharpPHard : ∃ f : ℕ × List Bool → ℕ,
    SharpPHard (fun a : ℕ × List Bool => List.replicate a.1 true ++ false :: a.2)
      Computability.encodeNat f := by
  obtain ⟨G, hG⟩ := exists_enumeration_sharpP
  exact ⟨fun a => G a.1 a.2, sharpPHard_of_forall_exists_eq G fun g hg => (hG g).1 hg⟩

end SharpPHard

end Complexity
