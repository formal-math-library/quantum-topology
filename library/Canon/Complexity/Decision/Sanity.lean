import Mathlib.Computability.DFA
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Equiv.Bool
import Canon.Complexity.Decision
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Canon.Lemmas.TM2.CnfChecker
import Canon.Lemmas.TM2.Const
import Canon.Lemmas.TM2.Countable
import Canon.Lemmas.TM2.Multiplier
import Canon.Lemmas.TM2.Prefix
import Canon.Lemmas.TM2.Reduce
import Canon.Lemmas.TM2.Run
import Canon.Lemmas.TM2.Verifiers

/-!
# Tests for the decision classes P, NP and co-NP
-/

namespace Complexity.Decision

open StateTransition

variable {α β Γ Γ₀ Γ₁ : Type}

/-- A time bound of `HaltsWithin` may be weakened. -/
theorem haltsWithin_mono {M : Turing.TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {t t' : ℕ}
    (h : HaltsWithin M w t) (htt' : t ≤ t') : HaltsWithin M w t' := by
  obtain ⟨n, hn, c, hc, e⟩ := h
  exact ⟨n, hn.trans htt', c, hc, e⟩

/-- A machine that produces an output within `t` steps has halted within `t` steps. -/
theorem haltsWithin_of_outputsWithin {M : Turing.TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀}
    {v : List Γ₁} {t : ℕ} (h : OutputsWithin M w v t) : HaltsWithin M w t := by
  obtain ⟨e⟩ := h
  exact ⟨e.steps, e.steps_le_m, _, rfl, e.evals_in_steps⟩

/-- A machine halts within `t` steps exactly when a run of at most `t` steps leads from the
initial configuration to a configuration without a label. -/
theorem haltsWithin_iff_stepsTo {M : Turing.TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {t : ℕ} :
    HaltsWithin M w t ↔ ∃ n, n ≤ t ∧ ∃ c : M.tm.Cfg, c.l = none ∧
      StepsTo M.tm.step n (Turing.initList M.tm (w.map M.inputAlphabet.invFun)) c :=
  Iff.rfl

/-- The halting time of a machine is unique: if it halts within `t` steps and produces the
output `v` at all, then it produces `v` within `t` steps. -/
theorem outputsWithin_of_haltsWithin {M : Turing.TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀}
    {v : List Γ₁} {t t' : ℕ} (h : HaltsWithin M w t) (h' : OutputsWithin M w v t') :
    OutputsWithin M w v t := by
  obtain ⟨n, hn, c, hc, e⟩ := haltsWithin_iff_stepsTo.1 h
  obtain ⟨m, -, e'⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 h'
  obtain ⟨rfl, -⟩ := e.halt_unique (TM2.step_eq_none_of_label _ c hc) e'
    (Turing.FinTM2.step_haltList _ _)
  exact Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨n, hn, e'⟩

/-- Value: the machine that pops one letter and halts has halted within one step on every
word. -/
theorem haltsWithin_acceptEmpty (w : List Bool) : HaltsWithin (TM2.acceptEmptyAux Bool) w 1 := by
  obtain ⟨cfg, hcfg, h⟩ := TM2.acceptEmpty_halts w
  refine haltsWithin_iff_stepsTo.2 ⟨1, le_rfl, cfg, hcfg, ?_⟩
  simpa using h

/-- Value: that machine has not halted within zero steps. -/
theorem not_haltsWithin_acceptEmpty_zero (w : List Bool) :
    ¬ HaltsWithin (TM2.acceptEmptyAux Bool) w 0 := by
  intro h
  obtain ⟨n, hn, c, hc, e⟩ := haltsWithin_iff_stepsTo.1 h
  obtain ⟨cfg, hcfg, h1⟩ := TM2.acceptEmpty_halts w
  have e' : StepsTo (TM2.acceptEmpty Bool).step n
      (Turing.initList (TM2.acceptEmpty Bool) w) c := by
    simpa using e
  have := (e'.halt_unique (TM2.step_eq_none_of_label _ c hc) h1
    (TM2.step_eq_none_of_label _ cfg hcfg)).1
  omega

/-- Value: halting is not accepting: the machine that halts at once in a state other than the
initial one has halted within one step on every word, and never has an output. -/
theorem haltsWithin_rejectAll (w : List Bool) (v : List Bool) (t : ℕ) :
    HaltsWithin (TM2.rejectAllAux Bool) w 1 ∧ ¬ OutputsWithin (TM2.rejectAllAux Bool) w v t := by
  constructor
  · obtain ⟨cfg, hcfg, h⟩ := TM2.rejectAll_halts w
    refine haltsWithin_iff_stepsTo.2 ⟨1, le_rfl, cfg, hcfg, ?_⟩
    simpa using h
  · intro h
    obtain ⟨n, -, e⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 h
    have e' : StepsTo (TM2.rejectAll Bool).step n
        (Turing.initList (TM2.rejectAll Bool) w) (Turing.haltList (TM2.rejectAll Bool) v) := by
      simpa using e
    exact TM2.rejectAll_not_stepsTo _ _ _ e'

/-- The word given to a verifier is as long as the instance word and the certificate together. -/
theorem length_withCertificate (x : List Γ) (c : List Bool) :
    (withCertificate x c).length = x.length + c.length := by
  simp [withCertificate]

/-- The instance word is on top: its first letter is the first letter that the verifier reads. -/
theorem withCertificate_cons (a : Γ) (x : List Γ) (c : List Bool) :
    withCertificate (a :: x) c = Sum.inl a :: withCertificate x c :=
  rfl

/-- Under an empty instance word the verifier finds the marked certificate. -/
theorem withCertificate_nil (c : List Bool) :
    withCertificate ([] : List Γ) c = c.map Sum.inr :=
  rfl

/-- Value: the instance word `[5, 7]` with the certificate `[true]`. -/
theorem withCertificate_value :
    withCertificate [5, 7] [true] = [Sum.inl 5, Sum.inl 7, Sum.inr true] :=
  rfl

/-- A problem in NP is a function of the code: two instances with the same code, whatever
their sizes, have the same answer. -/
theorem inNP_same_code {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InNP enc size Y)
    {a b : α} (hab : enc a = enc b) : a ∈ Y ↔ b ∈ Y := by
  obtain ⟨-, -, V, p, hV⟩ := h
  have key : ∀ a b : α, enc a = enc b → a ∈ Y → b ∈ Y := by
    intro a b hab ha
    obtain ⟨c, hc⟩ := (hV a).2.1 ha
    rw [hab] at hc
    exact (hV b).2.2 ⟨c, outputsWithin_of_haltsWithin ((hV b).1 c) hc⟩
  exact ⟨key a b hab, key b a hab.symm⟩

/-- Non-example: let an instance be a binary word together with a number, coded by the word
alone and measured by the number. The problem whether the word is at most as long as the number
is not in NP, as its answer is not a function of the code. -/
theorem not_inNP_length_le_size :
    ¬ InNP (fun a : List Bool × ℕ => a.1) (fun a => a.2) {a | a.1.length ≤ a.2} := by
  intro h
  have h1 := (inNP_same_code h (a := ([true], 0)) (b := ([true], 1)) rfl).2 (by simp)
  simp at h1

/-- The class NP does not change when the size is replaced by a polynomially larger one: if
`size a ≤ q (size' a)` for a polynomial `q`, and `size'` is still at most polynomial in the
length of the code, a problem in NP for `size` is in NP for `size'`. -/
theorem inNP_of_size_le {enc : α → List Γ} {size size' : α → ℕ} {Y : Set α}
    (h : InNP enc size Y) (q : Polynomial ℕ) (hq : ∀ a, size a ≤ q.eval (size' a))
    (hs' : ∃ q' : Polynomial ℕ, ∀ a, size' a ≤ q'.eval (enc a).length) :
    InNP enc size' Y := by
  obtain ⟨-, ⟨q₂, hq₂⟩, V, p, hV⟩ := h
  refine ⟨hs', ⟨q₂.comp q, fun a => (hq₂ a).trans (Polynomial.eval_le_eval_comp_nat q₂ q (hq a))⟩,
    V, p.comp q, fun a => ⟨fun c => ?_, ?_⟩⟩
  · exact haltsWithin_mono ((hV a).1 c) (Polynomial.eval_le_eval_comp_nat p q (hq a))
  · rw [(hV a).2]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Turing.FinTM2.nonempty_outputsInTime_mono hc
        (Polynomial.eval_le_eval_comp_nat p q (hq a))⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, outputsWithin_of_haltsWithin ((hV a).1 c) hc⟩

/-- A problem in NP stays in NP when its instances are pulled back along a map: in particular
when they are restricted to a subtype, such as the knot diagrams among the link diagrams. -/
theorem inNP_comap {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InNP enc size Y)
    (f : β → α) : InNP (fun b => enc (f b)) (fun b => size (f b)) (f ⁻¹' Y) := by
  obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩, V, p, hV⟩ := h
  exact ⟨⟨q, fun b => hq (f b)⟩, ⟨q', fun b => hq' (f b)⟩, V, p, fun b => hV (f b)⟩

/-- Certificates may be taken short: a verifier has to read a certificate to its end before it
can accept, so the accepted certificates are at most polynomially long in the size. -/
theorem inNP_short_certificate {enc : α → List Γ} {size : α → ℕ} {Y : Set α}
    (h : InNP enc size Y) :
    ∃ (V : Turing.TM2ComputableAux (Γ ⊕ Bool) Bool) (p q : Polynomial ℕ), ∀ a : α,
      (∀ c : List Bool, HaltsWithin V (withCertificate (enc a) c) (p.eval (size a))) ∧
      (a ∈ Y ↔ ∃ c : List Bool, c.length ≤ q.eval (size a) ∧
        OutputsWithin V (withCertificate (enc a) c) [true] (p.eval (size a))) := by
  obtain ⟨-, -, V, p, hV⟩ := h
  refine ⟨V, p, Polynomial.C 1 + Polynomial.C (TM2.opsBound V.tm) * p,
    fun a => ⟨(hV a).1, ?_⟩⟩
  rw [(hV a).2]
  constructor
  · rintro ⟨c, ⟨e⟩⟩
    refine ⟨c, ?_, ⟨e⟩⟩
    have h1 := TM2.length_input_le V.tm e
    simp only [List.length_map, length_withCertificate, List.length_singleton] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  · rintro ⟨c, -, hc⟩
    exact ⟨c, hc⟩

/-- The words of bits of length `n`, listed. -/
def bitWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitWords n).flatMap fun w => [true :: w, false :: w]

/-- There are `2 ^ n` words of bits of length `n`. -/
theorem length_bitWords (n : ℕ) : (bitWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitWords, List.length_flatMap, List.length_cons, List.length_nil, zero_add,
      Nat.reduceAdd, List.map_const', List.sum_replicate, smul_eq_mul, ih]
    ring

/-- The list `bitWords n` contains exactly the words of bits of length `n`. -/
theorem mem_bitWords {n : ℕ} {w : List Bool} : w ∈ bitWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [bitWords]
  | succ n ih =>
    simp only [bitWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨u, hu, rfl | rfl⟩ <;> simp [ih.1 hu]
    · intro hw
      match w, hw with
      | b :: u, hw =>
        refine ⟨u, ih.2 (by simpa using hw), ?_⟩
        cases b <;> simp

/-- **Exhaustive search.** A problem in NP is decided by finitely many trials: for an instance of
size `n` there is a list of fewer than `2 ^ (q n + 1)` words of bits, depending on `n` alone,
that contains an accepted certificate exactly when the answer is yes, and each trial takes the
verifier at most `p n` steps. -/
theorem inNP_exhaustive_search {enc : α → List Γ} {size : α → ℕ} {Y : Set α}
    (h : InNP enc size Y) :
    ∃ (V : Turing.TM2ComputableAux (Γ ⊕ Bool) Bool) (p q : Polynomial ℕ)
      (search : ℕ → List (List Bool)),
      (∀ n, (search n).length < 2 ^ (q.eval n + 1)) ∧ ∀ a : α,
        (∀ c : List Bool, HaltsWithin V (withCertificate (enc a) c) (p.eval (size a))) ∧
        (a ∈ Y ↔ ∃ c ∈ search (size a),
          OutputsWithin V (withCertificate (enc a) c) [true] (p.eval (size a))) := by
  obtain ⟨V, p, q, hV⟩ := inNP_short_certificate h
  refine ⟨V, p, q, fun n => (List.range (q.eval n + 1)).flatMap bitWords, fun n => ?_,
    fun a => ⟨(hV a).1, ?_⟩⟩
  · rw [List.length_flatMap]
    simp only [length_bitWords]
    have : ∀ m : ℕ, ((List.range m).map fun i => 2 ^ i).sum < 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [pow_succ]
        omega
    exact this _
  · rw [(hV a).2]
    constructor
    · rintro ⟨c, hc, hout⟩
      exact ⟨c, List.mem_flatMap.2 ⟨c.length, List.mem_range.2 (by omega), mem_bitWords.2 rfl⟩,
        hout⟩
    · rintro ⟨c, hc, hout⟩
      obtain ⟨l, hl, hcl⟩ := List.mem_flatMap.1 hc
      exact ⟨c, by rw [mem_bitWords.1 hcl]; exact Nat.lt_succ_iff.1 (List.mem_range.1 hl), hout⟩

/-- The alphabet of a problem in NP is finite. -/
theorem inNP_finite {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InNP enc size Y) :
    Finite Γ := by
  obtain ⟨-, -, V, p, -⟩ := h
  have := V.tm.Γk₀Fin
  exact Finite.of_injective (fun g : Γ => V.inputAlphabet.symm (Sum.inl g))
    (fun g g' hgg' => Sum.inl_injective (V.inputAlphabet.symm.injective hgg'))

/-- Being in co-NP is being in NP for the complementary set of positive instances. -/
theorem inCoNP_compl {enc : α → List Γ} {size : α → ℕ} {Y : Set α} :
    InCoNP enc size Yᶜ ↔ InNP enc size Y := by
  rw [InCoNP, compl_compl]

/-- The two definitions are symmetric: if, for given codes and sizes, every problem in NP is in
co-NP, then every problem in co-NP is in NP. -/
theorem inNP_of_inCoNP_of_forall {enc : α → List Γ} {size : α → ℕ}
    (h : ∀ Y : Set α, InNP enc size Y → InCoNP enc size Y) {Y : Set α}
    (hY : InCoNP enc size Y) : InNP enc size Y := by
  have h1 := h Yᶜ hY
  rwa [InCoNP, compl_compl] at h1

/-- Example: the problem on words all of whose instances are positive, with the length of the
word as its size, is in NP: the verifier reads the word and accepts the empty certificate. -/
theorem inNP_univ [Fintype Γ] : InNP (fun w : List Γ => w) List.length Set.univ := by
  refine ⟨⟨Polynomial.X, fun w => by simp⟩, ⟨Polynomial.X, fun w => by simp⟩,
    TM2.scanLeftAux Γ Bool, Polynomial.X + 1, fun w => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨n, hn, cfg, hcfg, h⟩ := TM2.scanLeft_halts w c
    refine haltsWithin_iff_stepsTo.2 ⟨n, by simpa using hn, cfg, hcfg, ?_⟩
    have h' : StepsTo (TM2.scanLeft Γ Bool).step n
        (Turing.initList (TM2.scanLeft Γ Bool) (withCertificate w c)) cfg := h
    simpa using h'
  · refine ⟨fun _ => ⟨[], ?_⟩, fun _ => Set.mem_univ w⟩
    refine Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨w.length + 1, by simp, ?_⟩
    simpa [withCertificate] using TM2.scanLeft_stepsTo (B := Bool) w

/-- Example: the problem on words whose only positive instance is the empty word, with the
length of the word as its size, is in NP: one step tells whether the stack is empty. -/
theorem inNP_nil [Fintype Γ] :
    InNP (fun w : List Γ => w) List.length {w | w = []} := by
  refine ⟨⟨Polynomial.X, fun w => by simp⟩, ⟨Polynomial.X, fun w => by simp⟩,
    TM2.acceptEmptyAux (Γ ⊕ Bool), Polynomial.C 1, fun w => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨cfg, hcfg, h⟩ := TM2.acceptEmpty_halts (withCertificate w c)
    refine haltsWithin_iff_stepsTo.2 ⟨1, by simp, cfg, hcfg, ?_⟩
    simpa using h
  · constructor
    · rintro rfl
      refine ⟨[], Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨1, by simp, ?_⟩⟩
      simpa [withCertificate] using TM2.acceptEmpty_stepsTo_nil (A := Γ ⊕ Bool)
    · rintro ⟨c, hc⟩
      obtain ⟨n, -, h⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hc
      have h' : StepsTo (TM2.acceptEmpty (Γ ⊕ Bool)).step n
          (Turing.initList (TM2.acceptEmpty (Γ ⊕ Bool)) (withCertificate w c))
          (Turing.haltList (TM2.acceptEmpty (Γ ⊕ Bool)) [true]) := by
        simpa using h
      have h2 := ((TM2.acceptEmpty_stepsTo_iff _ _).1 h').1
      have h3 : w = [] ∧ c = [] := by simpa [withCertificate] using h2
      exact h3.1

/-- Example: the problem on words whose positive instances are the non-empty words, with the
length of the word as its size, is in co-NP. -/
theorem inCoNP_ne_nil [Fintype Γ] :
    InCoNP (fun w : List Γ => w) List.length {w | w ≠ []} := by
  have h : ({w | w ≠ []} : Set (List Γ))ᶜ = {w | w = []} := by
    ext w; simp
  rw [InCoNP, h]
  exact inNP_nil

/-- Example with a certificate that is used: for natural numbers written in binary, lowest
digit first, and measured by their number of digits, the problem whether a number is a product
of two numbers greater than one is in NP. A certificate lists the digits of two factors; the
verifier multiplies them and compares the product with the number. -/
theorem inNP_composite :
    InNP Nat.bits (fun n => (Nat.bits n).length) {n | ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b} := by
  refine ⟨⟨Polynomial.X, fun n => by simp⟩, ⟨Polynomial.X, fun n => by simp⟩, TM2.mulCheckerAux,
    Polynomial.C 9 * Polynomial.X ^ 2 + Polynomial.C 2, fun n => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨k, hk, cfg, hcfg, h, -⟩ := TM2.mulChecker_run (Nat.bits n) c
    refine haltsWithin_iff_stepsTo.2 ⟨k, by simpa [pow_two, mul_assoc] using hk, cfg, hcfg, ?_⟩
    simpa [withCertificate] using h
  · rw [Set.mem_ofPred_eq, ← TM2.exists_pairs_iff_composite]
    constructor
    · rintro ⟨ps, hlen, hprod⟩
      obtain ⟨k, hk, cfg, hcfg, h, hacc⟩ := TM2.mulChecker_run (Nat.bits n) (TM2.pairBits ps)
      obtain rfl := hacc.2 ⟨ps, hlen, rfl, by rw [TM2.bitsVal_bits]; exact hprod⟩
      refine ⟨TM2.pairBits ps, Turing.FinTM2.nonempty_outputsInTime_iff.2
        ⟨k, by simpa [pow_two, mul_assoc] using hk, ?_⟩⟩
      simpa [withCertificate] using h
    · rintro ⟨c, hc⟩
      obtain ⟨k', -, h'⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hc
      obtain ⟨k, hk, cfg, hcfg, h, hacc⟩ := TM2.mulChecker_run (Nat.bits n) c
      have h'' : StepsTo TM2.mulChecker.step k'
          (Turing.initList TM2.mulChecker ((Nat.bits n).map Sum.inl ++ c.map Sum.inr))
          (Turing.haltList TM2.mulChecker [true]) := by
        simpa [withCertificate] using h'
      obtain ⟨-, e⟩ := h.halt_unique (TM2.step_eq_none_of_label _ cfg hcfg) h''
        (Turing.FinTM2.step_haltList _ _)
      obtain ⟨ps, hlen, -, hprod⟩ := hacc.1 e
      exact ⟨ps, hlen, by rw [hprod, TM2.bitsVal_bits]⟩

/-- Example: for natural numbers at least two, written in binary and measured by their number
of digits, primality is in co-NP: a factorisation certifies that a number is not prime. -/
theorem inCoNP_prime :
    InCoNP (fun n : {n : ℕ // 2 ≤ n} => Nat.bits (n : ℕ))
      (fun n => (Nat.bits (n : ℕ)).length) {n | Nat.Prime (n : ℕ)} := by
  have h := inNP_comap inNP_composite (fun n : {n : ℕ // 2 ≤ n} => (n : ℕ))
  have e : ({n : {n : ℕ // 2 ≤ n} | Nat.Prime (n : ℕ)})ᶜ =
      (fun n : {n : ℕ // 2 ≤ n} => (n : ℕ)) ⁻¹' {n | ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b} := by
    ext ⟨n, hn⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Nat.not_prime_iff_exists_dvd_lt hn]
    constructor
    · rintro ⟨a, ⟨b, rfl⟩, ha, han⟩
      refine ⟨a, b, ha, ?_, rfl⟩
      by_contra hb
      have hb' : b ≤ 1 := by omega
      have : a * b ≤ a * 1 := Nat.mul_le_mul_left a hb'
      omega
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, Dvd.intro b rfl, ha, by nlinarith⟩
  rw [InCoNP, e]
  exact h

/-- Example: satisfiability. A formula in conjunctive normal form is a list of clauses; a clause
lists, for the variables `0, 1, 2, …` in turn, how each occurs in it: as itself (`some true`),
negated (`some false`) or not at all (`none`); the code writes the clauses one after the other,
each followed by an end mark `none`, and the size is the length of the code. The problem whether
some assignment of truth values makes every clause true, that is, gives in every clause to some
variable the value with which it occurs, is in NP: a certificate lists the values of the
variables, and the verifier evaluates the clauses one by one. -/
theorem inNP_sat :
    InNP (fun φ : List (List (Option Bool)) => φ.flatMap fun r => r.map some ++ [none])
      (fun φ => (φ.flatMap fun r => r.map some ++ [none]).length)
      {φ | ∃ σ : ℕ → Bool, ∀ r ∈ φ, ∃ i : ℕ, r[i]? = some (some (σ i))} := by
  change InNP TM2.cnfCode (fun φ => (TM2.cnfCode φ).length) _
  refine ⟨⟨Polynomial.X, fun φ => by simp⟩, ⟨Polynomial.X, fun φ => by simp⟩, TM2.cnfCheckerAux,
    Polynomial.C 5 * Polynomial.X + Polynomial.C 6, fun φ => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨k, hk, cfg, hcfg, h, -⟩ := TM2.cnfChecker_run φ c
    refine haltsWithin_iff_stepsTo.2 ⟨k, by simpa using hk, cfg, hcfg, ?_⟩
    simpa [withCertificate] using h
  · constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨k, hk, cfg, hcfg, h, hacc⟩ := TM2.cnfChecker_run φ
        ((List.range (TM2.cnfCode φ).length).map σ).reverse
      obtain rfl := hacc.2 ⟨by simp, fun r hr => by
        rw [List.reverse_reverse, TM2.rowHolds_iff]
        obtain ⟨i, hi⟩ := hσ r hr
        have hlt : i < r.length := by
          by_contra hcon
          rw [List.getElem?_eq_none (not_lt.1 hcon)] at hi
          cases hi
        have hN : i < (TM2.cnfCode φ).length := hlt.trans (TM2.length_lt_length_cnfCode hr)
        refine ⟨i, ?_⟩
        rw [hi]
        simp [hN]⟩
      refine ⟨((List.range (TM2.cnfCode φ).length).map σ).reverse,
        Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨k, by simpa using hk, ?_⟩⟩
      simpa [withCertificate] using h
    · rintro ⟨c, hc⟩
      obtain ⟨k', -, h'⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hc
      obtain ⟨k, hk, cfg, hcfg, h, hacc⟩ := TM2.cnfChecker_run φ c
      have h'' : StepsTo TM2.cnfChecker.step k'
          (Turing.initList TM2.cnfChecker ((TM2.cnfCode φ).map Sum.inl ++ c.map Sum.inr))
          (Turing.haltList TM2.cnfChecker [true]) := by
        simpa [withCertificate] using h'
      obtain ⟨-, e⟩ := h.halt_unique (TM2.step_eq_none_of_label _ cfg hcfg) h''
        (Turing.FinTM2.step_haltList _ _)
      obtain ⟨-, hall⟩ := hacc.1 e
      exact ⟨fun i => c.reverse[i]?.getD false, fun r hr => (TM2.rowHolds_iff _ _).1 (hall r hr)⟩

/-- Example: the problem whether no assignment of truth values makes every clause of a formula
in conjunctive normal form true, coded as in `inNP_sat`, is in co-NP: a satisfying assignment
certifies the answer no. -/
theorem inCoNP_unsat :
    InCoNP (fun φ : List (List (Option Bool)) => φ.flatMap fun r => r.map some ++ [none])
      (fun φ => (φ.flatMap fun r => r.map some ++ [none]).length)
      {φ | ¬ ∃ σ : ℕ → Bool, ∀ r ∈ φ, ∃ i : ℕ, r[i]? = some (some (σ i))} := by
  have h : ({φ : List (List (Option Bool)) |
      ¬ ∃ σ : ℕ → Bool, ∀ r ∈ φ, ∃ i : ℕ, r[i]? = some (some (σ i))})ᶜ =
      {φ | ∃ σ : ℕ → Bool, ∀ r ∈ φ, ∃ i : ℕ, r[i]? = some (some (σ i))} := by
    ext φ
    simp
  rw [InCoNP, h]
  exact inNP_sat

/-- Example: the problem on words none of whose instances is positive, with the length of the
word as its size, is in NP: the verifier halts at once without accepting. -/
theorem inNP_empty [Fintype Γ] : InNP (fun w : List Γ => w) List.length ∅ := by
  refine ⟨⟨Polynomial.X, fun w => by simp⟩, ⟨Polynomial.X, fun w => by simp⟩,
    TM2.rejectAllAux (Γ ⊕ Bool), Polynomial.C 1, fun w => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨cfg, hcfg, h⟩ := TM2.rejectAll_halts (withCertificate w c)
    refine haltsWithin_iff_stepsTo.2 ⟨1, by simp, cfg, hcfg, ?_⟩
    simpa using h
  · refine ⟨fun hw => hw.elim, ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨n, -, h⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hc
    have h' : StepsTo (TM2.rejectAll (Γ ⊕ Bool)).step n
        (Turing.initList (TM2.rejectAll (Γ ⊕ Bool)) (withCertificate w c))
        (Turing.haltList (TM2.rejectAll (Γ ⊕ Bool)) [true]) := by
      simpa using h
    exact (TM2.rejectAll_not_stepsTo _ _ _ h').elim

/-- Example: the problem on words all of whose instances are positive, with the length of the
word as its size, is in co-NP. -/
theorem inCoNP_univ [Fintype Γ] : InCoNP (fun w : List Γ => w) List.length Set.univ := by
  rw [InCoNP, Set.compl_univ]
  exact inNP_empty

/-- Example: the problem on words none of whose instances is positive, with the length of the
word as its size, is in co-NP. -/
theorem inCoNP_empty [Fintype Γ] : InCoNP (fun w : List Γ => w) List.length ∅ := by
  rw [InCoNP, Set.compl_empty]
  exact inNP_univ

/-- Membership in a problem in P only depends on the code of an instance. -/
theorem inP_same_code {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InP enc size Y)
    {a b : α} (hab : enc a = enc b) : a ∈ Y ↔ b ∈ Y := by
  obtain ⟨-, f, hf, M, p, hM⟩ := h
  obtain ⟨ea⟩ := hM a
  obtain ⟨eb⟩ := hM b
  rw [hab] at ea
  have e := Turing.FinTM2.outputsInTime_output_unique ea eb
  have e' : f a = f b := by simpa using e
  rw [← hf a, ← hf b, e']

/-- Example: the problem on words all of whose instances are positive, with the length of the
word as its size, is in P: the machine erases the word and answers `true`. -/
theorem inP_univ [Fintype Γ] : InP (fun w : List Γ => w) List.length Set.univ := by
  refine ⟨⟨Polynomial.X, fun w => by simp⟩, fun _ => true, fun w => by simp,
    Turing.FinTM2.constAux Γ [true], Polynomial.X + 1, fun w => ?_⟩
  exact Turing.FinTM2.nonempty_outputsInTime_mono
    (Turing.FinTM2.constAux_outputsInTime [true] w) (by simp)

/-- Example: the problem on words none of whose instances is positive, with the length of the
word as its size, is in P: the machine erases the word and answers `false`. -/
theorem inP_empty [Fintype Γ] : InP (fun w : List Γ => w) List.length ∅ := by
  refine ⟨⟨Polynomial.X, fun w => by simp⟩, fun _ => false, fun w => by simp,
    Turing.FinTM2.constAux Γ [false], Polynomial.X + 1, fun w => ?_⟩
  exact Turing.FinTM2.nonempty_outputsInTime_mono
    (Turing.FinTM2.constAux_outputsInTime [false] w) (by simp)

/-- Example with an answer that depends on the instance: with the length of the word as its
size, the problem whether a binary word has an even number of letters is in P: the machine pops
the letters, keeping count modulo two. -/
theorem inP_even_length :
    InP (fun w : List Bool => w) List.length {w | Even w.length} := by
  refine ⟨⟨Polynomial.X, fun w => by simp⟩, fun w => decide (Even w.length), fun w => by simp,
    TM2.foldAux (fun (b : Bool) (_ : Bool) => !b) true id, Polynomial.X + 1, fun w => ?_⟩
  refine Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨w.length + 1, by simp, ?_⟩
  have h := TM2.fold_stepsTo (fun (b : Bool) (_ : Bool) => !b) true id w
  have e : ∀ (w : List Bool) (b : Bool),
      w.foldl (fun (b : Bool) (_ : Bool) => !b) b = (decide (Even w.length) == b) := by
    intro w
    induction w with
    | nil => intro b; simp
    | cons a w ih =>
      intro b
      rw [List.foldl_cons, ih]
      by_cases hw : Even w.length <;> cases b <;> simp [Nat.even_add_one, hw]
  rw [e] at h
  simpa using h

/-- Examples: with the length of the word as its size, every regular language is in P: a
finite automaton that accepts it is a machine that answers after one step per letter and one
more. -/
theorem inP_accepts [Fintype Γ] {Q : Type} [Fintype Q] (D : DFA Γ Q) :
    InP (fun w : List Γ => w) List.length {w | w ∈ D.accepts} := by
  classical
  refine ⟨⟨Polynomial.X, fun w => by simp⟩, fun w => decide (w ∈ D.accepts), fun w => by simp,
    TM2.foldAux D.step D.start (fun q => decide (q ∈ D.accept)), Polynomial.X + 1, fun w => ?_⟩
  refine Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨w.length + 1, by simp, ?_⟩
  have h := TM2.fold_stepsTo D.step D.start (fun q => decide (q ∈ D.accept)) w
  have e : decide (List.foldl D.step D.start w ∈ D.accept) = decide (w ∈ D.accepts) := by
    simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom]
  rw [e] at h
  simpa using h

/-- For a problem in P the length of the code is at most a polynomial in the size: the machine
has to empty its input stack before it answers. -/
theorem inP_length_le {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InP enc size Y) :
    ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a) := by
  obtain ⟨-, f, -, M, p, hM⟩ := h
  refine ⟨Polynomial.C 1 + Polynomial.C (TM2.opsBound M.tm) * p, fun a => ?_⟩
  obtain ⟨e⟩ := hM a
  have h1 := TM2.length_input_le M.tm e
  simp only [List.length_map, List.length_singleton] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

/-- The answers of a problem in P may be exchanged: the complementary problem is in P, read off
the same machine with the two output letters renamed. -/
theorem inP_compl {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InP enc size Y) :
    InP enc size Yᶜ := by
  obtain ⟨hs, f, hf, M, p, hM⟩ := h
  refine ⟨hs, fun a => !f a, fun a => by simp [← hf a], ⟨M.tm, M.inputAlphabet,
    M.outputAlphabet.trans (Equiv.boolNot)⟩, p, fun a => ?_⟩
  obtain ⟨e⟩ := hM a
  refine ⟨?_⟩
  have h2 : ([!f a].map (M.outputAlphabet.trans Equiv.boolNot).invFun) =
      [f a].map M.outputAlphabet.invFun := by
    simp [Equiv.boolNot]
  rw [h2]
  exact e

/-- A problem with finitely many instances is always soluble: whatever the size, it is in P as
soon as the answer is a function of the code. The machine remembers the letters that it pops,
up to the greatest length of a code, and looks the answer up. -/
theorem inP_of_finite [Finite α] [Finite Γ] (enc : α → List Γ) (size : α → ℕ) {Y : Set α}
    (hY : ∀ a b, enc a = enc b → (a ∈ Y ↔ b ∈ Y)) : InP enc size Y := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨N, hN⟩ : ∃ N, ∀ a, (enc a).length ≤ N :=
    ⟨Finset.univ.sup fun a => (enc a).length,
      fun a => Finset.le_sup (f := fun a => (enc a).length) (Finset.mem_univ a)⟩
  have : Fintype {w : List Γ // w.length ≤ N + 1} := (List.finite_length_le Γ (N + 1)).fintype
  let δ : {w : List Γ // w.length ≤ N + 1} → Γ → {w : List Γ // w.length ≤ N + 1} := fun q g =>
    if h : q.1.length ≤ N then ⟨q.1 ++ [g], by simpa using h⟩ else q
  let out : {w : List Γ // w.length ≤ N + 1} → Bool := fun q => decide (∃ a ∈ Y, enc a = q.1)
  have key : ∀ w : List Γ, (w.foldl δ ⟨[], by simp⟩).1 = w.take (N + 1) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w g ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases h : w.length ≤ N
      · have h1 : (w.foldl δ ⟨[], by simp⟩).1 = w := by rw [ih, List.take_of_length_le (by omega)]
        have h2 : (w.foldl δ ⟨[], by simp⟩).1.length ≤ N := by rw [h1]; exact h
        simp only [δ, dif_pos h2, h1]
        rw [List.take_of_length_le (by simp; omega)]
      · have h2 : ¬ (w.foldl δ ⟨[], by simp⟩).1.length ≤ N := by
          rw [ih, List.length_take]
          omega
        simp only [δ, dif_neg h2, ih]
        rw [List.take_append_of_le_length (by omega)]
  refine ⟨⟨Polynomial.C (Finset.univ.sup size), fun a => ?_⟩, fun a => decide (a ∈ Y),
    fun a => by simp, TM2.foldAux δ ⟨[], by simp⟩ out, Polynomial.C (N + 1), fun a => ?_⟩
  · rw [Polynomial.eval_C]
    exact Finset.le_sup (Finset.mem_univ a)
  refine Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨(enc a).length + 1, by simpa using hN a, ?_⟩
  have h := TM2.fold_stepsTo δ ⟨[], by simp⟩ out (enc a)
  have e : out ((enc a).foldl δ ⟨[], by simp⟩) = decide (a ∈ Y) := by
    simp only [out, key, List.take_of_length_le (Nat.le_succ_of_le (hN a))]
    refine decide_eq_decide.2 ⟨?_, fun ha => ⟨a, ha, rfl⟩⟩
    rintro ⟨b, hb, hba⟩
    exact (hY b a hba).1 hb
  rw [e] at h
  simpa using h

/-- The class P does not change when the size is replaced by a polynomially larger one: if
`size a ≤ q (size' a)` for a polynomial `q`, and `size'` is still at most polynomial in the
length of the code, a problem in P for `size` is in P for `size'`. -/
theorem inP_of_size_le {enc : α → List Γ} {size size' : α → ℕ} {Y : Set α}
    (h : InP enc size Y) (q : Polynomial ℕ) (hq : ∀ a, size a ≤ q.eval (size' a))
    (hs' : ∃ q' : Polynomial ℕ, ∀ a, size' a ≤ q'.eval (enc a).length) :
    InP enc size' Y := by
  obtain ⟨-, f, hf, M, p, hM⟩ := h
  exact ⟨hs', f, hf, M, p.comp q, fun a => Turing.FinTM2.nonempty_outputsInTime_mono (hM a)
    (Polynomial.eval_le_eval_comp_nat p q (hq a))⟩

/-- The usual class is given back: with the length of the code as size, a problem is in P
exactly when the function that answers it is computable in polynomial time in Mathlib's sense,
`Turing.TM2ComputableInPolyTime`. -/
theorem inP_length_iff (enc : α → List Γ) (Y : Set α) [DecidablePred (· ∈ Y)] :
    InP enc (fun a => (enc a).length) Y ↔ Nonempty (Turing.TM2ComputableInPolyTime enc
      (fun b : Bool => [b]) fun a => decide (a ∈ Y)) := by
  constructor
  · rintro ⟨-, f, hf, M, p, hM⟩
    have hfY : f = fun a => decide (a ∈ Y) := funext fun a => by
      by_cases ha : a ∈ Y
      · simpa [ha] using (hf a).2 ha
      · simpa [ha] using fun h => ha ((hf a).1 h)
    subst hfY
    exact ⟨⟨M, p, fun a => Classical.choice (hM a)⟩⟩
  · rintro ⟨h⟩
    exact ⟨⟨Polynomial.X, fun a => by simp⟩, fun a => decide (a ∈ Y), fun a => by simp,
      h.toTM2ComputableAux, h.time, fun a => ⟨h.outputsFun a⟩⟩

/-- The usual class is given back: a size that is polynomially equivalent to the length of the
code, such as the number of digits of a number or the number of tetrahedra of a triangulation
under a reasonable code, gives the same class P as the length of the code. -/
theorem inP_iff_length {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (q q' : Polynomial ℕ)
    (hq : ∀ a, size a ≤ q.eval (enc a).length) (hq' : ∀ a, (enc a).length ≤ q'.eval (size a)) :
    InP enc size Y ↔ InP enc (fun a => (enc a).length) Y :=
  ⟨fun h => inP_of_size_le h q hq ⟨Polynomial.X, fun a => by simp⟩,
    fun h => inP_of_size_le h q' hq' ⟨q, hq⟩⟩

/-- Every problem in P is in NP: the verifier refuses at the first letter of a certificate, and
on an instance without certificate it runs the deciding machine. -/
theorem inNP_of_inP {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InP enc size Y) :
    InNP enc size Y := by
  have hlen := inP_length_le h
  by_cases hΓ : Nonempty Γ
  · obtain ⟨hs, f, hf, M, p, hM⟩ := h
    obtain ⟨g⟩ := hΓ
    refine ⟨hs, hlen, ⟨TM2.prefixMachine M.tm (M.inputAlphabet.symm g),
      Equiv.sumCongr M.inputAlphabet (Equiv.refl Bool), M.outputAlphabet⟩,
      Polynomial.C 4 + Polynomial.C (2 * TM2.opsBound M.tm + 1) * p, fun a => ?_⟩
    obtain ⟨n, hn, hrun⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 (hM a)
    have hlen' := TM2.length_input_le M.tm (Classical.choice (hM a))
    simp only [List.length_map, List.length_singleton] at hlen'
    have hbound : 2 * ((enc a).map M.inputAlphabet.invFun).length + 2 + n ≤
        (Polynomial.C 4 + Polynomial.C (2 * TM2.opsBound M.tm + 1) * p).eval (size a) := by
      simp only [List.length_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    have hw : ∀ c : List Bool, (withCertificate (enc a) c).map
        (Equiv.sumCongr M.inputAlphabet (Equiv.refl Bool)).invFun =
        ((enc a).map M.inputAlphabet.invFun).map Sum.inl ++ c.map Sum.inr := by
      intro c
      simp [withCertificate, Function.comp_def]
    constructor
    · intro c
      obtain ⟨k, hk, cfg, hcfg, hsteps, -⟩ :=
        TM2.prefixMachine_run M.tm (M.inputAlphabet.symm g) hrun c
      refine haltsWithin_iff_stepsTo.2 ⟨k, hk.trans hbound, cfg, hcfg, ?_⟩
      rw [← hw] at hsteps
      exact hsteps
    · constructor
      · intro ha
        obtain ⟨k, hk, cfg, hcfg, hsteps, hacc⟩ :=
          TM2.prefixMachine_run M.tm (M.inputAlphabet.symm g) hrun []
        have hfa : f a = true := (hf a).2 ha
        rw [hfa] at hacc
        obtain rfl := (hacc _).2 ⟨rfl, rfl⟩
        rw [← hw] at hsteps
        exact ⟨[], Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨k, hk.trans hbound, hsteps⟩⟩
      · rintro ⟨c, hc⟩
        obtain ⟨k', -, h'⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hc
        obtain ⟨k, hk, cfg, hcfg, hsteps, hacc⟩ :=
          TM2.prefixMachine_run M.tm (M.inputAlphabet.symm g) hrun c
        rw [← hw] at hsteps
        obtain ⟨-, e⟩ := hsteps.halt_unique (TM2.step_eq_none_of_label _ cfg hcfg) h'
          (Turing.FinTM2.step_haltList _ _)
        have e' := ((hacc _).1 e).2
        have hfa : true = f a := by simpa using e'
        exact (hf a).1 hfa.symm
  · have : IsEmpty Γ := not_nonempty_iff.1 hΓ
    have : Fintype Γ := Fintype.ofIsEmpty
    have henc : ∀ a, enc a = [] := fun a => by
      cases henc : enc a with
      | nil => rfl
      | cons g _ => exact (IsEmpty.false g).elim
    by_cases hY : ∃ a₀, a₀ ∈ Y
    · obtain ⟨a₀, ha₀⟩ := hY
      have hall : enc ⁻¹' {w | w = []} = Y := by
        ext a
        have h1 := inP_same_code h (a := a) (b := a₀) ((henc a).trans (henc a₀).symm)
        simp [henc a, h1, ha₀]
      rw [← hall]
      obtain ⟨q', hq'⟩ := hlen
      exact inNP_of_size_le (inNP_comap inNP_nil enc) q' hq' h.1
    · have hnone : enc ⁻¹' (∅ : Set (List Γ)) = Y := by
        ext a
        simp only [Set.preimage_empty, Set.mem_empty_iff_false, false_iff]
        exact fun ha => hY ⟨a, ha⟩
      rw [← hnone]
      obtain ⟨q', hq'⟩ := hlen
      exact inNP_of_size_le (inNP_comap inNP_empty enc) q' hq' h.1

/-- Every problem in P is in co-NP. -/
theorem inCoNP_of_inP {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InP enc size Y) :
    InCoNP enc size Y :=
  inNP_of_inP (inP_compl h)

/-- The usual class is given back: a size that is polynomially equivalent to the length of the
code gives the same class NP as the length of the code. -/
theorem inNP_iff_length {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (q q' : Polynomial ℕ)
    (hq : ∀ a, size a ≤ q.eval (enc a).length) (hq' : ∀ a, (enc a).length ≤ q'.eval (size a)) :
    InNP enc size Y ↔ InNP enc (fun a => (enc a).length) Y :=
  ⟨fun h => inNP_of_size_le h q hq ⟨Polynomial.X, fun a => by simp⟩,
    fun h => inNP_of_size_le h q' hq' ⟨q, hq⟩⟩

/-- The usual class is given back: a size that is polynomially equivalent to the length of the
code gives the same class co-NP as the length of the code. -/
theorem inCoNP_iff_length {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (q q' : Polynomial ℕ)
    (hq : ∀ a, size a ≤ q.eval (enc a).length) (hq' : ∀ a, (enc a).length ≤ q'.eval (size a)) :
    InCoNP enc size Y ↔ InCoNP enc (fun a => (enc a).length) Y :=
  inNP_iff_length q q' hq hq'

/-- The usual class is given back: a problem in NP for some size is in NP for the length of its
code. -/
theorem inNP_length_of_inNP {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InNP enc size Y) :
    InNP enc (fun a => (enc a).length) Y := by
  obtain ⟨q, hq⟩ := h.1
  exact inNP_of_size_le h q hq ⟨Polynomial.X, fun a => by simp⟩

/-- A problem in co-NP for some size is in co-NP for the length of its code. -/
theorem inCoNP_length_of_inCoNP {enc : α → List Γ} {size : α → ℕ} {Y : Set α}
    (h : InCoNP enc size Y) : InCoNP enc (fun a => (enc a).length) Y :=
  inNP_length_of_inNP h

/-- A problem in P for some size is in P for the length of its code. -/
theorem inP_length_of_inP {enc : α → List Γ} {size : α → ℕ} {Y : Set α} (h : InP enc size Y) :
    InP enc (fun a => (enc a).length) Y := by
  obtain ⟨q, hq⟩ := h.1
  exact inP_of_size_le h q hq ⟨Polynomial.X, fun a => by simp⟩

/-- The class does not depend on the size chosen: any two sizes that are polynomially equivalent
to the length of the code give the same problems in NP. -/
theorem inNP_of_size_equiv {enc : α → List Γ} {size size' : α → ℕ} {Y : Set α}
    (h : InNP enc size Y) (hs : ∃ q : Polynomial ℕ, ∀ a, size' a ≤ q.eval (enc a).length)
    (hs' : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size' a)) : InNP enc size' Y := by
  obtain ⟨q, hq⟩ := h.1
  obtain ⟨q', hq'⟩ := hs'
  exact inNP_of_size_le h (q.comp q')
    (fun a => (hq a).trans (Polynomial.eval_le_eval_comp_nat q q' (hq' a))) hs

/-- Non-examples: a size that is not polynomially equivalent to the length of the word is
refused, whatever the problem: neither a size exponential in the length, for which a polynomial
running time could be exponential in the length of the word, nor the constant size `0`. -/
theorem not_inNP_of_size (Y : Set (List Bool)) :
    ¬ InNP (fun w : List Bool => w) (fun w => 2 ^ w.length) Y ∧
      ¬ InNP (fun w : List Bool => w) (fun _ => 0) Y := by
  constructor
  · rintro ⟨⟨q, hq⟩, -⟩
    obtain ⟨n, hn⟩ := q.exists_eval_lt_two_pow
    have := hq (List.replicate n true)
    simp only [List.length_replicate] at this
    omega
  · rintro ⟨-, ⟨q, hq⟩, -⟩
    have := hq (List.replicate (q.eval 0 + 1) true)
    simp at this

/-- Non-examples: no problem on binary words is in co-NP for a size exponential in the length of
the word, or for the constant size `0`. -/
theorem not_inCoNP_of_size (Y : Set (List Bool)) :
    ¬ InCoNP (fun w : List Bool => w) (fun w => 2 ^ w.length) Y ∧
      ¬ InCoNP (fun w : List Bool => w) (fun _ => 0) Y :=
  not_inNP_of_size Yᶜ

/-- Non-examples: no problem on binary words is in P for a size exponential in the length of the
word, or for the constant size `0`. -/
theorem not_inP_of_size (Y : Set (List Bool)) :
    ¬ InP (fun w : List Bool => w) (fun w => 2 ^ w.length) Y ∧
      ¬ InP (fun w : List Bool => w) (fun _ => 0) Y := by
  constructor
  · rintro ⟨⟨q, hq⟩, -⟩
    obtain ⟨n, hn⟩ := q.exists_eval_lt_two_pow
    have := hq (List.replicate n true)
    simp only [List.length_replicate] at this
    omega
  · intro h
    obtain ⟨q, hq⟩ := inP_length_le h
    have := hq (List.replicate (q.eval 0 + 1) true)
    simp at this

/-- With the length of the code as size, a problem with an injective code is in P exactly when
the function that answers it, its value written as a one-letter word, is computable in polynomial
time in the sense of `Complexity.InFP`. -/
theorem inP_length_iff_inFP (enc : α → List Γ) (henc : Function.Injective enc) (Y : Set α) :
    InP enc (fun a => (enc a).length) Y ↔
      ∃ f : α → Bool, (∀ a, f a = true ↔ a ∈ Y) ∧ InFP enc (fun b : Bool => [b]) f := by
  constructor
  · rintro ⟨-, f, hf, h⟩
    exact ⟨f, hf, henc, fun b b' e => by simpa using e, h⟩
  · rintro ⟨f, hf, -, -, h⟩
    exact ⟨⟨Polynomial.X, fun a => by simp⟩, f, hf, h⟩

/-- For a fixed code, only countably many problems lie in NP, whatever the size measure: the
positive instances are read off the outputs of the verifier. -/
theorem countable_inNP (enc : α → List Γ) :
    {Y : Set α | ∃ size, InNP enc size Y}.Countable := by
  refine ((Turing.TM2ComputableAux.countable_outputs (Γ₀ := Γ ⊕ Bool) (Γ₁ := Bool)).image
    (fun R => {a | ∃ c, (withCertificate (enc a) c, [true]) ∈ R})).mono ?_
  rintro Y ⟨size, -, -, V, p, h⟩
  refine ⟨_, ⟨V, rfl⟩, Set.ext fun a => ?_⟩
  rw [(h a).2]
  constructor
  · rintro ⟨c, t, hc⟩
    exact ⟨c, outputsWithin_of_haltsWithin ((h a).1 c) hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, _, hc⟩

/-- For a fixed code, only countably many problems lie in co-NP, whatever the size measure. -/
theorem countable_inCoNP (enc : α → List Γ) :
    {Y : Set α | ∃ size, InCoNP enc size Y}.Countable := by
  refine ((countable_inNP enc).image compl).mono ?_
  rintro Y ⟨size, h⟩
  exact ⟨Yᶜ, ⟨size, h⟩, compl_compl Y⟩

/-- Non-example: some set of binary words, written as themselves, is neither in P, nor in NP,
nor in co-NP, whatever the size measure. -/
theorem exists_not_inNP :
    ∃ Y : Set (List Bool), ∀ size : List Bool → ℕ,
      ¬ InP (fun w => w) size Y ∧ ¬ InNP (fun w => w) size Y ∧ ¬ InCoNP (fun w => w) size Y := by
  have hc := (countable_inNP (fun w : List Bool => w)).union
    (countable_inCoNP (fun w : List Bool => w))
  obtain ⟨Y, hY⟩ : ∃ Y, Y ∉ {Y : Set (List Bool) | ∃ size, InNP (fun w => w) size Y} ∪
      {Y | ∃ size, InCoNP (fun w => w) size Y} := by
    by_contra hall
    have : Countable (Set (List Bool)) :=
      Set.countable_univ_iff.1 (hc.mono fun Y _ => not_exists_not.1 hall Y)
    obtain ⟨f, hf⟩ := exists_injective_nat (Set (List Bool))
    exact Function.cantor_injective (fun Y => List.replicate (f Y) true)
      (fun Y Y' h => hf (by simpa using congrArg List.length h))
  refine ⟨Y, fun size => ⟨fun h => hY (Or.inl ⟨size, inNP_of_inP h⟩),
    fun h => hY (Or.inl ⟨size, h⟩), fun h => hY (Or.inr ⟨size, h⟩)⟩⟩

/-- Property: NP is closed under polynomial-time many-one reductions. Let two problems be
written over the same alphabet. If a function `f` in FP maps the instances of the first problem
to those of the second, positive instances exactly to positive ones, and the second problem is
in NP, then so is the first: its verifier computes the code of `f a` from the code of `a`, in
front of the certificate, which is not moved, and then runs the verifier of the second
problem. -/
theorem inNP_of_reduction {enc : α → List Γ} {size : α → ℕ} {enc' : β → List Γ} {size' : β → ℕ}
    {Y : Set α} {Z : Set β} {f : α → β}
    (hs : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hs' : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    (hf : InFP enc enc' f) (hYZ : ∀ a, a ∈ Y ↔ f a ∈ Z) (hZ : InNP enc' size' Z) :
    InNP enc size Y := by
  refine inNP_of_size_equiv (size := fun a => (enc a).length) ?_ hs hs'
  have hZ' := inNP_length_of_inNP hZ
  by_cases hΓ : Nonempty Γ
  · obtain ⟨γ₀⟩ := hΓ
    obtain ⟨-, -, M, pf, hM⟩ := hf
    obtain ⟨-, -, V, pV, hV⟩ := hZ'
    have hlen : ∀ a, (enc' (f a)).length ≤
        (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * pf).eval (enc a).length := fun a => by
      simpa using TM2.length_output_le M.tm (Classical.choice (hM a))
    -- the run of the new verifier on an instance and a certificate
    have key : ∀ (a : α) (c : List Bool), ∃ (nB : ℕ) (c' : V.tm.Cfg) (n : ℕ)
        (cfg : (M.reduce V γ₀).tm.Cfg),
        nB ≤ pV.eval (enc' (f a)).length ∧ c'.l = none ∧
        StepsTo V.tm.step nB (Turing.initList V.tm
          ((withCertificate (enc' (f a)) c).map V.inputAlphabet.invFun)) c' ∧
        n ≤ (2 * Polynomial.X + 2 * (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * pf) + 4 +
          pf + pV.comp (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * pf)).eval
            (enc a).length ∧ cfg.l = none ∧
        (∀ v, cfg = Turing.haltList (M.reduce V γ₀).tm v ↔ c' = Turing.haltList V.tm v) ∧
        StepsTo (M.reduce V γ₀).tm.step n (Turing.initList (M.reduce V γ₀).tm
          ((withCertificate (enc a) c).map (M.reduce V γ₀).inputAlphabet.invFun)) cfg := by
      intro a c
      obtain ⟨nA, hnA, hA⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 (hM a)
      obtain ⟨nB, hnB, c', hc', hB⟩ := haltsWithin_iff_stepsTo.1 ((hV (f a)).1 c)
      have hnB : nB ≤ pV.eval (enc' (f a)).length := hnB
      obtain ⟨cfg, hcfg, hout, hW⟩ := M.reduce_stepsTo V γ₀ hA c hB
      refine ⟨nB, c', _, cfg, hnB, hc', hB, ?_, hcfg hc', hout, hW⟩
      have h1 := hlen a
      have h2 := pV.eval_le_eval_comp_nat
        (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * pf) h1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_ofNat] at h1 h2 ⊢
      omega
    refine ⟨⟨Polynomial.X, fun a => by simp⟩, ⟨Polynomial.X, fun a => by simp⟩, M.reduce V γ₀,
      2 * Polynomial.X + 2 * (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * pf) + 4 + pf +
        pV.comp (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * pf),
      fun a => ⟨fun c => ?_, ?_⟩⟩
    · obtain ⟨nB, c', n, cfg, -, -, -, hn, hcfg, -, hW⟩ := key a c
      exact haltsWithin_iff_stepsTo.2 ⟨n, hn, cfg, hcfg, hW⟩
    · rw [hYZ a, (hV (f a)).2]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨nB, c', n, cfg, -, hc', hB, hn, -, hout, hW⟩ := key a c
        obtain ⟨k, -, hk⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hc
        obtain ⟨-, e⟩ := hB.halt_unique (TM2.step_eq_none_of_label _ c' hc') hk
          (Turing.FinTM2.step_haltList _ _)
        rw [(hout _).2 e] at hW
        exact ⟨c, Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨n, hn, hW⟩⟩
      · rintro ⟨c, hc⟩
        obtain ⟨nB, c', n, cfg, hnB, -, hB, -, hcfg, hout, hW⟩ := key a c
        obtain ⟨k, -, hk⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hc
        obtain ⟨-, e⟩ := hW.halt_unique (TM2.step_eq_none_of_label _ cfg hcfg) hk
          (Turing.FinTM2.step_haltList _ _)
        rw [(hout _).1 e] at hB
        exact ⟨c, Turing.FinTM2.nonempty_outputsInTime_iff.2 ⟨nB, hnB, hB⟩⟩
  · have : IsEmpty Γ := not_nonempty_iff.1 hΓ
    have : Fintype Γ := Fintype.ofIsEmpty
    have henc' : ∀ b, enc' b = [] := fun b => by
      cases henc : enc' b with
      | nil => rfl
      | cons g _ => exact (IsEmpty.false g).elim
    by_cases hY : ∃ a₀, a₀ ∈ Y
    · obtain ⟨a₀, ha₀⟩ := hY
      have hall : enc ⁻¹' Set.univ = Y := by
        ext a
        have h1 := inNP_same_code hZ (a := f a) (b := f a₀) ((henc' _).trans (henc' _).symm)
        simp [hYZ a, h1, ← hYZ a₀, ha₀]
      rw [← hall]
      exact inNP_comap inNP_univ enc
    · have hnone : enc ⁻¹' (∅ : Set (List Γ)) = Y := by
        ext a
        simp only [Set.preimage_empty, Set.mem_empty_iff_false, false_iff]
        exact fun ha => hY ⟨a, ha⟩
      rw [← hnone]
      exact inNP_comap inNP_empty enc

/-- Property: co-NP is closed under polynomial-time many-one reductions. -/
theorem inCoNP_of_reduction {enc : α → List Γ} {size : α → ℕ} {enc' : β → List Γ}
    {size' : β → ℕ} {Y : Set α} {Z : Set β} {f : α → β}
    (hs : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hs' : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    (hf : InFP enc enc' f) (hYZ : ∀ a, a ∈ Y ↔ f a ∈ Z) (hZ : InCoNP enc' size' Z) :
    InCoNP enc size Y :=
  inNP_of_reduction (Z := Zᶜ) hs hs' hf (fun a => not_congr (hYZ a)) hZ

/-- Property: if a problem to which every problem in NP reduces in polynomial time (an NP-hard
problem, such as an NP-complete one) lies in co-NP, then NP and co-NP coincide: a problem over
the same alphabet is in NP exactly when it is in co-NP. -/
theorem inNP_iff_inCoNP_of_hard {enc' : β → List Γ} {size' : β → ℕ} {Z : Set β}
    (hhard : ∀ (α : Type) (enc : α → List Γ) (Y : Set α),
      InNP enc (fun a => (enc a).length) Y → ∃ f : α → β, InFP enc enc' f ∧ ∀ a, a ∈ Y ↔ f a ∈ Z)
    (hZ : InCoNP enc' size' Z) {enc : α → List Γ} {size : α → ℕ} {Y : Set α} :
    InNP enc size Y ↔ InCoNP enc size Y := by
  have key : ∀ Y : Set α, InNP enc size Y → InCoNP enc size Y := fun Y hY => by
    obtain ⟨f, hf, hYZ⟩ := hhard α enc Y (inNP_length_of_inNP hY)
    exact inCoNP_of_reduction hY.1 hY.2.1 hf hYZ hZ
  refine ⟨key Y, fun h => ?_⟩
  have h' := key Yᶜ h
  unfold InCoNP at h'
  rwa [compl_compl] at h'

/-- Property: P is closed under polynomial-time many-one reductions: the deciding machine of the
second problem is run on the output of the machine that computes the reduction. Here the two
problems may be written over different alphabets. -/
theorem inP_of_reduction {Γ' : Type} {enc : α → List Γ} {size : α → ℕ} {enc' : β → List Γ'}
    {size' : β → ℕ} {Y : Set α} {Z : Set β} {f : α → β}
    (hs : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hs' : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    (hf : InFP enc enc' f) (hYZ : ∀ a, a ∈ Y ↔ f a ∈ Z) (hZ : InP enc' size' Z) :
    InP enc size Y := by
  obtain ⟨q', hq'⟩ := hs'
  refine inP_of_size_le (size := fun a => (enc a).length) ?_ q' hq' hs
  obtain ⟨-, g, hg, M₂, p₂, h₂⟩ := inP_length_of_inP hZ
  obtain ⟨-, -, M₁, p₁, h₁⟩ := hf
  have hlen : ∀ a, (enc' (f a)).length ≤
      (Polynomial.X + Polynomial.C (TM2.opsBound M₁.tm) * p₁).eval (enc a).length := fun a => by
    simpa using TM2.length_output_le M₁.tm (Classical.choice (h₁ a))
  refine ⟨⟨Polynomial.X, fun a => by simp⟩, fun a => g (f a),
    fun a => (hg (f a)).trans (hYZ a).symm, M₁.seq M₂,
    p₁ + 2 * (Polynomial.X + Polynomial.C (TM2.opsBound M₁.tm) * p₁) + 2 +
      p₂.comp (Polynomial.X + Polynomial.C (TM2.opsBound M₁.tm) * p₁), fun a => ?_⟩
  refine Turing.FinTM2.nonempty_outputsInTime_mono (M₁.seq_outputsInTime M₂ (h₁ a) (h₂ (f a))) ?_
  have h1 := hlen a
  have h2 := p₂.eval_le_eval_comp_nat
    (Polynomial.X + Polynomial.C (TM2.opsBound M₁.tm) * p₁) h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at h1 h2 ⊢
  omega

/-- Property: if a problem to which every problem in NP reduces in polynomial time lies in P,
then P and NP coincide: a problem over the same alphabet is in NP exactly when it is in P. -/
theorem inNP_iff_inP_of_hard {enc' : β → List Γ} {size' : β → ℕ} {Z : Set β}
    (hhard : ∀ (α : Type) (enc : α → List Γ) (Y : Set α),
      InNP enc (fun a => (enc a).length) Y → ∃ f : α → β, InFP enc enc' f ∧ ∀ a, a ∈ Y ↔ f a ∈ Z)
    (hZ : InP enc' size' Z) {enc : α → List Γ} {size : α → ℕ} {Y : Set α} :
    InNP enc size Y ↔ InP enc size Y := by
  refine ⟨fun hY => ?_, inNP_of_inP⟩
  obtain ⟨f, hf, hYZ⟩ := hhard α enc Y (inNP_length_of_inNP hY)
  exact inP_of_reduction hY.1 hY.2.1 hf hYZ hZ

end Complexity.Decision
