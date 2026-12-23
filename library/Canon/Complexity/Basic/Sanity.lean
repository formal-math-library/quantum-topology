import Canon.Complexity.Basic
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.Complexity.Words
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Canon.Lemmas.TM2.BinaryMul
import Canon.Lemmas.TM2.Const
import Canon.Lemmas.TM2.Run

/-!
# Tests for polynomial-time computation

Runs of a concrete machine checked against `Complexity.OutputsWithin`; then, for
`Complexity.InFP`: the link with Mathlib's `Turing.TM2ComputableInPolyTime`; the output word
determines the answer; the identity, the constant functions, the mirror image of a word, the
successor on binary numerals and the multiplication of two numbers written in binary as members;
the polynomial bound on the length of the values; closure under composition; the passage to and
from other measures of the instances; and four problems that are not members: one with
exponentially long values, the unary form of a number given in binary, and two whose codes of
the answers or of the instances are not injective.
-/
namespace Complexity

open Turing

section Machines

variable {Γ₀ Γ₁ : Type}

/-- The output of a machine on a word is unique, whatever the time bounds. -/
theorem OutputsWithin.output_unique {M : TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {v v' : List Γ₁}
    {t t' : ℕ} (h : OutputsWithin M w v t) (h' : OutputsWithin M w v' t') : v = v' := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  have e := FinTM2.outputsInTime_output_unique h h'
  exact List.map_injective_iff.2 M.outputAlphabet.symm.injective e

/-- A time bound may be weakened. -/
theorem OutputsWithin.mono {M : TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {v : List Γ₁} {t t' : ℕ}
    (h : OutputsWithin M w v t) (htt' : t ≤ t') : OutputsWithin M w v t' :=
  FinTM2.nonempty_outputsInTime_mono h htt'

/-- A machine that halts within `t` steps writes at most a constant times `t` letters more than
it was given. -/
theorem OutputsWithin.length_le {M : TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {v : List Γ₁} {t : ℕ}
    (h : OutputsWithin M w v t) : v.length ≤ w.length + TM2.opsBound M.tm * t := by
  obtain ⟨h⟩ := h
  simpa using TM2.length_output_le M.tm h

/-- A machine that halts within `t` steps has consumed its input: the input is at most a
constant times `t` letters longer than the output. -/
theorem OutputsWithin.length_input_le {M : TM2ComputableAux Γ₀ Γ₁} {w : List Γ₀} {v : List Γ₁}
    {t : ℕ} (h : OutputsWithin M w v t) : w.length ≤ v.length + TM2.opsBound M.tm * t := by
  obtain ⟨h⟩ := h
  simpa using TM2.length_input_le M.tm h

/-- Value: the machine that erases its input and writes `[true, false]`, started on a word of
three letters, halts with output `[true, false]` within four steps. -/
theorem outputsWithin_constAux_value :
    OutputsWithin (FinTM2.constAux Bool [true, false]) [false, true, true] [true, false] 4 :=
  FinTM2.constAux_outputsInTime [true, false] [false, true, true]

/-- Value: the same machine never outputs the mirrored word `[false, true]`. -/
theorem not_outputsWithin_constAux_reverse (t : ℕ) :
    ¬ OutputsWithin (FinTM2.constAux Bool [true, false]) [false, true, true] [false, true] t :=
  fun h => by
    have := h.output_unique outputsWithin_constAux_value
    simp at this

/-- Value: three steps are not enough for that machine to erase three letters and write. -/
theorem not_outputsWithin_constAux_three :
    ¬ OutputsWithin (FinTM2.constAux Bool [true, false]) [false, true, true] [true, false] 3 := by
  rintro ⟨h⟩
  have e : StateTransition.StepsTo (FinTM2.constAux Bool [true, false]).tm.step h.steps
      (initList _ [false, true, true]) (haltList _ [true, false]) := h.evals_in_steps
  have e' := FinTM2.constComputer_stepsTo (αΓ := Bool) [true, false] [false, true, true]
  have := (e.halt_unique (FinTM2.step_haltList _ _) e' (FinTM2.step_haltList _ _)).1
  have := h.steps_le_m
  simp at *
  omega

end Machines

section InFP

variable {α β Γ₀ Γ₁ : Type}

/-- `InFP` is Mathlib's polynomial-time computability, for injective codes. -/
theorem inFP_iff_nonempty_computableInPolyTime (enc : α → List Γ₀) (out : β → List Γ₁)
    (f : α → β) :
    InFP enc out f ↔ Function.Injective enc ∧ Function.Injective out ∧
      Nonempty (TM2ComputableInPolyTime enc out f) := by
  constructor
  · rintro ⟨henc, hout, M, p, h⟩
    exact ⟨henc, hout, ⟨⟨M, p, fun a => Classical.choice (h a)⟩⟩⟩
  · rintro ⟨henc, hout, ⟨h⟩⟩
    exact ⟨henc, hout, h.toTM2ComputableAux, h.time, fun a => ⟨h.outputsFun a⟩⟩

/-- Property: the code of the instances of a function problem in FP is injective. -/
theorem InFP.injective_enc {enc : α → List Γ₀} {out : β → List Γ₁} {f : α → β}
    (h : InFP enc out f) : Function.Injective enc :=
  h.1

/-- Property: the code of the values of a function problem in FP is injective. -/
theorem InFP.injective_out {enc : α → List Γ₀} {out : β → List Γ₁} {f : α → β}
    (h : InFP enc out f) : Function.Injective out :=
  h.2.1

/-- Property: for a function problem in FP the word on the output stack determines the answer:
the machine of the problem outputs on the code of `a` the code of no other value than `f a`. -/
theorem InFP.exists_outputsWithin_iff {enc : α → List Γ₀} {out : β → List Γ₁} {f : α → β}
    (h : InFP enc out f) :
    ∃ (M : TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
      ∀ a b, OutputsWithin M (enc a) (out b) (p.eval (enc a).length) ↔ b = f a := by
  obtain ⟨-, hout, M, p, h⟩ := h
  exact ⟨M, p, fun a b => ⟨fun hb => hout (hb.output_unique (h a)), fun hb => hb ▸ h a⟩⟩

/-- Example: the identity is in FP for every injective code over a finite alphabet. -/
theorem inFP_id [Fintype Γ₀] (enc : α → List Γ₀) (henc : Function.Injective enc) :
    InFP enc enc id := by
  refine ⟨henc, henc, (idComputableInPolyTime enc).toTM2ComputableAux, 1, fun a => ?_⟩
  exact FinTM2.nonempty_outputsInTime_mono ⟨(idComputableInPolyTime enc).outputsFun a⟩
    (by simp [idComputableInPolyTime])

/-- Example: every constant function is in FP, for injective codes; the machine erases the code
and writes the value, in `n + 1` steps on a code of length `n`. -/
theorem inFP_const [Fintype Γ₀] (enc : α → List Γ₀) (out : β → List Γ₁)
    (henc : Function.Injective enc) (hout : Function.Injective out) (b : β) :
    InFP enc out fun _ => b := by
  refine ⟨henc, hout, FinTM2.constAux Γ₀ (out b), Polynomial.X + 1, fun a => ?_⟩
  exact OutputsWithin.mono (FinTM2.constAux_outputsInTime (out b) (enc a)) (by simp)

/-- Example: the mirror image of a word is computed in linear time: the machine moves the
letters one by one from its input stack to its output stack. -/
theorem inFP_reverse [Fintype Γ₀] [Inhabited Γ₀] :
    InFP (fun w : List Γ₀ => w) (fun w : List Γ₀ => w) List.reverse := by
  refine ⟨Function.injective_id, Function.injective_id, FinTM2.reverseAux default,
    Polynomial.X + 1, fun w => ?_⟩
  exact OutputsWithin.mono (FinTM2.reverseAux_outputsInTime default w) (by simp)

/-- Example: the successor of a natural number, on binary numerals (Mathlib's
`Computability.encodeNat`, least significant bit first), is in FP: the machine turns the leading
ones into zeros and the first zero, or the end of the numeral, into a one. -/
theorem inFP_succ : InFP Computability.encodeNat Computability.encodeNat fun n => n + 1 := by
  refine ⟨Computability.encodingNatBool.encode_injective,
    Computability.encodingNatBool.encode_injective, FinTM2.succAux, 2 * Polynomial.X + 2,
    fun n => ?_⟩
  have h := FinTM2.succAux_outputsInTime (Computability.encodeNat n)
  rw [Computability.encodeNat_eq_bits, ← FinTM2.bits_succ, ← Computability.encodeNat_eq_bits,
    ← Computability.encodeNat_eq_bits] at h
  exact OutputsWithin.mono h (by simp)

/-- Example: multiplication of two natural numbers written in binary (Mathlib's pair code of
two binary numerals: the digits of the first number, then those of the second, told apart by a
mark) is in FP, by the school method: for each digit of the second factor the first factor is
added to a running sum, in a number of steps quadratic in the number of digits. -/
theorem inFP_mul :
    InFP (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode
      Computability.encodeNat fun p : ℕ × ℕ => p.1 * p.2 := by
  refine ⟨Computability.Encoding.encode_injective _,
    Computability.encodingNatBool.encode_injective, FinTM2.binMulAux,
    (2 * Polynomial.X + 3) ^ 2, fun p => ?_⟩
  have h := FinTM2.binMulAux_outputsInTime (Nat.bits p.1) (Nat.bits p.2)
  rw [TM2.bitsVal_bits, TM2.bitsVal_bits, ← Computability.encodeNat_eq_bits,
    ← Computability.encodeNat_eq_bits, ← Computability.encodeNat_eq_bits] at h
  refine OutputsWithin.mono h ?_
  simp [Computability.encodingProd, Computability.encodingNatBool]

/-- Property: the values of a function in FP are polynomially long: the code of `f a` is at most
a polynomial in the length of the code of `a`. -/
theorem InFP.exists_length_out_le {enc : α → List Γ₀} {out : β → List Γ₁} {f : α → β}
    (h : InFP enc out f) :
    ∃ q : Polynomial ℕ, ∀ a, (out (f a)).length ≤ q.eval (enc a).length := by
  obtain ⟨-, -, M, p, h⟩ := h
  exact ⟨Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * p,
    fun a => by simpa using (h a).length_le⟩

/-- Property: FP is closed under composition: the machine of `g` is run on the output of the
machine of `f`, whose length is polynomial in the length of the code of the instance. -/
theorem InFP.comp {γ Γ₂ : Type} {enc : α → List Γ₀} {mid : β → List Γ₁} {out : γ → List Γ₂}
    {f : α → β} {g : β → γ} (hf : InFP enc mid f) (hg : InFP mid out g) :
    InFP enc out (g ∘ f) := by
  obtain ⟨q, hq⟩ := hf.exists_length_out_le
  obtain ⟨henc, -, M₁, p₁, h₁⟩ := hf
  obtain ⟨-, hout, M₂, p₂, h₂⟩ := hg
  refine ⟨henc, hout, M₁.seq M₂, p₁ + 2 * q + 2 + p₂.comp q, fun a => ?_⟩
  refine FinTM2.nonempty_outputsInTime_mono (M₁.seq_outputsInTime M₂ (h₁ a) (h₂ (f a))) ?_
  have h := p₂.eval_le_eval_comp_nat q (hq a)
  have h' := hq a
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

/-- Property: the running time is polynomial in every measure of the instances that bounds the
length of the code polynomially, such as the number of crossings and components of a link
diagram, or the number of tetrahedra of a triangulation. -/
theorem InFP.exists_outputsWithin_of_length_le {enc : α → List Γ₀} {out : β → List Γ₁}
    {f : α → β} (h : InFP enc out f) {size : α → ℕ} (q : Polynomial ℕ)
    (hq : ∀ a, (enc a).length ≤ q.eval (size a)) :
    ∃ (M : TM2ComputableAux Γ₀ Γ₁) (p : Polynomial ℕ),
      ∀ a, OutputsWithin M (enc a) (out (f a)) (p.eval (size a)) := by
  obtain ⟨-, -, M, p, h⟩ := h
  exact ⟨M, p.comp q, fun a => (h a).mono (p.eval_le_eval_comp_nat q (hq a))⟩

/-- Property: conversely, for injective codes, a machine whose running time is polynomial in a
measure that the length of the code bounds polynomially puts the function in FP. -/
theorem inFP_of_outputsWithin_of_le_length {enc : α → List Γ₀} {out : β → List Γ₁} {f : α → β}
    (henc : Function.Injective enc) (hout : Function.Injective out)
    {size : α → ℕ} (M : TM2ComputableAux Γ₀ Γ₁) (p q : Polynomial ℕ)
    (hq : ∀ a, size a ≤ q.eval (enc a).length)
    (h : ∀ a, OutputsWithin M (enc a) (out (f a)) (p.eval (size a))) : InFP enc out f :=
  ⟨henc, hout, M, p.comp q, fun a => (h a).mono (p.eval_le_eval_comp_nat q (hq a))⟩

/-- Non-example: writing `2 ^ n` letters on an input of `n` letters is not in FP. -/
theorem not_inFP_replicate_two_pow :
    ¬ InFP (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun w => List.replicate (2 ^ w.length) true) := by
  intro h
  obtain ⟨q, hq⟩ := h.exists_length_out_le
  obtain ⟨n, hn⟩ := q.exists_eval_lt_two_pow
  have := hq (List.replicate n true)
  simp at this hn
  omega

/-- Non-example: the size of a number is the length of its numeral. Writing a number in unary is
the identity, hence in FP, when the number is given in unary, and is not in FP when the number is
given in binary: the value of `2 ^ k` has `2 ^ k` letters and its code has `k + 1`. -/
theorem not_inFP_unary_of_binary :
    ¬ InFP Computability.encodeNat (fun n : ℕ => List.replicate n true) id := by
  intro h
  obtain ⟨q, hq⟩ := h.exists_length_out_le
  obtain ⟨k, hk⟩ := (q.comp (Polynomial.X + 1)).exists_eval_lt_two_pow
  have := hq (2 ^ k)
  rw [Computability.encodeNat_eq_bits, Nat.size_eq_bits_len, Nat.size_pow] at this
  simp at this hk
  omega

/-- Non-example: an answer code that writes every value by the same word is no code: with it no
function with two possible values is in FP, although a machine that erases its input outputs
that word for every function. -/
theorem not_inFP_of_const_out (f : List Bool → Bool) :
    ¬ InFP (id : List Bool → List Bool) (fun _ : Bool => ([] : List Bool)) f := by
  intro h
  have := h.injective_out (a₁ := true) (a₂ := false) rfl
  simp at this

/-- Non-example: an instance code that writes every instance by the same word is no code: with
it not even a constant function is in FP. -/
theorem not_inFP_const_of_forgetful_code :
    ¬ InFP (fun _ : Bool => ([] : List Bool)) (fun b : Bool => [b]) (fun _ => true) := by
  intro h
  have := h.injective_enc (a₁ := true) (a₂ := false) rfl
  simp at this

end InFP

end Complexity
