import Canon.Lemmas.Complexity.OracleRun
import Canon.Lemmas.TM2.BinaryMul
import Mathlib.SetTheory.Cardinal.Finite

/-!
# An oracle machine that checks a factorisation by one multiplication

`Complexity.factorMachine` is an oracle machine with seven stacks. Its input is a word `x` of
bits marked `Sum.inl`, followed by a word `y` of bits marked `Sum.inr`. It keeps `x`, writes the
letters of `y` at the even places, marked `Sum.inl`, followed by the letters of `y` at the odd
places, marked `Sum.inr`, on its query stack, consults the oracle once, and compares the answer,
letter by letter, with the mirror image of `x`. It outputs one bit, `true` when the two words
agree, after `x.length + 2 * y.length + max w.length x.length + 7` steps, `w` the answer of the
oracle (`Complexity.factorMachine_stepsTo`, a run of `Complexity.strictOracleStep`: the machine
asks one word and the oracle answers it).

With an oracle for the multiplication of two numbers given by their binary digits, lowest
first, the machine decides whether the two numbers interleaved in `y` multiply to the number
whose binary numeral, highest digit first, is `x`.
-/

namespace Complexity

open Turing StateTransition

section Interleave

variable {α : Type*}

/-- The letters of a word at the even places, counted from `0`. -/
def evens : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

/-- The letters of a word at the odd places, counted from `0`. -/
def odds : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: odds l

/-- The word with the letters of `u` at the even places and those of `v` at the odd places, as
far as both words go. -/
def interleave : List α → List α → List α
  | a :: u, b :: v => a :: b :: interleave u v
  | _, _ => []

/-- The letters at the even and at the odd places together are all the letters. -/
theorem length_evens_add_length_odds : ∀ l : List α, (evens l).length + (odds l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: l => by
    have := length_evens_add_length_odds l
    simp only [evens, odds, List.length_cons]
    omega

/-- A word of length `2 * m` has `m` letters at the even places. -/
theorem length_evens {m : ℕ} : ∀ {l : List α}, l.length = 2 * m → (evens l).length = m := by
  induction m with
  | zero =>
    intro l h
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    rfl
  | succ m ih =>
    intro l h
    match l, h with
    | a :: b :: l, h =>
      have := ih (l := l) (by simp only [List.length_cons] at h; omega)
      simp [evens, this]

/-- A word of length `2 * m` has `m` letters at the odd places. -/
theorem length_odds {m : ℕ} {l : List α} (h : l.length = 2 * m) : (odds l).length = m := by
  have h₁ := length_evens_add_length_odds l
  have h₂ := length_evens h
  omega

/-- A word is determined by its letters at the even places and its letters at the odd places. -/
theorem eq_of_evens_eq_of_odds_eq : ∀ {l l' : List α}, evens l = evens l' → odds l = odds l' →
    l = l'
  | [], [], _, _ => rfl
  | [], [_], h, _ => by simp [evens] at h
  | [], _ :: _ :: _, h, _ => by simp [evens] at h
  | [_], [], h, _ => by simp [evens] at h
  | [a], [b], h, _ => by simpa [evens] using h
  | [_], _ :: _ :: _, _, h => by simp [odds] at h
  | _ :: _ :: _, [], h, _ => by simp [evens] at h
  | _ :: _ :: _, [_], _, h => by simp [odds] at h
  | a :: b :: l, a' :: b' :: l', h₁, h₂ => by
    simp only [evens, odds, List.cons.injEq] at h₁ h₂
    rw [h₁.1, h₂.1, eq_of_evens_eq_of_odds_eq h₁.2 h₂.2]

/-- Interleaving two words of the same length doubles the length. -/
theorem length_interleave : ∀ {u v : List α}, u.length = v.length →
    (interleave u v).length = 2 * u.length
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    have := length_interleave (u := u) (v := v) (by simpa using h)
    simp only [interleave, List.length_cons, this]
    omega

/-- The letters at the even places of two interleaved words of the same length are the first
word. -/
theorem evens_interleave : ∀ {u v : List α}, u.length = v.length → evens (interleave u v) = u
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    simp [interleave, evens, evens_interleave (u := u) (v := v) (by simpa using h)]

/-- The letters at the odd places of two interleaved words of the same length are the second
word. -/
theorem odds_interleave : ∀ {u v : List α}, u.length = v.length → odds (interleave u v) = v
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    simp [interleave, odds, odds_interleave (u := u) (v := v) (by simpa using h)]

end Interleave

section Digits

/-- Two words of binary digits of the same length that denote the same number are equal. -/
theorem eq_of_bitsVal_eq : ∀ {l l' : List Bool}, l.length = l'.length →
    TM2.bitsVal l = TM2.bitsVal l' → l = l'
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hlen, h => by
    simp only [TM2.bitsVal] at h
    have hb : b = b' := by cases b <;> cases b' <;> simp at h ⊢ <;> omega
    subst hb
    rw [eq_of_bitsVal_eq (l := l) (l' := l') (by simpa using hlen) (by omega)]

/-- The words of `2 * m` bits correspond, by the numbers that their letters at the even and at
the odd places denote, to the pairs of numbers below `2 ^ m`: a count of words is a count of
pairs. -/
theorem card_interleaved (m : ℕ) (P : ℕ → ℕ → Prop) :
    Nat.card {y : List Bool //
        y.length = 2 * m ∧ P (TM2.bitsVal (evens y)) (TM2.bitsVal (odds y))} =
      Nat.card {p : ℕ × ℕ // p.1 < 2 ^ m ∧ p.2 < 2 ^ m ∧ P p.1 p.2} := by
  refine Nat.card_congr (Equiv.ofBijective (fun y => ⟨(TM2.bitsVal (evens y.1),
    TM2.bitsVal (odds y.1)), ?_, ?_, y.2.2⟩) ⟨?_, ?_⟩)
  · have h := TM2.bitsVal_lt (evens y.1)
    rwa [length_evens y.2.1] at h
  · have h := TM2.bitsVal_lt (odds y.1)
    rwa [length_odds y.2.1] at h
  · rintro ⟨y, hy, hP⟩ ⟨y', hy', hP'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    refine Subtype.ext (eq_of_evens_eq_of_odds_eq
      (eq_of_bitsVal_eq (by rw [length_evens hy, length_evens hy']) h.1)
      (eq_of_bitsVal_eq (by rw [length_odds hy, length_odds hy']) h.2))
  · rintro ⟨⟨a, b⟩, ha, hb, hP⟩
    have hlen : (TM2.padBits m a).length = (TM2.padBits m b).length := by
      rw [TM2.length_padBits ha, TM2.length_padBits hb]
    refine ⟨⟨interleave (TM2.padBits m a) (TM2.padBits m b), ?_, ?_⟩, ?_⟩
    · rw [length_interleave hlen, TM2.length_padBits ha]
    · rw [evens_interleave hlen, odds_interleave hlen, TM2.bitsVal_padBits, TM2.bitsVal_padBits]
      exact hP
    · refine Subtype.ext ?_
      simp only
      rw [evens_interleave hlen, odds_interleave hlen, TM2.bitsVal_padBits, TM2.bitsVal_padBits]

end Digits

/-- The seven stacks of `factorMachine`: input, output, query, answer, the word `x` mirrored, and
the letters of `y` at the even and at the odd places. -/
inductive FactorStack
  | input | output | query | answer | number | first | second
  deriving DecidableEq

instance : Fintype FactorStack :=
  ⟨{.input, .output, .query, .answer, .number, .first, .second}, fun k => by cases k <;> simp⟩

/-- The eight labels of `factorMachine`. -/
inductive FactorLabel
  | load | readFirst | readSecond | moveSecond | moveFirst | ask | compare | finish
  deriving DecidableEq

instance : Fintype FactorLabel :=
  ⟨{.load, .readFirst, .readSecond, .moveSecond, .moveFirst, .ask, .compare, .finish},
    fun l => by cases l <;> simp⟩

/-- The alphabets of the stacks of `factorMachine`: marked bits on the input and query stacks,
bits elsewhere. -/
def factorAlphabet : FactorStack → Type
  | .input => Bool ⊕ Bool
  | .query => Bool ⊕ Bool
  | _ => Bool

/-- The register of `factorMachine`: the marked letter being moved, a second letter for the
comparison, and the outcome of the comparison so far. -/
abbrev FactorReg : Type := Option (Bool ⊕ Bool) × Option Bool × Bool

/-- The bit of a marked letter in the register; `false` when there is none. -/
def FactorReg.bit (r : FactorReg) : Bool :=
  (r.1.map (Sum.elim id id)).getD false

/-- The machine that checks a factorisation with one query to a multiplication oracle. -/
def factorMachine : FinTM2 where
  K := FactorStack
  k₀ := .input
  k₁ := .output
  Γ := factorAlphabet
  Λ := FactorLabel
  main := .load
  σ := FactorReg
  initialState := (none, none, true)
  Γk₀Fin := (inferInstance : Fintype (Bool ⊕ Bool))
  m := fun l => match l with
    | .load => TM2.Stmt.peek FactorStack.input (fun r o => (o, r.2))
        (TM2.Stmt.branch (fun r => (r.1.map Sum.isLeft).getD false)
          (TM2.Stmt.pop FactorStack.input (fun r _ => r)
            (TM2.Stmt.push FactorStack.number FactorReg.bit
              (TM2.Stmt.goto fun _ => FactorLabel.load)))
          (TM2.Stmt.goto fun _ => FactorLabel.readFirst))
    | .readFirst => TM2.Stmt.pop FactorStack.input (fun r o => (o, r.2))
        (TM2.Stmt.branch (fun r => r.1.isSome)
          (TM2.Stmt.push FactorStack.first FactorReg.bit
            (TM2.Stmt.goto fun _ => FactorLabel.readSecond))
          (TM2.Stmt.goto fun _ => FactorLabel.moveSecond))
    | .readSecond => TM2.Stmt.pop FactorStack.input (fun r o => (o, r.2))
        (TM2.Stmt.branch (fun r => r.1.isSome)
          (TM2.Stmt.push FactorStack.second FactorReg.bit
            (TM2.Stmt.goto fun _ => FactorLabel.readFirst))
          (TM2.Stmt.goto fun _ => FactorLabel.moveSecond))
    | .moveSecond => TM2.Stmt.pop FactorStack.second (fun r o => (o.map Sum.inr, r.2))
        (TM2.Stmt.branch (fun r => r.1.isSome)
          (TM2.Stmt.push FactorStack.query (fun r => r.1.getD (Sum.inr false))
            (TM2.Stmt.goto fun _ => FactorLabel.moveSecond))
          (TM2.Stmt.goto fun _ => FactorLabel.moveFirst))
    | .moveFirst => TM2.Stmt.pop FactorStack.first (fun r o => (o.map Sum.inl, r.2))
        (TM2.Stmt.branch (fun r => r.1.isSome)
          (TM2.Stmt.push FactorStack.query (fun r => r.1.getD (Sum.inl false))
            (TM2.Stmt.goto fun _ => FactorLabel.moveFirst))
          (TM2.Stmt.load (fun _ => (none, none, true))
            (TM2.Stmt.goto fun _ => FactorLabel.ask)))
    | .ask => TM2.Stmt.goto fun _ => FactorLabel.compare
    | .compare => TM2.Stmt.pop FactorStack.answer (fun r o => (o.map Sum.inl, r.2))
        (TM2.Stmt.pop FactorStack.number (fun r o => (r.1, o, r.2.2))
          (TM2.Stmt.branch (fun r => r.1.isSome || r.2.1.isSome)
            (TM2.Stmt.load
              (fun r => (none, none, r.2.2 && decide (r.1.map (Sum.elim id id) = r.2.1)))
              (TM2.Stmt.goto fun _ => FactorLabel.compare))
            (TM2.Stmt.goto fun _ => FactorLabel.finish)))
    | .finish => TM2.Stmt.push FactorStack.output (fun r => r.2.2)
        (TM2.Stmt.load (fun _ => (none, none, true)) TM2.Stmt.halt)

/-- The stacks of `factorMachine` with the given contents. -/
def factorStacks (i : List (Bool ⊕ Bool)) (o : List Bool) (q : List (Bool ⊕ Bool))
    (a n u v : List Bool) : ∀ k : FactorStack, List (factorAlphabet k)
  | .input => i
  | .output => o
  | .query => q
  | .answer => a
  | .number => n
  | .first => u
  | .second => v

/-- The configuration of `factorMachine` at the label `l` with register `r` and the given
stacks. -/
def factorCfg (l : Option FactorLabel) (r : FactorReg) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) : factorMachine.Cfg :=
  ⟨l, r, factorStacks i o q a n u v⟩

/-- The initial configuration of `factorMachine`, stack by stack. -/
theorem factorMachine_initList (w : List (Bool ⊕ Bool)) :
    initList factorMachine w = factorCfg (some .load) (none, none, true) w [] [] [] [] [] [] := by
  unfold initList factorCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `factorMachine`, stack by stack. -/
theorem factorMachine_haltList (s : List Bool) :
    haltList factorMachine s = factorCfg none (none, none, true) [] s [] [] [] [] [] := by
  unfold haltList factorCfg
  congr 1
  funext k
  cases k <;> rfl

variable (O : List (Bool ⊕ Bool) → Option (List Bool))

/-- The step function of `factorMachine` run with the oracle `O`, in the strict form
`Complexity.strictOracleStep`: the only word that the machine asks is answered. -/
noncomputable def factorStep : factorMachine.Cfg → Option factorMachine.Cfg :=
  strictOracleStep factorMachine FactorStack.query FactorStack.answer FactorLabel.ask FactorLabel.compare O

/-- Loading: a letter of the word `x` is moved to the number stack. -/
theorem factorStep_load_inl (r : FactorReg) (b : Bool) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .load) r (Sum.inl b :: i) o q a n u v) =
      some (factorCfg (some .load) (some (Sum.inl b), r.2) i o q a (b :: n) u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.load) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Loading ends at the first letter of the word `y`, which stays on the input stack. -/
theorem factorStep_load_inr (r : FactorReg) (c : Bool) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .load) r (Sum.inr c :: i) o q a n u v) =
      some (factorCfg (some .readFirst) (some (Sum.inr c), r.2) (Sum.inr c :: i) o q a n u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.load) nofun r _).trans (congrArg some ?_)
  rfl

/-- Loading ends when the input is exhausted. -/
theorem factorStep_load_nil (r : FactorReg) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .load) r [] o q a n u v) =
      some (factorCfg (some .readFirst) (none, r.2) [] o q a n u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.load) nofun r _).trans (congrArg some ?_)
  rfl

/-- Reading: a letter at an even place goes to the first stack. -/
theorem factorStep_readFirst_cons (r : FactorReg) (s : Bool ⊕ Bool) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .readFirst) r (s :: i) o q a n u v) =
      some (factorCfg (some .readSecond) (some s, r.2) i o q a n (Sum.elim id id s :: u) v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.readFirst) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reading ends when the input is exhausted at an even place. -/
theorem factorStep_readFirst_nil (r : FactorReg) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .readFirst) r [] o q a n u v) =
      some (factorCfg (some .moveSecond) (none, r.2) [] o q a n u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.readFirst) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reading: a letter at an odd place goes to the second stack. -/
theorem factorStep_readSecond_cons (r : FactorReg) (s : Bool ⊕ Bool) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .readSecond) r (s :: i) o q a n u v) =
      some (factorCfg (some .readFirst) (some s, r.2) i o q a n u (Sum.elim id id s :: v)) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.readSecond) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reading ends when the input is exhausted at an odd place. -/
theorem factorStep_readSecond_nil (r : FactorReg) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .readSecond) r [] o q a n u v) =
      some (factorCfg (some .moveSecond) (none, r.2) [] o q a n u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.readSecond) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Moving: a letter of the second stack goes, marked right, to the query stack. -/
theorem factorStep_moveSecond_cons (r : FactorReg) (c : Bool) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .moveSecond) r i o q a n u (c :: v)) =
      some (factorCfg (some .moveSecond) (some (Sum.inr c), r.2) i o (Sum.inr c :: q) a n u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.moveSecond) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Moving the second stack ends when it is exhausted. -/
theorem factorStep_moveSecond_nil (r : FactorReg) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u : List Bool) :
    factorStep O (factorCfg (some .moveSecond) r i o q a n u []) =
      some (factorCfg (some .moveFirst) (none, r.2) i o q a n u []) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.moveSecond) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Moving: a letter of the first stack goes, marked left, to the query stack. -/
theorem factorStep_moveFirst_cons (r : FactorReg) (c : Bool) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .moveFirst) r i o q a n (c :: u) v) =
      some (factorCfg (some .moveFirst) (some (Sum.inl c), r.2) i o (Sum.inl c :: q) a n u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.moveFirst) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Moving the first stack ends when it is exhausted: the query is ready. -/
theorem factorStep_moveFirst_nil (r : FactorReg) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n v : List Bool) :
    factorStep O (factorCfg (some .moveFirst) r i o q a n [] v) =
      some (factorCfg (some .ask) (none, none, true) i o q a n [] v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.moveFirst) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The query: the oracle's answer to the word on the query stack replaces the answer stack, and
the query stack is emptied; the register is unchanged. -/
theorem factorStep_ask (r : FactorReg) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) {w : List Bool} (hw : O q = some w) :
    factorStep O (factorCfg (some .ask) r i o q a n u v) =
      some (factorCfg (some .compare) r i o [] w n u v) := by
  refine (strictOracleStep_of_answered factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O r _ (u := w) hw).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Comparing: the top letters of the answer and of the number are removed and compared. -/
theorem factorStep_compare_cons_cons (r : FactorReg) (x y : Bool) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .compare) r i o q (x :: a) (y :: n) u v) =
      some (factorCfg (some .compare) (none, none, r.2.2 && decide (some x = some y)) i o q a n
        u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.compare) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Comparing: a letter of the answer beyond the end of the number makes the outcome `false`. -/
theorem factorStep_compare_cons_nil (r : FactorReg) (x : Bool) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a u v : List Bool) :
    factorStep O (factorCfg (some .compare) r i o q (x :: a) [] u v) =
      some (factorCfg (some .compare) (none, none, r.2.2 && decide (some x = none)) i o q a []
        u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.compare) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Comparing: a letter of the number beyond the end of the answer makes the outcome `false`. -/
theorem factorStep_compare_nil_cons (r : FactorReg) (y : Bool) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (n u v : List Bool) :
    factorStep O (factorCfg (some .compare) r i o q [] (y :: n) u v) =
      some (factorCfg (some .compare) (none, none, r.2.2 && decide (none = some y)) i o q [] n
        u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.compare) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Comparing ends when the answer and the number are both exhausted. -/
theorem factorStep_compare_nil_nil (r : FactorReg) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (u v : List Bool) :
    factorStep O (factorCfg (some .compare) r i o q [] [] u v) =
      some (factorCfg (some .finish) (none, none, r.2.2) i o q [] [] u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.compare) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Finishing: the outcome is written on the output stack and the machine halts. -/
theorem factorStep_finish (r : FactorReg) (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    factorStep O (factorCfg (some .finish) r i o q a n u v) =
      some (factorCfg none (none, none, true) i (r.2.2 :: o) q a n u v) := by
  refine (strictOracleStep_of_ne factorMachine FactorStack.query FactorStack.answer
    FactorLabel.ask FactorLabel.compare O
    (l := FactorLabel.finish) nofun r _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : factorMachine.Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The loading loop moves the word `x`, mirrored, to the number stack and stops in front of the
word `y`. -/
theorem factorMachine_stepsTo_load (x y : List Bool) (r : FactorReg) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    StepsTo (factorStep O) (x.length + 1)
      (factorCfg (some .load) r (x.map Sum.inl ++ y.map Sum.inr) o q a n u v)
      (factorCfg (some .readFirst) ((y.map Sum.inr).head?, r.2) (y.map Sum.inr) o q a
        (x.reverse ++ n) u v) := by
  induction x generalizing r n with
  | nil =>
    cases y with
    | nil => exact StepsTo.single (factorStep_load_nil O r o q a n u v)
    | cons c y => exact StepsTo.single (factorStep_load_inr O r c _ o q a n u v)
  | cons b x ih =>
    have h := StepsTo.head (factorStep_load_inl O r b _ o q a n u v) (ih (some (Sum.inl b), r.2)
      (b :: n))
    simpa using h

/-- The reading loop deals the letters of the rest of the input, without their marks, to the
first and the second stack in turn. -/
theorem factorMachine_stepsTo_read : ∀ (w : List (Bool ⊕ Bool)) (r : FactorReg) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (a n u v : List Bool),
    StepsTo (factorStep O) (w.length + 1) (factorCfg (some .readFirst) r w o q a n u v)
      (factorCfg (some .moveSecond) (none, r.2) [] o q a n
        ((evens (w.map (Sum.elim id id))).reverse ++ u)
        ((odds (w.map (Sum.elim id id))).reverse ++ v))
  | [], r, o, q, a, n, u, v => StepsTo.single (factorStep_readFirst_nil O r o q a n u v)
  | [s], r, o, q, a, n, u, v =>
    StepsTo.head (factorStep_readFirst_cons O r s [] o q a n u v)
      (StepsTo.single (factorStep_readSecond_nil O (some s, r.2) o q a n _ v))
  | s :: t :: w, r, o, q, a, n, u, v => by
    have h := StepsTo.head (factorStep_readFirst_cons O r s (t :: w) o q a n u v)
      (StepsTo.head (factorStep_readSecond_cons O (some s, r.2) t w o q a n _ v)
        (factorMachine_stepsTo_read w (some t, r.2) o q a n _ _))
    simpa [evens, odds, Nat.add_comm, Nat.add_left_comm] using h

/-- The first moving loop puts the second stack, mirrored and marked right, on the query
stack. -/
theorem factorMachine_stepsTo_moveSecond (r : FactorReg) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    StepsTo (factorStep O) (v.length + 1) (factorCfg (some .moveSecond) r i o q a n u v)
      (factorCfg (some .moveFirst) (none, r.2) i o ((v.map Sum.inr).reverse ++ q) a n u []) := by
  induction v generalizing r q with
  | nil => exact StepsTo.single (factorStep_moveSecond_nil O r i o q a n u)
  | cons c v ih =>
    have h := StepsTo.head (factorStep_moveSecond_cons O r c i o q a n u v)
      (ih (some (Sum.inr c), r.2) (Sum.inr c :: q))
    simpa using h

/-- The second moving loop puts the first stack, mirrored and marked left, on the query stack. -/
theorem factorMachine_stepsTo_moveFirst (r : FactorReg) (i : List (Bool ⊕ Bool))
    (o : List Bool) (q : List (Bool ⊕ Bool)) (a n u v : List Bool) :
    StepsTo (factorStep O) (u.length + 1) (factorCfg (some .moveFirst) r i o q a n u v)
      (factorCfg (some .ask) (none, none, true) i o ((u.map Sum.inl).reverse ++ q) a n [] v) := by
  induction u generalizing r q with
  | nil => exact StepsTo.single (factorStep_moveFirst_nil O r i o q a n v)
  | cons c u ih =>
    have h := StepsTo.head (factorStep_moveFirst_cons O r c i o q a n u v)
      (ih (some (Sum.inl c), r.2) (Sum.inl c :: q))
    simpa using h

/-- The comparing loop empties the answer and number stacks; its outcome says whether they held
the same word. -/
theorem factorMachine_stepsTo_compare (i : List (Bool ⊕ Bool)) (o : List Bool)
    (q : List (Bool ⊕ Bool)) (u v : List Bool) : ∀ (a n : List Bool) (r : FactorReg),
    StepsTo (factorStep O) (max a.length n.length + 1)
      (factorCfg (some .compare) r i o q a n u v)
      (factorCfg (some .finish) (none, none, r.2.2 && decide (a = n)) i o q [] [] u v)
  | [], [], r => by
    have h := StepsTo.single (factorStep_compare_nil_nil O r i o q u v)
    simpa using h
  | x :: a, [], r => by
    have h := StepsTo.head (factorStep_compare_cons_nil O r x i o q a u v)
      (factorMachine_stepsTo_compare i o q u v a [] _)
    simpa using h
  | [], y :: n, r => by
    have h := StepsTo.head (factorStep_compare_nil_cons O r y i o q n u v)
      (factorMachine_stepsTo_compare i o q u v [] n _)
    simpa using h
  | x :: a, y :: n, r => by
    have h := StepsTo.head (factorStep_compare_cons_cons O r x y i o q a n u v)
      (factorMachine_stepsTo_compare i o q u v a n _)
    simpa [Bool.and_assoc] using h

/-- The run of `factorMachine`: on the word `x` marked left followed by the word `y` marked
right, with an oracle that answers the query made of the letters of `y` at the even places,
marked left, and those at the odd places, marked right, by the word `w`, the machine halts with
the one-letter output that says whether `w` is the mirror image of `x`, after exactly
`x.length + 2 * y.length + max w.length x.length + 7` steps. The run is one of
`Complexity.strictOracleStep`: no query is left unanswered. -/
theorem factorMachine_stepsTo (x y : List Bool) {w : List Bool}
    (hw : O ((evens y).map Sum.inl ++ (odds y).map Sum.inr) = some w) :
    StepsTo (strictOracleStep factorMachine FactorStack.query FactorStack.answer FactorLabel.ask FactorLabel.compare O)
      (x.length + 2 * y.length + max w.length x.length + 7)
      (initList factorMachine (x.map Sum.inl ++ y.map Sum.inr : List (Bool ⊕ Bool)))
      (haltList factorMachine ([decide (w = x.reverse)] : List Bool)) := by
  rw [factorMachine_initList, factorMachine_haltList]
  have ey : (y.map (Sum.inr : Bool → Bool ⊕ Bool)).map (Sum.elim id id) = y := by
    rw [List.map_map]
    exact List.map_id y
  have h₁ := factorMachine_stepsTo_load O x y (none, none, true) [] [] [] [] [] []
  have h₂ := factorMachine_stepsTo_read O (y.map Sum.inr) ((y.map Sum.inr).head?, none, true)
    [] [] [] (x.reverse ++ []) [] []
  rw [ey] at h₂
  have h₃ := factorMachine_stepsTo_moveSecond O (none, none, true) [] [] [] []
    (x.reverse ++ []) ((evens y).reverse ++ []) ((odds y).reverse ++ [])
  have h₄ := factorMachine_stepsTo_moveFirst O (none, none, true) [] []
    ((((odds y).reverse ++ []).map Sum.inr).reverse ++ []) [] (x.reverse ++ [])
    ((evens y).reverse ++ []) []
  have h₅ := StepsTo.single (factorStep_ask O (none, none, true) [] []
    ((((evens y).reverse ++ []).map Sum.inl).reverse ++
      ((((odds y).reverse ++ []).map Sum.inr).reverse ++ [])) [] (x.reverse ++ []) [] []
    (w := w) (by simpa using hw))
  have h₆ := factorMachine_stepsTo_compare O [] [] [] [] [] w (x.reverse ++ []) (none, none, true)
  have h₇ := StepsTo.single (factorStep_finish O (none, none, true && decide (w = x.reverse ++ []))
    [] [] [] [] [] [] [])
  have h := (((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇
  have hy := length_evens_add_length_odds y
  have e : x.length + 1 + ((y.map (Sum.inr : Bool → Bool ⊕ Bool)).length + 1) +
      (((odds y).reverse ++ []).length + 1) + (((evens y).reverse ++ []).length + 1) + 1 +
      (max w.length (x.reverse ++ []).length + 1) + 1 =
      x.length + 2 * y.length + max w.length x.length + 7 := by
    simp only [List.append_nil, List.length_reverse, List.length_map]
    omega
  rw [e] at h
  simp only [List.append_nil, Bool.true_and] at h
  exact h

end Complexity
