import Canon.Complexity.Decision
import Canon.Lemmas.TM2.Transducer
import Canon.Lemmas.TM2.Verifiers
import Canon.Other.Proofs.Lemmas.Complexity.Program.Decoder

/-!
# Verifiers on stack machines from programs on bits

`Complexity.InNP` asks for one stack machine that reads a marked word, instance followed by
certificate, and that stops within polynomial time whatever the certificate. This file builds such
a machine from a function on bit strings that a program computes at polynomial cost. The machine
replaces every letter of the instance by a fixed block of bits, computes a bound on the length of
the certificate from the number of these bits, reads no more bits of the certificate than the bound
allows, and stops at once when the certificate is longer.

## Main results

* `Complexity.InNP.of_verifier`: a verifier given as a program on pairs of bit strings.
* `Complexity.InNP.of_mem_NP`: a reduction to a language of bit strings in NP.
-/

namespace Complexity.Bridge

open Turing StateTransition Function
open Canon.Complexity (Program pairCode)

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- The alphabets of the verifier: registers of bits and one stack of marked letters. -/
abbrev stackAlphabet (R Γ : Type) : R ⊕ Unit → Type :=
  TM2.sumΓ (fun _ : R => Bool) fun _ : Unit => Γ ⊕ Bool

/-- The state of the verifier: the bit read last by a program and the letter looked at. -/
abbrev State (Γ : Type) : Type := Option Bool × Option (Γ ⊕ Bool)

variable {R Λ Λ' : Type}

/-- A statement of a machine on registers of bits inside the verifier: its labels are renamed by
`lab`, and where it halts the verifier goes on at `ret`, or halts. -/
def embed (lab : Λ → Λ') (ret : Option Λ') :
    TM2.Stmt (fun _ : R => Bool) Λ (Option Bool) → TM2.Stmt (stackAlphabet R Γ) Λ' (State Γ)
  | .push k f q => .push (.inl k) (fun s => f s.1) (embed lab ret q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (embed lab ret q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (embed lab ret q)
  | .load f q => .load (fun s => (f s.1, s.2)) (embed lab ret q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (embed lab ret q₁) (embed lab ret q₂)
  | .goto l => .goto fun s => lab (l s.1)
  | .halt => ret.elim .halt fun r => .goto fun _ => r

/-- A configuration of the embedded machine, read in the verifier. -/
def embedCfg (lab : Λ → Λ') (ret : Option Λ') (t : Option (Γ ⊕ Bool)) (i : List (Γ ⊕ Bool))
    (c : TM2.Cfg (fun _ : R => Bool) Λ (Option Bool)) :
    TM2.Cfg (stackAlphabet R Γ) Λ' (State Γ) :=
  ⟨c.l.elim ret fun l => some (lab l), (c.var, t), TM2.liftStk c.stk fun _ => i⟩

omit [Fintype Γ] [DecidableEq Γ] in
/-- An embedded statement is executed as the statement that is embedded. -/
theorem stepAux_embed [DecidableEq R] (lab : Λ → Λ') (ret : Option Λ')
    (q : TM2.Stmt (fun _ : R => Bool) Λ (Option Bool)) (v : Option Bool) (t : Option (Γ ⊕ Bool))
    (S : R → List Bool) (i : List (Γ ⊕ Bool)) :
    TM2.stepAux (embed lab ret q) (v, t) (TM2.liftStk S fun _ => i) =
      embedCfg lab ret t i (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp [embed, TM2.stepAux, ih]
  | peek k f q ih => simp [embed, TM2.stepAux, ih]
  | pop k f q ih => simp [embed, TM2.stepAux, ih]
  | load a q ih => simp [embed, TM2.stepAux, ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [embed, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => cases ret <;> rfl

omit [Fintype Γ] [DecidableEq Γ] in
/-- A run of an embedded program in a machine that carries its code. -/
theorem stepsTo_embed [DecidableEq R] {p : Program R} {S S' : R → List Bool} {n : ℕ}
    (h : Program.Runs p S S' n) (m : Λ' → TM2.Stmt (stackAlphabet R Γ) Λ' (State Γ))
    (lab : p.Label → Λ') (ret : Option Λ') (hm : ∀ l, m (lab l) = embed lab ret (p.code id none l))
    (t : Option (Γ ⊕ Bool)) (i : List (Γ ⊕ Bool)) :
    ∃ k ≤ n, StepsTo (TM2.step m) k
      ⟨some (lab p.entry), (none, t), TM2.liftStk S fun _ => i⟩
      ⟨ret, (none, t), TM2.liftStk S' fun _ => i⟩ := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, StepsTo.map (embedCfg lab ret t i) (fun a b hab => ?_)
    (Program.eval_code e (p.code id none) id none fun _ => rfl)⟩
  obtain ⟨_ | l, v, T⟩ := a
  · cases hab
  · obtain rfl : TM2.stepAux (p.code id none l) v T = b := Option.some.inj hab
    change some (TM2.stepAux (m (lab l)) (v, t) _) = _
    rw [hm, stepAux_embed]

/-- Replacing the one stack of marked letters. -/
theorem update_unit {β : Type} (i j : β) : update (fun _ : Unit => i) () j = fun _ => j := by
  funext u
  cases u
  simp

section machine

variable (e : Γ → List Bool) (w bd : R) {p₁ p₂ : Program R}

/-- The labels of the verifier: two loops that read, and the code of two programs. -/
abbrev Label (p₁ p₂ : Program R) : Type := Bool ⊕ (p₁.Label ⊕ p₂.Label)

/-- What the verifier does after looking at the next letter in its first loop. -/
def bodyInstance : State Γ → TM2.Stmt (stackAlphabet R Γ) (Label p₁ p₂) (State Γ)
  | (_, some (.inl a)) =>
    .pop (.inr ()) (fun _ _ => (none, none))
      (TM2.Stmt.pushWord (Γ := stackAlphabet R Γ) (.inl w)
        ((e a).flatMap fun b => [true, b]).reverse
        (TM2.Stmt.pushWord (Γ := stackAlphabet R Γ) (.inl bd) (e a)
          (.goto fun _ => .inl false)))
  | _ => .load (fun _ => (none, none))
      (.push (Γ := stackAlphabet R Γ) (.inl w) (fun _ => false)
        (.goto fun _ => .inr (.inl p₁.entry)))

/-- What the verifier does after looking at the next letter in its second loop. -/
def bodyCertificate : State Γ → TM2.Stmt (stackAlphabet R Γ) (Label p₁ p₂) (State Γ)
  | (_, none) => .load (fun _ => (none, none)) (.goto fun _ => .inr (.inr p₂.entry))
  | (_, some (.inl _)) => .load (fun _ => (none, none)) .halt
  | (_, some (.inr b)) =>
    .pop (.inl bd) (fun _ o => (o, none))
      (.branch (fun s => s.1.isSome)
        (.pop (.inr ()) (fun _ _ => (none, none))
          (.push (Γ := stackAlphabet R Γ) (.inl w) (fun _ => b) (.goto fun _ => .inl true)))
        (.load (fun _ => (none, none)) .halt))

/-- The statements of the verifier. -/
noncomputable def verifierCode :
    Label p₁ p₂ → TM2.Stmt (stackAlphabet R Γ) (Label p₁ p₂) (State Γ)
  | .inl false => .peek (.inr ()) (fun _ o => (none, o))
      (TM2.Stmt.switch (bodyInstance e w bd) (Finset.univ : Finset (State Γ)).toList)
  | .inl true => .peek (.inr ()) (fun _ o => (none, o))
      (TM2.Stmt.switch (bodyCertificate w bd) (Finset.univ : Finset (State Γ)).toList)
  | .inr (.inl l) => embed (fun l => .inr (.inl l)) (some (.inl true)) (p₁.code id none l)
  | .inr (.inr l) => embed (fun l => .inr (.inr l)) none (p₂.code id none l)

variable [Finite R]

/-- The verifier, with the register `w` as output. -/
noncomputable def verifier [DecidableEq R] (p₁ p₂ : Program R) :
    TM2ComputableAux (Γ ⊕ Bool) Bool where
  tm :=
    { K := R ⊕ Unit
      kFin := Fintype.ofFinite _
      k₀ := .inr ()
      k₁ := .inl w
      Γ := stackAlphabet R Γ
      Λ := Label p₁ p₂
      main := .inl false
      ΛFin := Fintype.ofFinite _
      σ := State Γ
      initialState := (none, none)
      Γk₀Fin := inferInstanceAs (Fintype (Γ ⊕ Bool))
      m := verifierCode e w bd }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

variable [DecidableEq R]

omit [Finite R] in
/-- The first loop reads one letter of the instance. -/
theorem step_instance (a : Γ) (i : List (Γ ⊕ Bool)) (S : R → List Bool) :
    TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)
        ⟨some (.inl false), (none, none), TM2.liftStk S fun _ => .inl a :: i⟩ =
      some ⟨some (.inl false), (none, none),
        TM2.liftStk (update (update S w (((e a).flatMap fun b => [true, b]).reverse ++ S w)) bd
          (e a ++ update S w (((e a).flatMap fun b => [true, b]).reverse ++ S w) bd))
          fun _ => i⟩ := by
  simp only [TM2.step, verifierCode, TM2.stepAux]
  rw [TM2.stepAux_switch _ (Finset.mem_toList.2 (Finset.mem_univ _))]
  simp [bodyInstance, TM2.stepAux, TM2.stepAux_pushWord, update_unit]

omit [Finite R] in
/-- The first loop ends before the certificate. -/
theorem step_instance_end (y : List Bool) (S : R → List Bool) :
    TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)
        ⟨some (.inl false), (none, none), TM2.liftStk S fun _ => y.map .inr⟩ =
      some ⟨some (.inr (.inl p₁.entry)), (none, none),
        TM2.liftStk (update S w (false :: S w)) fun _ => y.map .inr⟩ := by
  simp only [TM2.step, verifierCode, TM2.stepAux]
  rw [TM2.stepAux_switch _ (Finset.mem_toList.2 (Finset.mem_univ _))]
  cases y <;> simp [bodyInstance, TM2.stepAux]

omit [Finite R] in
/-- The second loop reads one bit of the certificate while the bound allows it. -/
theorem step_certificate (hne : w ≠ bd) (b c : Bool) (B : List Bool) (y : List (Γ ⊕ Bool))
    (S : R → List Bool) (hS : S bd = c :: B) :
    TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)
        ⟨some (.inl true), (none, none), TM2.liftStk S fun _ => .inr b :: y⟩ =
      some ⟨some (.inl true), (none, none),
        TM2.liftStk (update (update S bd B) w (b :: S w)) fun _ => y⟩ := by
  simp only [TM2.step, verifierCode, TM2.stepAux]
  rw [TM2.stepAux_switch _ (Finset.mem_toList.2 (Finset.mem_univ _))]
  simp [bodyCertificate, TM2.stepAux, hS, hne, update_unit]

omit [Finite R] in
/-- The second loop rejects a certificate that is too long. -/
theorem step_tooLong (b : Bool) (y : List (Γ ⊕ Bool)) (S : R → List Bool) (hS : S bd = []) :
    TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)
        ⟨some (.inl true), (none, none), TM2.liftStk S fun _ => .inr b :: y⟩ =
      some ⟨none, (none, none), TM2.liftStk (update S bd []) fun _ => .inr b :: y⟩ := by
  simp only [TM2.step, verifierCode, TM2.stepAux]
  rw [TM2.stepAux_switch _ (Finset.mem_toList.2 (Finset.mem_univ _))]
  simp [bodyCertificate, TM2.stepAux, hS]

omit [Finite R] in
/-- The second loop ends with the certificate. -/
theorem step_certificate_end (S : R → List Bool) :
    TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)
        ⟨some (.inl true), (none, none), TM2.liftStk S fun _ => ([] : List (Γ ⊕ Bool))⟩ =
      some ⟨some (.inr (.inr p₂.entry)), (none, none),
        TM2.liftStk S fun _ => ([] : List (Γ ⊕ Bool))⟩ := by
  simp only [TM2.step, verifierCode, TM2.stepAux]
  rw [TM2.stepAux_switch _ (Finset.mem_toList.2 (Finset.mem_univ _))]
  simp [bodyCertificate, TM2.stepAux]

/-- The registers `w` and `bd` filled as given, all others empty. -/
def fill (W D : List Bool) : R → List Bool :=
  update (update (fun _ => []) bd D) w W

omit [Finite R] in
/-- Filling the register `w` anew. -/
theorem update_fill_left (W W' D : List Bool) :
    update (fill w bd W D) w W' = fill w bd W' D := by
  simp [fill]

omit [Finite R] in
/-- Filling the register `bd` anew. -/
theorem update_fill_right (hne : w ≠ bd) (W D D' : List Bool) :
    update (fill w bd W D) bd D' = fill w bd W D' := by
  unfold fill
  rw [update_comm hne, update_idem]

omit [Finite R] in
/-- The register `w` of a filling. -/
theorem fill_left (W D : List Bool) : fill w bd W D w = W := by
  simp [fill]

omit [Finite R] in
/-- The register `bd` of a filling. -/
theorem fill_right (hne : w ≠ bd) (W D : List Bool) : fill w bd W D bd = D := by
  simp [fill, hne.symm]

omit [Finite R] in
/-- The first loop turns the instance into bits, doubled on `w` and plain, in a changed order, on
`bd`, one step for each letter. -/
theorem stepsTo_instance (hne : w ≠ bd) (y : List (Γ ⊕ Bool)) : ∀ (x : List Γ) (W D : List Bool),
    ∃ D' : List Bool, D'.length = (x.flatMap e).length + D.length ∧
      StepsTo (TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)) x.length
        ⟨some (.inl false), (none, none), TM2.liftStk (fill w bd W D) fun _ => x.map .inl ++ y⟩
        ⟨some (.inl false), (none, none), TM2.liftStk
          (fill w bd (((x.flatMap e).flatMap fun b => [true, b]).reverse ++ W) D') fun _ => y⟩
  | [], W, D => ⟨D, by simp, by simpa using StepsTo.refl _ _⟩
  | a :: x, W, D => by
    obtain ⟨D', hD', h⟩ := stepsTo_instance hne y x
      (((e a).flatMap fun b => [true, b]).reverse ++ W) (e a ++ D)
    refine ⟨D', by simp at hD' ⊢; omega, StepsTo.head (step_instance e w bd a _ _) ?_⟩
    convert h using 3
    · funext r
      by_cases hr : r = bd
      · subst hr; simp [fill, hne.symm]
      · by_cases hr' : r = w
        · subst hr'; simp [fill, hr]
        · simp [fill, hr, hr']
    · rfl
    · rw [List.flatMap_cons, List.flatMap_append, List.reverse_append, List.append_assoc]

omit [Finite R] in
/-- The second loop moves a certificate within the bound, one step for each bit. -/
theorem stepsTo_certificate (hne : w ≠ bd) : ∀ (y W B : List Bool), y.length ≤ B.length →
    StepsTo (TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)) y.length
      ⟨some (.inl true), (none, none),
        TM2.liftStk (fill w bd W B) fun _ => y.map (Sum.inr : Bool → Γ ⊕ Bool)⟩
      ⟨some (.inl true), (none, none),
        TM2.liftStk (fill w bd (y.reverse ++ W) (B.drop y.length)) fun _ => ([] : List (Γ ⊕ Bool))⟩
  | [], W, B, _ => by simpa using StepsTo.refl _ _
  | b :: y, W, [], h => by simp at h
  | b :: y, W, c :: B, h => by
    refine StepsTo.head (step_certificate e w bd hne b c B _ _ (by simp [fill, hne.symm])) ?_
    convert stepsTo_certificate hne y (b :: W) B (by simpa using h) using 3
    · funext r
      by_cases hr : r = bd
      · subst hr; simp [fill, hne.symm]
      · by_cases hr' : r = w
        · subst hr'; simp [fill]
        · simp [fill, hr, hr']
    · simp

omit [Finite R] in
/-- On a certificate beyond the bound the second loop halts, leaving letters unread. -/
theorem stepsTo_tooLong (hne : w ≠ bd) : ∀ (y W B : List Bool), B.length < y.length →
    ∃ (k : ℕ) (T : R → List Bool) (i : List (Γ ⊕ Bool)), k ≤ B.length + 1 ∧ i ≠ [] ∧
      StepsTo (TM2.step (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)) k
        ⟨some (.inl true), (none, none),
          TM2.liftStk (fill w bd W B) fun _ => y.map (Sum.inr : Bool → Γ ⊕ Bool)⟩
        ⟨none, (none, none), TM2.liftStk T fun _ => i⟩
  | [], W, B, h => by simp at h
  | b :: y, W, [], _ =>
    ⟨1, _, _, by simp, List.cons_ne_nil _ _,
      StepsTo.single (step_tooLong e w bd b _ _ (by simp [fill, hne.symm]))⟩
  | b :: y, W, c :: B, h => by
    obtain ⟨k, T, i, hk, hi, hrun⟩ := stepsTo_tooLong hne y (b :: W) B (by simpa using h)
    refine ⟨k + 1, T, i, by simp; omega, hi,
      StepsTo.head (step_certificate e w bd hne b c B _ _ (by simp [fill, hne.symm])) ?_⟩
    convert hrun using 3
    funext r
    by_cases hr : r = bd
    · subst hr; simp [fill, hne.symm]
    · by_cases hr' : r = w
      · subst hr'; simp [fill]
      · simp [fill, hr, hr']

end machine

end Complexity.Bridge

namespace Complexity

open Turing StateTransition Function Bridge
open Canon.Complexity (Program ProgramComputable ProgramComputableOn pairCode Word
  IsPolyTimeFun)

/-- A problem is in NP when a program on pairs of bit strings decides, at polynomial cost, the
certificates whose length is bounded by a polynomial in the number of bits of the instance, each
letter of the instance being written as the block `e` gives. -/
theorem InNP.of_verifier {α Γ : Type} [Fintype Γ] [DecidableEq Γ] {enc : α → List Γ}
    {size : α → ℕ} {Y : Set α} (e : Γ → List Bool)
    (hsize : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hlen : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    (f : List Bool → Bool) (hf : ProgramComputableOn id Computability.encodeBool f)
    (B : Polynomial ℕ)
    (hY : ∀ a, a ∈ Y ↔ ∃ y : List Bool, y.length ≤ B.eval ((enc a).flatMap e).length ∧
      f (pairCode ((enc a).flatMap e) y) = true) :
    InNP enc size Y := by
  classical
  obtain ⟨qs, hqs⟩ := hsize
  obtain ⟨ql, hql⟩ := hlen
  obtain ⟨g, hg, hgf⟩ := hf
  obtain ⟨G, hG, hGf⟩ := ProgramComputableOn.code
    ((ProgramComputableOn.comp (ec := Computability.encodeBool) ⟨g, hg, hgf⟩
      (ProgramComputableOn.reverseBits ProgramComputableOn.id)) :
      ProgramComputableOn (id : List Bool → List Bool) Computability.encodeBool
        fun z => f z.reverse)
  obtain ⟨RV, _, _, pV, rV, cV, hV⟩ := hG
  obtain ⟨gN, hgN, hgN'⟩ := IsPolyTimeFun.evalPoly B (IsPolyTimeFun.length_code
    (IsPolyTimeFun.id (α := Word)))
  obtain ⟨RN, _, _, pN, rN, cN, hN⟩ := hgN
  have hbound : ∀ u, gN u = List.replicate (B.eval u.length) true := fun u =>
    (hgN' ⟨u⟩).trans (Canon.Complexity.code_nat _)
  let R := RN ⊕ RV
  let w : R := .inr rV
  let bd : R := .inl rN
  have hne : w ≠ bd := by simp [w, bd]
  let p₁ : Program R := pN.rename .inl
  let p₂ : Program R := .seq (Program.clear bd) (pV.rename .inr)
  let V := verifier e w bd p₁ p₂
  -- every letter of the instance gives at most `E` bits
  let E : ℕ := Finset.univ.sup fun a : Γ => (e a).length
  have hbits : ∀ x : List Γ, (x.flatMap e).length ≤ E * x.length := by
    intro x
    induction x with
    | nil => simp
    | cons a x ih =>
      have := Finset.le_sup (f := fun a : Γ => (e a).length) (Finset.mem_univ a)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  -- the time, as a polynomial in the length of the instance
  let T : Polynomial ℕ :=
    Polynomial.X + cN.comp (Polynomial.C E * Polynomial.X) +
      4 * B.comp (Polynomial.C E * Polynomial.X) +
      cV.comp (2 * (Polynomial.C E * Polynomial.X) + 1 + B.comp (Polynomial.C E * Polynomial.X)) + 4
  have hrun : ∀ (x : List Γ) (y : List Bool),
      ∃ (k : ℕ) (c : V.tm.Cfg), k ≤ T.eval x.length ∧ c.l = none ∧
        StepsTo V.tm.step k (initList V.tm ((withCertificate x y).map V.inputAlphabet.invFun)) c ∧
        (y.length ≤ B.eval (x.flatMap e).length →
          c = haltList V.tm ([f (pairCode (x.flatMap e) y)].map V.outputAlphabet.invFun)) ∧
        (B.eval (x.flatMap e).length < y.length → c.stk (.inr ()) ≠ []) := by
    intro x y
    set u := x.flatMap e with hu
    have hinit : initList V.tm ((withCertificate x y).map V.inputAlphabet.invFun) =
        (⟨some (.inl false), (none, none),
          TM2.liftStk (fill w bd [] []) fun _ => x.map .inl ++ y.map .inr⟩ :
          TM2.Cfg (stackAlphabet R Γ) (Label p₁ p₂) (State Γ)) := by
      unfold initList
      congr 1
      funext k
      rcases k with r | ⟨⟩
      · simp [V, verifier, fill]
      · simp [V, verifier, withCertificate]
        rfl
    obtain ⟨D, hD, h₁⟩ := stepsTo_instance (p₁ := p₁) (p₂ := p₂) e w bd hne (y.map .inr) x [] []
    have h₂ := step_instance_end (p₁ := p₁) (p₂ := p₂) e w bd y
      (fill w bd ((u.flatMap fun b => [true, b]).reverse ++ []) D)
    set W := false :: (u.flatMap fun b => [true, b]).reverse with hW
    have hfill : update (fill w bd ((u.flatMap fun b => [true, b]).reverse ++ []) D) w
        (false :: fill w bd ((u.flatMap fun b => [true, b]).reverse ++ []) D w) =
          fill w bd W D := by
      rw [update_fill_left, fill_left, List.append_nil]
    rw [hfill] at h₂
    have hlenD : D.length = u.length := by
      simpa only [List.length_nil, Nat.add_zero, ← hu] using hD
    set N := List.replicate (B.eval u.length) true with hN'
    have h₃ := (hN D).call (ρ := (Sum.inl : RN → R)) Sum.inl_injective
      (T := fill w bd W D) (by simp [fill, bd, w]) fun a ha => by simp [fill, bd, w, ha]
    rw [hbound, hlenD, ← hN', show update (fill w bd W D) (Sum.inl rN : R) N = fill w bd W N from
      update_fill_right w bd hne W D N] at h₃
    obtain ⟨k₃, hk₃, h₃'⟩ := stepsTo_embed h₃ (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)
      (fun l => Sum.inr (Sum.inl l)) (some (Sum.inl true)) (fun _ => rfl) none (y.map Sum.inr)
    have hu' : u.length ≤ E * x.length := hbits x
    have hB : B.eval u.length ≤ B.eval (E * x.length) :=
      Canon.Complexity.monotone_eval_nat B hu'
    have hcN : cN.eval u.length ≤ cN.eval (E * x.length) :=
      Canon.Complexity.monotone_eval_nat cN hu'
    have h123 := (h₁.trans (StepsTo.single h₂)).trans h₃'
    rw [← hinit] at h123
    by_cases hy : y.length ≤ B.eval u.length
    · have h₄ := stepsTo_certificate (p₁ := p₁) (p₂ := p₂) e w bd hne y W N
        (by simpa [hN'] using hy)
      have h₅ := StepsTo.single (step_certificate_end (p₁ := p₁) (p₂ := p₂) e w bd
        (fill w bd (y.reverse ++ W) (N.drop y.length)))
      have h₆ := Program.runs_clear bd (fill w bd (y.reverse ++ W) (N.drop y.length))
      have hclear : update (fill w bd (y.reverse ++ W) (N.drop y.length)) bd [] =
          fill w bd (y.reverse ++ W) [] := update_fill_right w bd hne _ _ _
      rw [hclear] at h₆
      have hz : (y.reverse ++ W).reverse = pairCode u y := by simp [hW, pairCode]
      have h₇ := (hV (y.reverse ++ W)).call (ρ := (Sum.inr : RV → R)) Sum.inr_injective
        (T := fill w bd (y.reverse ++ W) []) (by simp [fill, w]) fun a ha => by
          simp [fill, w, bd, ha]
      have hval : G (y.reverse ++ W) = [f (pairCode u y)] := by
        have := hGf (y.reverse ++ W)
        simpa [Computability.encodeBool, hz] using this
      rw [hval, show update (fill w bd (y.reverse ++ W) []) (Sum.inr rV : R)
          [f (pairCode u y)] = fill w bd [f (pairCode u y)] [] from
        update_fill_left w bd _ _ _] at h₇
      obtain ⟨k₆, hk₆, h₆'⟩ := stepsTo_embed (h₆.seq h₇)
        (verifierCode (p₁ := p₁) (p₂ := p₂) e w bd)
        (fun l => Sum.inr (Sum.inr l)) none (fun _ => rfl) none []
      refine ⟨_, _, ?_, rfl, ((h123.trans h₄).trans h₅).trans h₆', fun _ => ?_,
        fun h => absurd hy (by omega)⟩
      · have hcV : cV.eval (y.reverse ++ W).length ≤
            cV.eval (2 * (E * x.length) + 1 + B.eval (E * x.length)) := by
          refine Canon.Complexity.monotone_eval_nat cV ?_
          have := Canon.Complexity.length_pairCode u y
          rw [← hz, List.length_reverse] at this
          omega
        have hdrop : (fill w bd (y.reverse ++ W) (N.drop y.length) bd).length ≤
            B.eval u.length := by
          simp [fill, hne.symm, hN']
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one] at *
        omega
      · unfold haltList
        congr 1
        funext k
        rcases k with r | ⟨⟩
        · simp [V, verifier, fill]
          by_cases hr : r = w
          · subst hr; simp; rfl
          · simp [hr]
        · simp [V, verifier]
    · obtain ⟨k, T', i, hk, hi, h₄⟩ := stepsTo_tooLong (p₁ := p₁) (p₂ := p₂) e w bd hne y W N
        (by simp [hN']; omega)
      refine ⟨_, _, ?_, rfl, h123.trans h₄, fun h => absurd h hy, fun _ => hi⟩
      simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
        hN', List.length_replicate] at *
      omega
  refine ⟨⟨qs, hqs⟩, ⟨ql, hql⟩, V, T.comp ql, fun a => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨k, c', hk, hl, hsteps, -⟩ := hrun (enc a) c
    exact ⟨k, hk.trans (Polynomial.eval_le_eval_comp_nat T ql (hql a)), c', hl, hsteps⟩
  · rw [hY]
    constructor
    · rintro ⟨y, hy, hfy⟩
      obtain ⟨k, c', hk, -, hsteps, hc, -⟩ := hrun (enc a) y
      rw [hc hy, hfy] at hsteps
      exact ⟨y, ⟨⟨⟨k, hsteps⟩, hk.trans (Polynomial.eval_le_eval_comp_nat T ql (hql a))⟩⟩⟩
    · rintro ⟨y, ⟨⟨⟨k', hk'⟩, -⟩⟩⟩
      obtain ⟨k, c', -, hl, hsteps, hc, hlong⟩ := hrun (enc a) y
      have heq := (StepsTo.halt_unique hsteps (TM2.step_eq_none_of_label _ _ hl) hk'
        (TM2.step_eq_none_of_label _ _ rfl)).2
      refine ⟨y, Nat.le_of_not_lt fun h => hlong h ?_, ?_⟩
      · rw [heq]; simp [V, verifier, haltList]
      · have hy : y.length ≤ B.eval ((enc a).flatMap e).length := Nat.le_of_not_lt fun h =>
          hlong h (by rw [heq]; simp [V, verifier, haltList])
        rw [hc hy] at heq
        have := congrArg (fun c => (c.stk V.tm.k₁)) heq
        simpa only [FinTM2.haltList_stk_k₁, List.map_cons, List.map_nil, List.cons.injEq,
          and_true, Equiv.invFun_as_coe, EmbeddingLike.apply_eq_iff_eq] using this

/-- A problem is in NP when a function that a program computes at polynomial cost sends the bits of
its instances, each letter written as the block `e` gives, into a language of bit strings that is in
NP, the positive instances exactly into the language. -/
theorem InNP.of_mem_NP {α Γ : Type} [Fintype Γ] [DecidableEq Γ] {enc : α → List Γ}
    {size : α → ℕ} {Y : Set α} (e : Γ → List Bool)
    (hsize : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hlen : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    {L : Language Bool} (hL : L ∈ Canon.Complexity.NP)
    (τ : List Bool → List Bool) (hτ : ProgramComputable τ)
    (hY : ∀ a, a ∈ Y ↔ τ ((enc a).flatMap e) ∈ L) :
    InNP enc size Y := by
  obtain ⟨pc, V, ⟨fV, hfV, hV⟩, hLV⟩ := hL
  obtain ⟨c, hc⟩ := hτ.exists_length_le
  obtain ⟨gV, hgV, hgV'⟩ := Canon.Complexity.programComputableOn_iff.2 hfV
  have hlift : IsPolyTimeFun fun v : Word => fV v.bits :=
    IsPolyTimeFun.of_code hgV fun v => hgV' v.bits
  have hfst : IsPolyTimeFun fun v : Word => (⟨τ (Canon.Complexity.pairFst v.bits)⟩ : Word) :=
    IsPolyTimeFun.of_code (hτ.comp Canon.Complexity.programComputable_pairFst) fun _ => rfl
  have hsnd : IsPolyTimeFun fun v : Word => (⟨Canon.Complexity.pairSnd v.bits⟩ : Word) :=
    IsPolyTimeFun.of_code Canon.Complexity.programComputable_pairSnd fun _ => rfl
  have hpair : IsPolyTimeFun fun v : Word =>
      (⟨pairCode (τ (Canon.Complexity.pairFst v.bits)) (Canon.Complexity.pairSnd v.bits)⟩ : Word) :=
    IsPolyTimeFun.comp (g := fun p : Word × Word => (⟨pairCode p.1.bits p.2.bits⟩ : Word))
      (IsPolyTimeFun.of_code ProgramComputable.id fun _ => rfl) (hfst.pair hsnd)
  have hfun := (IsPolyTimeFun.decideLt hsnd.length_code
    (IsPolyTimeFun.evalPoly pc hfst.length_code).succ).and (hlift.comp hpair)
  obtain ⟨g, hg, hg'⟩ := hfun
  refine InNP.of_verifier e hsize hlen
    (fun z => decide ((Canon.Complexity.pairSnd z).length <
      pc.eval (τ (Canon.Complexity.pairFst z)).length + 1) &&
      fV (pairCode (τ (Canon.Complexity.pairFst z)) (Canon.Complexity.pairSnd z)))
    ⟨g, hg, fun z => hg' ⟨z⟩⟩ (pc.comp c) fun a => ?_
  rw [hY, hLV]
  set u := (enc a).flatMap e
  simp only [Canon.Complexity.pairFst_pairCode, Canon.Complexity.pairSnd_pairCode,
    Bool.and_eq_true, decide_eq_true_eq, Nat.lt_add_one_iff]
  constructor
  · rintro ⟨y, hy, hyV⟩
    exact ⟨y, hy.trans (Polynomial.eval_le_eval_comp_nat pc c (hc u)), hy, (hV _).1 hyV⟩
  · rintro ⟨y, -, hy, hyV⟩
    exact ⟨y, hy, (hV _).2 hyV⟩

end Complexity
