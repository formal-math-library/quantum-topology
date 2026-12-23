/-
Stacks on one tape: the input is turned into a stack, and a stack into the output.
-/
import Canon.Lemmas.Checks.OneTape.StacksOnTape

/-!
# The input and the output of the machine with one tape

At first the input stands on the tape, and there is no mark.  The machine walks to the right end of
the input and puts the mark there: now the input is a stack, with its first letter on the top.  At
the end the word on a stack is the output: the machine takes the mark away and walks to the first
letter of the word.

## Main results

* `Checks.OneTape.exists_stepsTo_scan`, `Checks.OneTape.exists_stepsTo_last`: the first phase and
  the last phase.
* `Checks.OneTape.exists_stepsTo_sim`: the machine with one tape computes what the stack machine
  computes, and its time is bounded by `Checks.OneTape.cost`.
-/

namespace Checks.OneTape

open Turing StateTransition

variable {K A Λ σ Γ : Type} [DecidableEq K]

/-- The letter of the tape for a letter on the stack `k`. -/
def letter (k : K) (x : A) : Cell K A :=
  (false, Function.update (fun _ => none) k (some x))

/-- The letters for the stack `k` are distinct. -/
theorem letter_injective (k : K) : Function.Injective (letter k : A → Cell K A) := fun x y h => by
  simpa [letter] using congrFun (congrArg Prod.snd h) k

/-- The letters for the stack `k` are not blank. -/
theorem letter_ne (k : K) (x : A) : letter k x ≠ (default : Cell K A) := fun h => by
  have h₁ : some x = none := by simpa [letter] using congrFun (congrArg Prod.snd h) k
  cases h₁

omit [DecidableEq K] in
/-- The cell at the place `i` of a tape that holds the stacks `S`, but no mark. -/
def plain (S : K → List A) : ℤ → Cell K A
  | .ofNat _ => default
  | .negSucc h => (false, fun k => (S k).reverse[h]?)

/-- The tape `T` holds the stacks `S` without the mark, and the head stands `h` cells to the left of
its place. -/
def PlainAt (S : K → List A) (h : ℕ) (T : Tape (Cell K A)) : Prop :=
  ∀ i : ℤ, T.nth i = plain S (i - h)

section PlainAt

variable {S : K → List A} {h : ℕ} {T : Tape (Cell K A)}

omit [DecidableEq K] in
/-- The head reads the cell at its place. -/
theorem PlainAt.head (hT : PlainAt S h T) : T.head = plain S (-h) := by
  rw [← Tape.nth_zero, hT, zero_sub]

omit [DecidableEq K] in
/-- A step to the left. -/
theorem PlainAt.left (hT : PlainAt S h T) : PlainAt S (h + 1) (T.move .left) := fun i => by
  rw [Tape.move_left_nth, hT, Nat.cast_add_one, sub_sub, add_comm (1 : ℤ)]

omit [DecidableEq K] in
/-- A step to the right. -/
theorem PlainAt.right (hT : PlainAt S (h + 1) T) : PlainAt S h (T.move .right) := fun i => by
  rw [Tape.move_right_nth, hT, Nat.cast_add_one, add_sub_add_right_eq_sub]

omit [DecidableEq K] in
/-- The mark is written. -/
theorem PlainAt.mark (hT : PlainAt S 0 T) : At S 0 (T.write (true, fun _ => none)) := fun i => by
  rw [Tape.write_nth, Nat.cast_zero, sub_zero]
  split_ifs with hi
  · rw [hi]
    rfl
  · rw [hT, Nat.cast_zero, sub_zero]
    obtain (_ | n) | n := i
    · exact absurd rfl hi
    · rfl
    · rfl

omit [DecidableEq K] in
/-- The mark is taken away. -/
theorem At.erase (hT : At S 0 T) : PlainAt S 0 (T.write default) := fun i => by
  rw [Tape.write_nth, Nat.cast_zero, sub_zero]
  split_ifs with hi
  · rw [hi]
    rfl
  · rw [hT, Nat.cast_zero, sub_zero]
    obtain (_ | n) | n := i
    · exact absurd rfl hi
    · rfl
    · rfl

end PlainAt

/-- The stacks of which only `k` is not empty. -/
abbrev only (k : K) (w : List A) : K → List A :=
  Function.update (fun _ => []) k w

/-- The word on the stack `k`. -/
theorem only_self (k : K) (w : List A) : only k w k = w :=
  Function.update_self ..

/-- The words on the other stacks. -/
theorem only_of_ne {k j : K} (w : List A) (h : j ≠ k) : only k w j = [] :=
  Function.update_of_ne h ..

/-- A tape with a word is a tape with one stack, and the head stands at its top. -/
theorem mk₁_nth (k : K) (w : List A) (i : ℤ) :
    (Tape.mk₁ (w.map (letter k))).nth i = plain (only k w) (i - w.length) := by
  have hb : ∀ n, w.length ≤ n → plain (only k w) (Int.negSucc n) = default := fun n hn => by
    refine Prod.ext rfl (funext fun j => ?_)
    change (only k w j).reverse[n]? = none
    by_cases hj : j = k
    · subst hj
      rw [only_self, List.getElem?_eq_none (by simpa using hn)]
    · rw [only_of_ne _ hj]
      rfl
  obtain n | n := i
  · rw [Int.ofNat_eq_natCast]
    rw [show (Tape.mk₁ (w.map (letter k))).nth n = (ListBlank.mk (w.map (letter k))).nth n from
      Tape.mk'_nth_nat .., ListBlank.nth_mk]
    by_cases hn : n < w.length
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hn
      have h₁ : (n - w.length : ℤ) = Int.negSucc d := by
        rw [Int.negSucc_eq]
        omega
      rw [h₁, List.getI_eq_getElem _ (by simpa using hn), List.getElem_map]
      refine Prod.ext rfl (funext fun j => ?_)
      change Function.update (fun _ => none) k (some w[n]) j = (only k w j).reverse[d]?
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self, only_self, List.getElem?_reverse (by omega),
          List.getElem?_eq_getElem (by omega)]
        congr 2
        omega
      · rw [Function.update_of_ne hj, only_of_ne _ hj]
        rfl
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
      have h₁ : (n - w.length : ℤ) = Int.ofNat d := by
        rw [Int.ofNat_eq_natCast]
        omega
      rw [h₁, List.getI_eq_default _ (by simpa using hn)]
      rfl
  · have h₁ : (Int.negSucc n - w.length : ℤ) = Int.negSucc (n + w.length) := by
      rw [Int.negSucc_eq, Int.negSucc_eq]
      push_cast
      ring
    rw [h₁, hb _ (Nat.le_add_left _ _)]
    change (ListBlank.mk []).nth n = _
    rw [ListBlank.nth_mk]
    rfl

section Sim

variable [Inhabited σ] {m : Λ → TM2.Stmt (fun _ : K => A) Λ σ} {main : Λ} {v₀ : σ}

/-- The machine walks to the right end of the input, puts the mark there and begins. -/
theorem exists_stepsTo_scan (k : K) (w : List A) (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ) :
    ∀ {d : ℕ} {T : Tape (Cell K A)}, PlainAt (only k w) d T → d ≤ w.length →
      ∃ T', At (only k w) 0 T' ∧ StepsTo (simStep m main v₀) (d + 1) ⟨(.scan, q, v), T⟩
        ⟨(.exec, m main, v₀), T'⟩
  | 0, T, hT, _ => ⟨_, hT.mark, .single (step_write (by
      have h₁ : T.head = default := hT.head
      simp [sim, h₁]))⟩
  | d + 1, T, hT, hd => by
    obtain ⟨T', hT', hs⟩ := exists_stepsTo_scan k w q v hT.right (by omega)
    refine ⟨T', hT', .head (step_move ?_) hs⟩
    have h₁ : T.head ≠ default := fun h => by
      have h₂ : (only k w k).reverse[d]? = none :=
        congrFun (congrArg Prod.snd (hT.head.symm.trans h)) k
      rw [only_self, List.getElem?_eq_none_iff, List.length_reverse] at h₂
      omega
    simp [sim, h₁]

/-- The machine walks to the first letter of the output and stops. -/
theorem exists_stepsTo_last (k : K) (w : List A) (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ) :
    ∀ {d h : ℕ} {T : Tape (Cell K A)}, PlainAt (only k w) (h + 1) T → h + d = w.length →
      ∃ T', PlainAt (only k w) w.length T' ∧
        StepsTo (simStep m main v₀) (d + 1) ⟨(.last, q, v), T⟩ ⟨(.stop, q, v), T'⟩
  | 0, h, T, hT, hd => by
    obtain rfl : h = w.length := hd
    refine ⟨_, hT.right, .single (step_move ?_)⟩
    have h₁ : T.head = default := hT.head.trans (Prod.ext rfl (funext fun j => by
      change (only k w j).reverse[w.length]? = none
      by_cases hj : j = k
      · subst hj
        rw [only_self, List.getElem?_eq_none (by simp)]
      · rw [only_of_ne _ hj]
        rfl))
    simp [sim, h₁]
  | d + 1, h, T, hT, hd => by
    obtain ⟨T', hT', hs⟩ := exists_stepsTo_last k w q v (d := d) hT.left (by omega)
    refine ⟨T', hT', .head (step_move ?_) hs⟩
    have h₁ : T.head ≠ default := fun h' => by
      have h₂ : (only k w k).reverse[h]? = none :=
        congrFun (congrArg Prod.snd (hT.head.symm.trans h')) k
      rw [only_self, List.getElem?_eq_none_iff, List.length_reverse] at h₂
      omega
    simp [sim, h₁]

omit [Inhabited σ] in
/-- A run lengthens no stack by more letters than it has instructions. -/
theorem length_stepsTo_le {D : ℕ} (hD : ∀ l, depth (m l) ≤ D) (k : K) :
    ∀ {n : ℕ} {c d : TM2.Cfg (fun _ : K => A) Λ σ}, StepsTo (TM2.step m) n c d →
      (d.stk k).length ≤ (c.stk k).length + D * n
  | 0, c, d, h => by
    obtain rfl := stepsTo_zero.1 h
    exact Nat.le_add_right _ _
  | n + 1, ⟨l, v, S⟩, d, h => by
    obtain ⟨c', hc', h'⟩ := stepsTo_succ.1 h
    cases l with
    | none => cases hc'
    | some l =>
      obtain rfl : TM2.stepAux (m l) v S = c' := Option.some.inj hc'
      have h₁ := length_stepsTo_le hD k h'
      have h₂ := length_stepAux_le (m l) v S k
      have h₃ := hD l
      change _ ≤ (S k).length + D * (n + 1)
      rw [mul_add, mul_one]
      omega

/-- A bound on the time that the machine with one tape needs for `t` steps of a program with at most
`D` instructions in a statement, if the input has `a` letters. -/
def cost (D a t : ℕ) : ℕ :=
  a + 1 + t * (D * (2 * (a + D * t) + 4)) + (a + D * t + 3)

/-- **The machine with one tape computes what the stack machine computes.** -/
theorem exists_stepsTo_sim {D n : ℕ} (hD : ∀ l, depth (m l) ≤ D) {k₀ k₁ : K} {w v : List A} {u : σ}
    (h : StepsTo (TM2.step m) n ⟨some main, v₀, only k₀ w⟩ ⟨none, u, only k₁ v⟩) :
    ∃ N ≤ cost D w.length n, ∃ T, (∀ i, T.nth i = (Tape.mk₁ (v.map (letter k₁))).nth i) ∧
      StepsTo (simStep m main v₀) N (TM0.init (w.map (letter k₀))) ⟨(.stop, .halt, u), T⟩ := by
  have hw : ∀ k, (only k₀ w k).length ≤ w.length := fun k => by
    by_cases hk : k = k₀
    · rw [hk, only_self]
    · rw [only_of_ne _ hk]
      exact Nat.zero_le _
  have hv : v.length ≤ w.length + D * n := by
    have h₁ : (only k₁ v k₁).length ≤ (only k₀ w k₁).length + D * n := length_stepsTo_le hD k₁ h
    rw [only_self] at h₁
    exact h₁.trans (Nat.add_le_add_right (hw k₁) _)
  obtain ⟨T₁, hT₁, h₁⟩ := exists_stepsTo_scan (m := m) (main := main) (v₀ := v₀) k₀ w default
    default (fun i => mk₁_nth k₀ w i) le_rfl
  obtain ⟨N, hN, T₂, hT₂, h₂⟩ := exists_stepsTo_run (m := m) (main := main) (v₀ := v₀) hD
    (H := w.length + D * n) hT₁ (fun k => Nat.add_le_add_right (hw k) _) h
  obtain ⟨T₃, hT₃, h₃⟩ := exists_stepsTo_last (m := m) (main := main) (v₀ := v₀) k₁ v .halt u
    hT₂.erase.left (zero_add _)
  refine ⟨_, ?_, T₃, fun i => (hT₃ i).trans (mk₁_nth k₁ v i).symm,
    (h₁.trans h₂).trans (.head (step_write rfl) (.head (step_move rfl) h₃))⟩
  rw [cost]
  omega

end Sim

end Checks.OneTape
