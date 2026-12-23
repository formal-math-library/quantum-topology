import Canon.Computability.Algorithm
import Mathlib.Computability.Halting
import Mathlib.Tactic.Ring

/-!
# Tests for algorithms

* Stein's division algorithm and Euclid's algorithm are algorithms: short lists of instructions
  on states of natural numbers, with loops whose number of rounds depends on the input. Division
  is none once the divisor `0` is admitted, and it does not compute the greatest common divisor.
* A list that goes on for ever on one admissible input is no algorithm, the numbers passed on the
  way do not count, and the list is followed from its first instruction.
* No algorithm decides the halting problem, whatever its instructions and states, the input
  being written computably into the state and the answer read off computably.
-/

namespace Computability.AlgorithmSanity

open StateTransition

variable {ι σ : Type*}

/-- Following the list ends at once where there is no instruction. -/
theorem mem_eval_of_ge (exec : ι → σ × ℕ → σ × ℕ) (P : List ι) (s : σ) {n : ℕ}
    (hn : P.length ≤ n) : (s, n) ∈ eval (followStep exec P) (s, n) :=
  mem_eval.2 ⟨Relation.ReflTransGen.refl, by simp [followStep, List.getElem?_eq_none hn]⟩

/-- An end reached after a further move is reached from the state before it. -/
theorem mem_eval_of_move {exec : ι → σ × ℕ → σ × ℕ} {P : List ι} {x z : σ × ℕ} {a : ι}
    (ha : P[x.2]? = some a) (h : z ∈ eval (followStep exec P) (exec a x)) :
    z ∈ eval (followStep exec P) x :=
  mem_eval.2 ⟨(mem_eval.1 h).1.head (by simp [followStep, ha]), (mem_eval.1 h).2⟩

section Structure

variable [Primcodable ι] [Primcodable σ] {exec : ι → σ × ℕ → σ × ℕ} {P : List ι}
  {valid valid' : Set σ} {task task' : σ → σ → Prop}

/-- An algorithm remains one for fewer inputs and a weaker task. -/
theorem isAlgorithm_mono (h : IsAlgorithm exec P valid task) (hv : valid' ⊆ valid)
    (ht : ∀ s t, task s t → task' s t) : IsAlgorithm exec P valid' task' :=
  ⟨h.1, fun s hs => (h.2 s (hv hs)).imp fun _ hx => ⟨hx.1, ht _ _ hx.2⟩⟩

/-- An algorithm for each of two tasks is one for both at once: the last state is unique. -/
theorem isAlgorithm_and (h : IsAlgorithm exec P valid task) (h' : IsAlgorithm exec P valid task') :
    IsAlgorithm exec P valid fun s t => task s t ∧ task' s t := by
  refine ⟨h.1, fun s hs => ?_⟩
  obtain ⟨x, hx, hT⟩ := h.2 s hs
  obtain ⟨y, hy, hT'⟩ := h'.2 s hs
  obtain rfl := Part.mem_unique hx hy
  exact ⟨x, hx, hT, hT'⟩

/-- The empty list is an algorithm exactly for the tasks that every admissible input performs on
itself. -/
theorem isAlgorithm_nil_iff (hexec : Computable₂ exec) :
    IsAlgorithm exec [] valid task ↔ ∀ s ∈ valid, task s s := by
  refine ⟨fun h s hs => ?_, fun h => ⟨hexec, fun s hs => ⟨(s, 0), mem_eval_of_ge _ _ s le_rfl,
    h s hs⟩⟩⟩
  obtain ⟨x, hx, hT⟩ := h.2 s hs
  obtain rfl := Part.mem_unique hx (mem_eval_of_ge _ _ s le_rfl)
  exact hT

/-- The map from an input to the last state is partial recursive: what an algorithm does can be
computed. -/
theorem partrec_eval (h : IsAlgorithm exec P valid task) :
    Partrec fun s => eval (followStep exec P) (s, 0) := by
  have hstep : Computable (followStep exec P) :=
    Computable.option_map
      (Computable.list_getElem?.comp (Computable.const P) Computable.snd)
      (h.1.comp Computable.snd Computable.fst).to₂
  have hsum : Computable fun x : σ × ℕ => (followStep exec P x).elim (Sum.inl x) Sum.inr := by
    refine (Computable.option_casesOn hstep Computable.sumInl
      (Computable.sumInr.comp Computable.snd).to₂).of_eq fun x => ?_
    cases followStep exec P x <;> rfl
  exact (Partrec.fix hsum.partrec).comp (Computable.pair Computable.id (Computable.const 0))

end Structure

/-- **No algorithm decides the halting problem**: whatever the instructions and the states, if
the program is written computably into the state and the answer is read computably off the last
state, no list of instructions tells whether the program halts on the input `0`. -/
theorem not_isAlgorithm_halting [Primcodable ι] [Primcodable σ] {exec : ι → σ × ℕ → σ × ℕ}
    {P : List ι} {enc : Nat.Partrec.Code → σ} (henc : Computable enc) {dec : σ → Bool}
    (hdec : Computable dec) :
    ¬ IsAlgorithm exec P (Set.range enc)
      fun s t => ∀ c, enc c = s → (dec t = true ↔ (Nat.Partrec.Code.eval c 0).Dom) := by
  intro h
  choose x hx hT using fun c => h.2 (enc c) ⟨c, rfl⟩
  have hp : Partrec fun c => (eval (followStep exec P) (enc c, 0)).map fun y => dec y.1 :=
    ((partrec_eval h).comp henc).map
      (hdec.comp (Computable.fst.comp Computable.snd)).to₂
  have hc : Computable fun c => dec (x c).1 :=
    hp.of_eq fun c => by rw [Part.eq_some_iff.2 (hx c), Part.map_some]; rfl
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.2 ⟨_, hc, ?_⟩)
  exact funext fun c => propext (hT c c rfl).symm

/-- In particular a single instruction that writes down whether the program halts on the input
`0` is no instruction that can be followed. -/
theorem not_isAlgorithm_halting_single :
    ∀ exec : Bool → (Nat.Partrec.Code × Bool) × ℕ → (Nat.Partrec.Code × Bool) × ℕ,
      ¬ IsAlgorithm exec [true] (Set.range fun c => (c, false))
        fun s t => t.2 = true ↔ (Nat.Partrec.Code.eval s.1 0).Dom :=
  fun _ h => not_isAlgorithm_halting (Computable.pair Computable.id (Computable.const false))
    Computable.snd (isAlgorithm_mono h subset_rfl fun _ _ ht c hc => by subst hc; exact ht)

/-! ### Ending and the first instruction -/

/-- Two instructions: `false` is followed for ever, `true` adds one and goes on. -/
def stayOrSucc (a : Bool) (x : ℕ × ℕ) : ℕ × ℕ := bif a then (x.1 + 1, x.2 + 1) else x

theorem computable₂_stayOrSucc : Computable₂ stayOrSucc :=
  Computable.cond Computable.fst
    ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.succ.comp (Computable.snd.comp Computable.snd)))
    Computable.snd

/-- A list that begins with an instruction followed for ever is no algorithm, whatever the task,
even if it goes on with one that would end. -/
theorem not_isAlgorithm_stay (task : ℕ → ℕ → Prop) :
    ¬ IsAlgorithm stayOrSucc [false, true] Set.univ task := by
  intro h
  obtain ⟨x, hx, -⟩ := h.2 0 (Set.mem_univ _)
  obtain ⟨hr, hend⟩ := mem_eval.1 hx
  have : x = (0, 0) := by
    clear hend hx
    induction hr with
    | refl => rfl
    | tail _ hm ih => subst ih; simpa [followStep, stayOrSucc, eq_comm] using hm
  subst this
  simp [followStep] at hend

/-- Adding one is done by one instruction. -/
theorem isAlgorithm_succ :
    IsAlgorithm stayOrSucc [true] Set.univ fun s t => t = s + 1 :=
  ⟨computable₂_stayOrSucc, fun s _ =>
    ⟨(s + 1, 1), mem_eval_of_move (a := true) rfl (mem_eval_of_ge _ _ _ le_rfl), rfl⟩⟩

/-- The states passed on the way do not count: adding one twice does not add one. -/
theorem not_isAlgorithm_succ_succ :
    ¬ IsAlgorithm stayOrSucc [true, true] Set.univ fun s t => t = s + 1 := by
  intro h
  obtain ⟨x, hx, hT⟩ := h.2 0 (Set.mem_univ _)
  have h2 : ((2, 2) : ℕ × ℕ) ∈ eval (followStep stayOrSucc [true, true]) (0, 0) :=
    mem_eval_of_move (a := true) rfl (mem_eval_of_move (a := true) rfl (mem_eval_of_ge _ _ _ le_rfl))
  obtain rfl := Part.mem_unique hx h2
  simp at hT

/-! ### Division with remainder -/

/-- The instructions of division, on states `(r, b, q)`: `0` leaves the list when `r < b` and
goes on otherwise; `1` takes `b` from `r` and adds one to `q`; every other goes back to the
first. -/
def divExec (a : ℕ) (x : (ℕ × ℕ × ℕ) × ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  if a = 0 then (x.1, if x.1.1 < x.1.2.1 then 3 else x.2 + 1)
  else if a = 1 then ((x.1.1 - x.1.2.1, x.1.2.1, x.1.2.2 + 1), x.2 + 1)
  else (x.1, 0)

theorem computable₂_divExec : Computable₂ divExec := by
  have ha : Primrec fun p : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => p.1 := Primrec.fst
  have hs : Primrec fun p : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hn : Primrec fun p : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  have hr := Primrec.fst.comp hs
  have hb := Primrec.fst.comp (Primrec.snd.comp hs)
  have hq := Primrec.snd.comp (Primrec.snd.comp hs)
  exact (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
    (hs.pair (Primrec.ite (Primrec.nat_lt.comp hr hb) (Primrec.const 3) (Primrec.succ.comp hn)))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1))
      (((Primrec.nat_sub.comp hr hb).pair (hb.pair (Primrec.succ.comp hq))).pair
        (Primrec.succ.comp hn))
      (hs.pair (Primrec.const 0)))).to_comp

/-- Stein's division algorithm: from `(a, b, 0)` with `b ≠ 0` it leaves `(r, b, q)` with
`a = b q + r` and `r < b`. -/
theorem isAlgorithm_division :
    IsAlgorithm divExec [0, 1, 2] {s | s.2.1 ≠ 0 ∧ s.2.2 = 0} fun s t =>
      s.1 = s.2.1 * t.2.2 + t.1 ∧ t.1 < s.2.1 := by
  refine ⟨computable₂_divExec, ?_⟩
  have key : ∀ r b q, 0 < b → ∃ x ∈ eval (followStep divExec [0, 1, 2]) ((r, b, q), 0),
      r + b * q = b * x.1.2.2 + x.1.1 ∧ x.1.1 < b := by
    intro r b
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro q hb
      by_cases hr : r < b
      · refine ⟨((r, b, q), 3), mem_eval_of_move (a := 0) rfl ?_, by ring, hr⟩
        simpa [divExec, hr] using mem_eval_of_ge divExec [0, 1, 2] (r, b, q) (n := 3) le_rfl
      · obtain ⟨x, hx, he, hlt⟩ := ih (r - b) (by omega) (q + 1) hb
        refine ⟨x, mem_eval_of_move (a := 0) rfl ?_, ?_, hlt⟩
        · refine mem_eval_of_move (a := 1) (by simp [divExec, hr]) ?_
          refine mem_eval_of_move (a := 2) (by simp [divExec, hr]) ?_
          simpa [divExec, hr] using hx
        · rw [← he, Nat.mul_succ]; omega
  rintro ⟨a, b, q⟩ ⟨hb, hq⟩
  subst hq
  obtain ⟨x, hx, he, hlt⟩ := key a b 0 (Nat.pos_of_ne_zero hb)
  exact ⟨x, hx, by simpa using he, hlt⟩

/-- Once the divisor `0` is admitted, division is no algorithm: it subtracts for ever. -/
theorem not_isAlgorithm_division_univ (task : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop) :
    ¬ IsAlgorithm divExec [0, 1, 2] Set.univ task := by
  intro h
  obtain ⟨x, hx, -⟩ := h.2 (0, 0, 0) (Set.mem_univ _)
  obtain ⟨hr, hend⟩ := mem_eval.1 hx
  have : x.1.2.1 = 0 ∧ x.2 < 3 := by
    clear hend hx
    induction hr with
    | refl => simp
    | @tail y z _ hm ih =>
      obtain ⟨⟨r, b, q⟩, n⟩ := y
      obtain ⟨hb, hn⟩ := ih
      simp only at hb hn
      subst hb
      rcases n with _ | _ | _ | n
      all_goals first
        | omega
        | (simp [followStep, divExec] at hm; subst hm; simp)
  rw [followStep, List.getElem?_eq_getElem (by simpa using this.2)] at hend
  simp at hend

/-! ### The greatest common divisor -/

/-- The instructions of Euclid's algorithm, on pairs `(a, b)`: `0` leaves the list when `b = 0`
and goes on otherwise; `1` replaces `(a, b)` by `(b, a mod b)`; every other goes back to the
first. -/
def gcdExec (a : ℕ) (x : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  if a = 0 then (x.1, if x.1.2 = 0 then 3 else x.2 + 1)
  else if a = 1 then ((x.1.2, x.1.1 % x.1.2), x.2 + 1)
  else (x.1, 0)

theorem computable₂_gcdExec : Computable₂ gcdExec := by
  have ha : Primrec fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.1 := Primrec.fst
  have hs : Primrec fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hn : Primrec fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
    (hs.pair (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hs) (Primrec.const 0))
      (Primrec.const 3) (Primrec.succ.comp hn)))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1))
      (((Primrec.snd.comp hs).pair
        (Primrec.nat_mod.comp (Primrec.fst.comp hs) (Primrec.snd.comp hs))).pair
        (Primrec.succ.comp hn))
      (hs.pair (Primrec.const 0)))).to_comp

/-- Euclid's algorithm leaves the greatest common divisor, on every pair. -/
theorem isAlgorithm_gcd :
    IsAlgorithm gcdExec [0, 1, 2] Set.univ fun s t => t.1 = s.1.gcd s.2 := by
  refine ⟨computable₂_gcdExec, ?_⟩
  have key : ∀ b a, ∃ x ∈ eval (followStep gcdExec [0, 1, 2]) ((a, b), 0), x.1.1 = a.gcd b := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro a
      by_cases hb : b = 0
      · subst hb
        refine ⟨((a, 0), 3), mem_eval_of_move (a := 0) rfl ?_, (Nat.gcd_zero_right a).symm⟩
        simpa [gcdExec] using mem_eval_of_ge gcdExec [0, 1, 2] (a, 0) (n := 3) le_rfl
      · obtain ⟨x, hx, he⟩ := ih (a % b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)) b
        refine ⟨x, mem_eval_of_move (a := 0) rfl ?_, ?_⟩
        · refine mem_eval_of_move (a := 1) (by simp [gcdExec, hb]) ?_
          refine mem_eval_of_move (a := 2) (by simp [gcdExec, hb]) ?_
          simpa [gcdExec, hb] using hx
        · rw [he, Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
  exact fun s _ => key s.2 s.1

/-- The book's example: on 2261 and 1275 Euclid's algorithm leaves 17. -/
theorem isAlgorithm_gcd_2261_1275 :
    IsAlgorithm gcdExec [0, 1, 2] {(2261, 1275)} fun _ t => t.1 = 17 := by
  refine ⟨computable₂_gcdExec, ?_⟩
  rintro _ rfl
  obtain ⟨x, hx, he⟩ := isAlgorithm_gcd.2 (2261, 1275) (Set.mem_univ _)
  exact ⟨x, hx, he.trans (by decide)⟩

/-- Division does not compute the greatest common divisor: on 4 and 6 it leaves 4. -/
theorem not_isAlgorithm_division_gcd :
    ¬ IsAlgorithm divExec [0, 1, 2] {(4, 6, 0)} fun s t => t.1 = s.1.gcd s.2.1 := by
  intro h
  obtain ⟨x, hx, he⟩ := h.2 _ rfl
  have h2 : (((4, 6, 0), 3) : (ℕ × ℕ × ℕ) × ℕ) ∈
      eval (followStep divExec [0, 1, 2]) ((4, 6, 0), 0) :=
    mem_eval_of_move (a := 0) rfl (mem_eval_of_ge divExec [0, 1, 2] (4, 6, 0) (n := 3) le_rfl)
  obtain rfl := Part.mem_unique hx h2
  revert he
  decide

end Computability.AlgorithmSanity
