import Mathlib.Computability.TuringMachine.Computable

/-!
# Stack machines move a bounded number of letters per step

For a machine `tm : Turing.FinTM2`, every step changes the length of every stack by at most
`Complexity.TM2.opsBound tm`, the largest number of pushes and pops on one branch of one of its
statements. Hence a run of `t` steps that starts on the word `l` and ends with output `l'` has
`l'.length ≤ l.length + opsBound tm * t` and `l.length ≤ l'.length + opsBound tm * t`: in
particular a machine has to consume its whole input, up to the length of the output.
-/

namespace Complexity.TM2

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

/-- The largest number of pushes and pops carried out along one branch of a statement. -/
def stackOps : Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stackOps q + 1
  | .peek _ _ q => stackOps q
  | .pop _ _ q => stackOps q + 1
  | .load _ q => stackOps q
  | .branch _ q₁ q₂ => max (stackOps q₁) (stackOps q₂)
  | .goto _ => 0
  | .halt => 0

/-- Carrying out a statement lengthens no stack by more than `stackOps` letters. -/
theorem length_stepAux_le (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + stackOps q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  | peek k' f q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    exact ih _ _
  | pop k' f q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  | load a q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, stackOps]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [Turing.TM2.stepAux, stackOps]
  | halt => simp [Turing.TM2.stepAux, stackOps]

/-- Carrying out a statement shortens no stack by more than `stackOps` letters. -/
theorem length_le_stepAux (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    (S k).length ≤ ((Turing.TM2.stepAux q v S).stk k).length + stackOps q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    refine le_trans ?_ (Nat.add_le_add_right (ih _ _) 1)
    by_cases h : k = k'
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  | peek k' f q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    exact ih _ _
  | pop k' f q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    refine le_trans ?_ (Nat.add_le_add_right (ih _ _) 1)
    by_cases h : k = k'
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  | load a q ih =>
    simp only [Turing.TM2.stepAux, stackOps]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, stackOps]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [Turing.TM2.stepAux, stackOps]
  | halt => simp [Turing.TM2.stepAux, stackOps]

/-- The largest number of pushes and pops that the machine carries out in one step. -/
def opsBound (tm : Turing.FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stackOps (tm.m l)

/-- The statement of each label carries out at most `opsBound` pushes and pops. -/
theorem stackOps_le_opsBound (tm : Turing.FinTM2) (l : tm.Λ) :
    stackOps (tm.m l) ≤ opsBound tm := by
  let _ := tm.ΛFin
  exact Finset.le_sup (f := fun l : tm.Λ => stackOps (tm.m l)) (Finset.mem_univ l)

/-- One step lengthens no stack by more than `opsBound` letters. -/
theorem length_step_le (tm : Turing.FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c')
    (k : tm.K) : (c'.stk k).length ≤ (c.stk k).length + opsBound tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    obtain rfl : Turing.TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    exact (length_stepAux_le _ _ _ _).trans
      (Nat.add_le_add_left (stackOps_le_opsBound tm l) _)

/-- One step shortens no stack by more than `opsBound` letters. -/
theorem length_le_step (tm : Turing.FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c')
    (k : tm.K) : (c.stk k).length ≤ (c'.stk k).length + opsBound tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    obtain rfl : Turing.TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    exact (length_le_stepAux _ _ _ _).trans
      (Nat.add_le_add_left (stackOps_le_opsBound tm l) _)

/-- After `n` steps every stack is at most `opsBound * n` letters longer, and at most
`opsBound * n` letters shorter, than at the start. -/
theorem length_iterate_step (tm : Turing.FinTM2) (n : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[n] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + opsBound tm * n ∧
      (c.stk k).length ≤ (c'.stk k).length + opsBound tm * n := by
  induction n generalizing c' with
  | zero =>
    obtain rfl : c = c' := Option.some.inj h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip bind tm.step)^[n] (some c) with
    | none => rw [hc] at h; cases h
    | some c₁ =>
      rw [hc] at h
      have h1 : tm.step c₁ = some c' := h
      obtain ⟨ih1, ih2⟩ := ih hc
      have := length_step_le tm h1 k
      have := length_le_step tm h1 k
      refine ⟨?_, ?_⟩ <;> rw [Nat.mul_succ] <;> omega

/-- The length of a stack of the initial configuration on the word `l`. -/
theorem length_initList_stk (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm l).stk k).length = if k = tm.k₀ then l.length else 0 := by
  unfold Turing.initList
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

/-- The length of a stack of the halting configuration with output `l`. -/
theorem length_haltList_stk (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₁)) (k : tm.K) :
    ((Turing.haltList tm l).stk k).length = if k = tm.k₁ then l.length else 0 := by
  unfold Turing.haltList
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

/-- A run of at most `t` steps from the word `l` to the output `l'` writes at most
`opsBound * t` letters more than it was given. -/
theorem length_output_le (tm : Turing.FinTM2) {l : List (tm.Γ tm.k₀)}
    {l' : List (tm.Γ tm.k₁)} {t : ℕ} (h : Turing.TM2OutputsInTime tm l (some l') t) :
    l'.length ≤ l.length + opsBound tm * t := by
  have h1 := (length_iterate_step tm h.steps h.evals_in_steps tm.k₁).1
  rw [length_haltList_stk, length_initList_stk, if_pos rfl] at h1
  have h2 : opsBound tm * h.steps ≤ opsBound tm * t := Nat.mul_le_mul_left _ h.steps_le_m
  split_ifs at h1 <;> omega

/-- A run of at most `t` steps from the word `l` to the output `l'` has consumed the input:
`l` is at most `opsBound * t` letters longer than the output. -/
theorem length_input_le (tm : Turing.FinTM2) {l : List (tm.Γ tm.k₀)}
    {l' : List (tm.Γ tm.k₁)} {t : ℕ} (h : Turing.TM2OutputsInTime tm l (some l') t) :
    l.length ≤ l'.length + opsBound tm * t := by
  have h1 := (length_iterate_step tm h.steps h.evals_in_steps tm.k₀).2
  rw [length_haltList_stk, length_initList_stk, if_pos rfl] at h1
  have h2 : opsBound tm * h.steps ≤ opsBound tm * t := Nat.mul_le_mul_left _ h.steps_le_m
  split_ifs at h1 <;> omega

end Complexity.TM2
