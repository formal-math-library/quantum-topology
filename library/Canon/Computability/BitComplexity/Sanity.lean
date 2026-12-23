import Canon.Computability.BitComplexity

open Asymptotics StateTransition

namespace Turing

open Turing.TM2.Stmt

/-- The one-stack machine that jumps back to its only label forever. -/
def loopTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := goto fun _ => ()

def scanTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := true
  m _ := pop () (fun _ o => !(o.getD true)) (branch id (goto fun _ => ()) halt)

/-- `scanTM` with its input and output alphabets identified with `Bool`. -/
def scanAux : TM2ComputableAux Bool Bool where
  tm := scanTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

/-- The encoding of `n : ℕ` as the word of `n` zeros. -/
def unaryZeros (n : ℕ) : List Bool := List.replicate n false

/-- `loopTM` returns to its initial configuration after every step. -/
theorem loopTM_iterate (w : List (loopTM.Γ loopTM.k₀)) (n : ℕ) :
    (flip bind loopTM.step)^[n] (some (initList loopTM w)) = some (initList loopTM w) :=
  Function.iterate_fixed rfl n

variable {tm : FinTM2} {w : List (tm.Γ tm.k₀)}

/-- A machine that has halted after `n` steps has running time at most `n`. -/
theorem FinTM2.haltingTime_le_of_map {n : ℕ}
    (h : ((flip bind tm.step)^[n] (some (initList tm w))).map TM2.Cfg.l = some none) :
    tm.haltingTime w ≤ n := by
  unfold FinTM2.haltingTime
  rcases hc : (flip bind tm.step)^[n] (some (initList tm w)) with _ | c
  · rw [hc] at h; cases h
  · rw [hc] at h
    exact iInf₂_le n ⟨c, hc, Option.some_injective _ h⟩

/-- A machine still running at its main label at every step before `n` runs at least `n` steps. -/
theorem FinTM2.le_haltingTime_of_map {n : ℕ}
    (h : ∀ m < n, ((flip bind tm.step)^[m] (some (initList tm w))).map TM2.Cfg.l =
      some (some tm.main)) :
    (n : ℕ∞) ≤ tm.haltingTime w := by
  unfold FinTM2.haltingTime
  refine le_iInf₂ fun m ⟨c, hc, hl⟩ => ?_
  by_contra hlt
  have hmn : m < n := by exact_mod_cast not_le.mp hlt
  have := h m hmn
  rw [hc] at this
  exact (Option.some_ne_none _).symm (hl.symm.trans (Option.some_injective _ this))

/-- Every run takes at least one step: the initial configuration is not halted. -/
theorem FinTM2.one_le_haltingTime : 1 ≤ tm.haltingTime w := by
  unfold FinTM2.haltingTime
  refine le_iInf₂ fun m ⟨c, hc, hl⟩ => ?_
  rcases m with _ | m
  · obtain rfl := Option.some_injective _ hc
    exact absurd hl (Option.some_ne_none _)
  · exact_mod_cast Nat.le_add_left 1 m

/-- Agreement with Mathlib's `TM2Outputs`: a run producing an output halts within its steps. -/
theorem FinTM2.haltingTime_le_of_outputs {l' : List (tm.Γ tm.k₁)}
    (h : TM2Outputs tm w (some l')) : tm.haltingTime w ≤ h.steps := by
  unfold FinTM2.haltingTime
  exact iInf₂_le h.steps ⟨haltList tm l', h.evals_in_steps, rfl⟩

/-- The identity machine halts after exactly one step on `[true, false]`. -/
theorem haltingTime_idComputer : (idComputer Bool).haltingTime [true, false] = 1 := by
  unfold FinTM2.haltingTime
  refine le_antisymm ((iInf₂_le 1 ⟨_, rfl, rfl⟩).trans_eq Nat.cast_one)
    (le_iInf₂ fun n ⟨c, hc, hl⟩ => ?_)
  rcases n with _ | n
  · obtain rfl := Option.some_injective _ hc
    exact absurd hl (Option.some_ne_none _)
  · exact_mod_cast Nat.le_add_left 1 n

/-- A machine that never halts has running time `⊤` on every input. -/
theorem haltingTime_loopTM (w : List (loopTM.Γ loopTM.k₀)) : loopTM.haltingTime w = ⊤ := by
  refine eq_top_iff.2 ?_
  unfold FinTM2.haltingTime
  refine le_iInf₂ fun n ⟨c, hc, hl⟩ => ?_
  rw [loopTM_iterate] at hc
  obtain rfl := Option.some_injective _ hc
  exact absurd hl (Option.some_ne_none _)

/-- Agreement with Mathlib's `TM2ComputableInTime`: every time bound of a machine computing `f`
bounds its bit complexity. -/
theorem bitComplexity_le_time {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} (h : TM2ComputableInTime ea eb f) (n : ℕ) :
    h.toTM2ComputableAux.bitComplexity ea n ≤ h.time n := by
  unfold TM2ComputableAux.bitComplexity
  refine iSup₂_le fun a ha => ?_
  subst ha
  exact (FinTM2.haltingTime_le_of_outputs (h.outputsFun a).toEvalsTo).trans
    (by exact_mod_cast (h.outputsFun a).steps_le_m)

/-- The bit complexity of `scanTM` at input length `2` is the worst case `3` (on `[false, false]`),
not the best case `1` (on `[true, _]`). -/
theorem bitComplexity_scanAux_two : scanAux.bitComplexity id 2 = 3 := by
  have key : ∀ w : List Bool, w.length = 2 →
      scanAux.tm.haltingTime (w.map scanAux.inputAlphabet.invFun) ≤ ((3 : ℕ) : ℕ∞) := by
    intro w hw
    match w, hw with
    | [], h => exact absurd h (by simp only [List.length_nil]; omega)
    | [_], h => exact absurd h (by simp only [List.length_cons, List.length_nil]; omega)
    | _ :: _ :: _ :: _, h => exact absurd h (by simp only [List.length_cons]; omega)
    | [false, false], _ => exact FinTM2.haltingTime_le_of_map rfl
    | [false, true], _ =>
      exact (FinTM2.haltingTime_le_of_map (n := 2) rfl).trans (by norm_num)
    | [true, _], _ =>
      exact (FinTM2.haltingTime_le_of_map (n := 1) rfl).trans (by norm_num)
  have low : ((3 : ℕ) : ℕ∞) ≤
      scanAux.tm.haltingTime ([false, false].map scanAux.inputAlphabet.invFun) :=
    FinTM2.le_haltingTime_of_map fun m hm =>
      match m, hm with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | _ + 3, h => absurd h (by omega)
  have h3 : scanAux.bitComplexity id 2 = ((3 : ℕ) : ℕ∞) := by
    unfold TM2ComputableAux.bitComplexity
    exact le_antisymm (iSup₂_le fun w hw => key w hw) (le_iSup₂_of_le [false, false] rfl low)
  simpa using h3

/-- The identity on binary words is computed in time `O(1)`, by Mathlib's `idComputer`. -/
theorem TM2ComputableInTimeO_id :
    TM2ComputableInTimeO (id : List Bool → List Bool) id id (fun _ => 1) := by
  refine ⟨idComputable id, IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)⟩
  have h1 : (idComputable (id : List Bool → List Bool)).toTM2ComputableAux.bitComplexity id n ≤
      ((1 : ℕ) : ℕ∞) := by
    unfold TM2ComputableAux.bitComplexity
    exact iSup₂_le fun w _ => FinTM2.haltingTime_le_of_map rfl
  have h2 : (((idComputable (id : List Bool → List Bool)).toTM2ComputableAux.bitComplexity id
      n).toNat : ℝ) ≤ 1 := by
    exact_mod_cast ENat.toNat_le_of_le_natCast h1
  simpa using h2

/-- Nothing is computed in time `O(0)`: for an encoding with an input of every length, a machine
computing the map halts on each input after at least one and finitely many steps. -/
theorem not_TM2ComputableInTimeO_zero :
    ¬ TM2ComputableInTimeO unaryZeros (fun _ : Unit => ([] : List Bool)) (fun _ : ℕ => ())
      (fun _ => 0) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := Filter.Eventually.exists (isBigO_zero_right_iff.1 hM)
  have hb : M.toTM2ComputableAux.bitComplexity unaryZeros n =
      M.tm.haltingTime ((unaryZeros n).map M.inputAlphabet.invFun) := by
    unfold TM2ComputableAux.bitComplexity
    apply le_antisymm
    · refine iSup₂_le fun a ha => ?_
      have han : a = n := by simpa [unaryZeros] using ha
      subst han
      exact le_rfl
    · exact le_iSup₂_of_le n (by simp [unaryZeros]) le_rfl
  have h1 : 1 ≤ M.tm.haltingTime ((unaryZeros n).map M.inputAlphabet.invFun) :=
    FinTM2.one_le_haltingTime
  have h2 := FinTM2.haltingTime_le_of_outputs (M.outputsFun n)
  simp only [Pi.zero_apply, Nat.cast_eq_zero] at hn
  rw [hb, ENat.toNat_eq_zero] at hn
  rcases hn with h0 | htop
  · rw [h0] at h1
    exact absurd h1 (by norm_num)
  · rw [htop] at h2
    exact absurd h2 (by simp)

end Turing
