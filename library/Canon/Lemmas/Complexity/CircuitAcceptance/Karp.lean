import Canon.Complexity.BQP
import Canon.Lemmas.Complexity.OracleTag
import Canon.Lemmas.Complexity.SeqComp

/-!
# From a many-one reduction to a Turing reduction

A polynomial-time computable map `F` that sends the instances of a search problem `S` to
instances of a search problem `R`, in such a way that solutions exist and can be carried back,
gives a polynomial-time Turing reduction of `S` to `R` restricted to its short answers: the
oracle machine computes `F x`, asks the oracle once, and outputs the answer.

## Main declarations

* `Turing.FinTM2.seqMachine_oracle_stepsTo`: in
  `Turing.FinTM2.seqMachine tm₁ tm₂ tr` the second machine may be an oracle machine; a halting
  run of `tm₁` followed by a halting run of `tm₂` with its oracle is a halting run of the
  combined machine with that oracle.
* `Complexity.CircuitAcceptance.karpMachine`: the machine that runs a given machine and then
  asks the oracle its output (`Complexity.tagMachine` with the empty tag).
* `Complexity.CircuitAcceptance.polyTimeTuringReducibleRel_of_karp`: the Turing reduction.
-/

namespace Turing.FinTM2

open StateTransition TM2 Complexity

section SeqOracle

variable (tm₁ tm₂ : FinTM2) (tr : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀) (kq ka : tm₂.K)
  (qs as : tm₂.Λ) (O : List (tm₂.Γ kq) → Option (List (tm₂.Γ ka)))

/-- The step function of `seqMachine tm₁ tm₂ tr` run with the oracle `O` of its second machine,
whose query stack is `kq` and whose answer stack is `ka`. -/
noncomputable def seqOracleStep :
    (seqMachine tm₁ tm₂ tr).Cfg → Option (seqMachine tm₁ tm₂ tr).Cfg :=
  oracleStep (seqMachine tm₁ tm₂ tr) (.inl kq) (.inl ka) (.inl qs) (.inl as) O

/-- At the labels of the first machine and at the two labels that move its output, the oracle
is not consulted. -/
theorem seqOracleStep_inr (l : tm₁.Λ ⊕ Bool) (v : Seqσ tm₁ tm₂)
    (S : ∀ k, List (seqΓ tm₁ tm₂ k)) :
    seqOracleStep tm₁ tm₂ tr kq ka qs as O ⟨some (.inr l), v, S⟩ =
      (seqMachine tm₁ tm₂ tr).step ⟨some (.inr l), v, S⟩ :=
  oracleStep_of_ne (seqMachine tm₁ tm₂ tr) (.inl kq) (.inl ka) (.inl qs) (.inl as) O
    (l := .inr l) Sum.inr_ne_inl v S

/-- In its first phase `seqMachine`, run with an oracle, steps as the first machine does. -/
theorem seqOracleStep_first {c c' : tm₁.Cfg} (h : tm₁.step c = some c') :
    seqOracleStep tm₁ tm₂ tr kq ka qs as O (seqCfg₁ tm₁ tm₂ tr c) =
      some (seqCfg₁ tm₁ tm₂ tr c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · exact (seqOracleStep_inr tm₁ tm₂ tr kq ka qs as O (.inl l) _ _).trans
      (seqStep_first tm₁ tm₂ tr h)

/-- The first loop, run with an oracle, moves the whole output of the first machine, translated
and mirrored, to the spare stack. -/
theorem seqOracle_unload_stepsTo (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    StepsTo (seqOracleStep tm₁ tm₂ tr kq ka qs as O) ((S₁ tm₁.k₁).length + 1)
      ⟨some (.inr (.inr false)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩
      ⟨some (.inr (.inr true)), (v₂, v₁, none),
        seqStk tm₁ tm₂ S₂ (Function.update S₁ tm₁.k₁ []) (((S₁ tm₁.k₁).map tr).reverse ++ T)⟩ := by
  generalize hx : S₁ tm₁.k₁ = x
  induction x generalizing S₁ r T with
  | nil =>
    exact StepsTo.single ((seqOracleStep_inr tm₁ tm₂ tr kq ka qs as O (.inr false) _ _).trans
      (seqStep_unload_nil tm₁ tm₂ tr v₂ v₁ r S₂ S₁ T hx))
  | cons γ x ih =>
    have h := StepsTo.head ((seqOracleStep_inr tm₁ tm₂ tr kq ka qs as O (.inr false) _ _).trans
        (seqStep_unload_cons tm₁ tm₂ tr v₂ v₁ r S₂ S₁ T hx))
      (ih (some (tr γ)) (Function.update S₁ tm₁.k₁ x) (tr γ :: T) (Function.update_self _ _ _))
    have e₁ : Function.update (Function.update S₁ tm₁.k₁ x) tm₁.k₁ [] =
        Function.update S₁ tm₁.k₁ [] := Function.update_idem _ _ _
    have e₂ : ((γ :: x).map tr).reverse ++ T = (x.map tr).reverse ++ tr γ :: T := by simp
    rw [e₂, ← e₁]
    exact h

/-- The second loop, run with an oracle, moves the spare stack, mirrored, to the input stack of
the second machine and starts it. -/
theorem seqOracle_reload_stepsTo (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    StepsTo (seqOracleStep tm₁ tm₂ tr kq ka qs as O) (T.length + 1)
      ⟨some (.inr (.inr true)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩
      ⟨some (.inl tm₂.main), (v₂, v₁, none),
        seqStk tm₁ tm₂ (Function.update S₂ tm₂.k₀ (T.reverse ++ S₂ tm₂.k₀)) S₁ []⟩ := by
  induction T generalizing S₂ r with
  | nil =>
    have e : Function.update S₂ tm₂.k₀ (([] : List (tm₂.Γ tm₂.k₀)).reverse ++ S₂ tm₂.k₀) = S₂ := by
      simp
    rw [e]
    exact StepsTo.single ((seqOracleStep_inr tm₁ tm₂ tr kq ka qs as O (.inr true) _ _).trans
      (seqStep_reload_nil tm₁ tm₂ tr v₂ v₁ r S₂ S₁))
  | cons γ t ih =>
    have h := StepsTo.head ((seqOracleStep_inr tm₁ tm₂ tr kq ka qs as O (.inr true) _ _).trans
        (seqStep_reload_cons tm₁ tm₂ tr v₂ v₁ r S₂ S₁ t γ))
      (ih (some γ) (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)))
    have e : Function.update (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)) tm₂.k₀
        (t.reverse ++ Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀) tm₂.k₀) =
          Function.update S₂ tm₂.k₀ ((γ :: t).reverse ++ S₂ tm₂.k₀) := by
      simp
    rw [← e]
    exact h

/-- In its last phase `seqMachine`, run with the oracle of its second machine, steps as the
second machine does with that oracle; a query that the oracle does not answer is an ordinary
step of both. -/
theorem seqOracleStep_lift (t : tm₁.σ × Option (tm₂.Γ tm₂.k₀))
    (T : ∀ k, List (TM2.sumΓ tm₁.Γ (fun _ : Unit => tm₂.Γ tm₂.k₀) k)) (c : tm₂.Cfg) :
    seqOracleStep tm₁ tm₂ tr kq ka qs as O (c.lift t T) =
      (oracleStep tm₂ kq ka qs as O c).map (TM2.Cfg.lift t T) := by
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · by_cases hl : l = qs
    · subst hl
      cases hO : O (S kq) with
      | none =>
        rw [oracleStep_of_unanswered tm₂ kq ka l as O v S hO]
        refine (oracleStep_of_unanswered (seqMachine tm₁ tm₂ tr) (.inl kq) (.inl ka)
          (.inl l) (.inl as) O _ _ hO).trans (congrArg some ?_)
        exact TM2.stepAux_lift _ _ _ _ _
      | some u =>
        rw [oracleStep_of_answered tm₂ kq ka l as O v S hO]
        refine (oracleStep_of_answered (seqMachine tm₁ tm₂ tr) (.inl kq) (.inl ka)
          (.inl l) (.inl as) O _ _ (u := u) hO).trans (congrArg some ?_)
        have e : Function.update (Function.update (TM2.liftStk S T) (.inl kq) []) (.inl ka) u =
            TM2.liftStk (Function.update (Function.update S kq []) ka u) T := by
          rw [TM2.update_liftStk_inl, TM2.update_liftStk_inl]
        exact congrArg (fun R => (⟨some (.inl as), (v, t), R⟩ : (seqMachine tm₁ tm₂ tr).Cfg)) e
    · rw [oracleStep_of_ne tm₂ kq ka qs as O hl v S]
      refine (oracleStep_of_ne (seqMachine tm₁ tm₂ tr) (.inl kq) (.inl ka) (.inl qs) (.inl as) O
        (l := .inl l) (fun h => hl (Sum.inl.inj h)) _ _).trans (congrArg some ?_)
      exact TM2.stepAux_lift _ _ _ _ _

/-- A run of the second machine with its oracle is a run of `seqMachine` with that oracle, on
the lifted configurations. -/
theorem seqOracle_lift_stepsTo (t : tm₁.σ × Option (tm₂.Γ tm₂.k₀))
    (T : ∀ k, List (TM2.sumΓ tm₁.Γ (fun _ : Unit => tm₂.Γ tm₂.k₀) k)) {n : ℕ} {c c' : tm₂.Cfg}
    (h : StepsTo (oracleStep tm₂ kq ka qs as O) n c c') :
    StepsTo (seqOracleStep tm₁ tm₂ tr kq ka qs as O) n (c.lift t T) (c'.lift t T) :=
  h.map (TM2.Cfg.lift t T) fun a _ hab =>
    (seqOracleStep_lift tm₁ tm₂ tr kq ka qs as O t T a).trans
      (congrArg (Option.map (TM2.Cfg.lift t T)) hab)

/-- A halting run of the first machine with output `u`, and a halting run of the second machine
with its oracle `O` on the translation of `u`, give a halting run of `seqMachine` with the
oracle `O`; it is longer than the two runs together by the `2 * u.length + 2` steps that move
`u`. -/
theorem seqMachine_oracle_stepsTo {n₁ n₂ : ℕ} {w : List (tm₁.Γ tm₁.k₀)}
    {u : List (tm₁.Γ tm₁.k₁)} {v : List (tm₂.Γ tm₂.k₁)}
    (h₁ : StepsTo tm₁.step n₁ (initList tm₁ w) (haltList tm₁ u))
    (h₂ : StepsTo (oracleStep tm₂ kq ka qs as O) n₂ (initList tm₂ (u.map tr))
      (haltList tm₂ v)) :
    StepsTo (seqOracleStep tm₁ tm₂ tr kq ka qs as O) (n₁ + (u.length + 1) + (u.length + 1) + n₂)
      (initList (seqMachine tm₁ tm₂ tr) w) (haltList (seqMachine tm₁ tm₂ tr) v) := by
  rw [seqMachine_initList, seqMachine_haltList]
  -- the run of the first machine
  have r₁ : StepsTo (seqOracleStep tm₁ tm₂ tr kq ka qs as O) n₁
      (seqCfg₁ tm₁ tm₂ tr (initList tm₁ w)) (seqCfg₁ tm₁ tm₂ tr (haltList tm₁ u)) :=
    h₁.map _ fun _ _ hab => seqOracleStep_first tm₁ tm₂ tr kq ka qs as O hab
  -- its output is moved to the spare stack
  have r₂ := seqOracle_unload_stepsTo tm₁ tm₂ tr kq ka qs as O tm₂.initialState tm₁.initialState
    none (fun _ => []) (haltList tm₁ u).stk []
  rw [haltList_stk_k₁, update_haltList_stk, List.append_nil] at r₂
  -- and from there to the input stack of the second machine
  have r₃ := seqOracle_reload_stepsTo tm₁ tm₂ tr kq ka qs as O tm₂.initialState tm₁.initialState
    none (fun _ => []) (fun _ => []) (u.map tr).reverse
  rw [List.reverse_reverse, List.append_nil, ← initList_stk_eq_update, List.length_reverse,
    List.length_map] at r₃
  -- the run of the second machine
  have r₄ : StepsTo (seqOracleStep tm₁ tm₂ tr kq ka qs as O) n₂
      ((initList tm₂ (u.map tr)).lift (tm₁.initialState, none)
        (TM2.liftStk (fun _ => []) fun _ => []))
      ((haltList tm₂ v).lift (tm₁.initialState, none) (TM2.liftStk (fun _ => []) fun _ => [])) :=
    seqOracle_lift_stepsTo tm₁ tm₂ tr kq ka qs as O _ _ h₂
  exact ((r₁.trans r₂).trans r₃).trans r₄

end SeqOracle

end Turing.FinTM2

namespace Complexity.CircuitAcceptance

open Turing StateTransition

/-- The oracle machine that asks the oracle its input word and outputs the answer: the machine
`Complexity.tagMachine` over bits, with the empty tag. -/
def askMachine : FinTM2 :=
  tagMachine (Γ := Bool) (Δ := Bool) (Γ' := Bool) id [] false false

/-- The oracle machine of a many-one reduction computed by `M`: it runs `M`, asks the oracle the
output of `M`, and outputs the answer. -/
noncomputable def karpMachine (M : TM2ComputableAux Bool Bool) : FinTM2 :=
  FinTM2.seqMachine M.tm askMachine fun γ => M.outputAlphabet γ

/-- The run of `karpMachine M`: if `M` outputs `y` on `x` after `n₁` steps and the oracle answers
`y` by `u`, then the machine, started on `x` with this oracle, halts with output `u` after
`n₁ + 4 * y.length + 2 * u.length + 7` steps. -/
theorem karpMachine_stepsTo (M : TM2ComputableAux Bool Bool) (O : List Bool → Option (List Bool))
    {x y u : List Bool} {n₁ : ℕ}
    (h₁ : StepsTo M.tm.step n₁ (initList M.tm (x.map M.inputAlphabet.invFun))
      (haltList M.tm (y.map M.outputAlphabet.invFun)))
    (hu : O y = some u) :
    StepsTo (oracleStep (karpMachine M) (.inl TagStack.query) (.inl TagStack.answer)
        (.inl TagLabel.ask) (.inl TagLabel.fetch) O)
      (n₁ + 4 * y.length + 2 * u.length + 7)
      (initList (karpMachine M) (x.map M.inputAlphabet.invFun)) (haltList (karpMachine M) u) := by
  have e : (y.map M.outputAlphabet.invFun).map (fun γ => M.outputAlphabet γ) = y := by
    rw [List.map_map]
    refine (List.map_congr_left fun b _ => ?_).trans (List.map_id y)
    exact M.outputAlphabet.right_inv b
  have h₂ : StepsTo (oracleStep askMachine TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O)
      (2 * y.length + 2 * u.length + 5)
      (initList askMachine ((y.map M.outputAlphabet.invFun).map fun γ => M.outputAlphabet γ))
      (haltList askMachine u) :=
    Eq.mp (congrArg (fun z : List Bool => StepsTo
        (oracleStep askMachine TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O)
        (2 * y.length + 2 * u.length + 5) (initList askMachine z) (haltList askMachine u)) e.symm)
      (tagMachine_stepsTo (Γ := Bool) (Δ := Bool) (Γ' := Bool) id [] false false O y
        (u := u) (by simpa using hu))
  have h := FinTM2.seqMachine_oracle_stepsTo M.tm askMachine (fun γ => M.outputAlphabet γ)
    TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O h₁ h₂
  have en : n₁ + ((y.map M.outputAlphabet.invFun).length + 1) +
      ((y.map M.outputAlphabet.invFun).length + 1) + (2 * y.length + 2 * u.length + 5) =
      n₁ + 4 * y.length + 2 * u.length + 7 := by
    rw [List.length_map]
    omega
  rw [en] at h
  exact h

/-- **From a many-one reduction to a Turing reduction.** Let the machine `M` compute `F` in
polynomial time, let every instance `x` of the search problem `S` that has a solution be sent to
an instance `F x` of the search problem `R` that has a solution of length at most `B (F x).length`,
and let every solution of `F x` be a solution of `x`. Then `S` is polynomial-time Turing
reducible to `R` restricted to its answers of length at most `B` of the length of the instance:
the oracle machine computes `F x`, asks the oracle once and outputs the answer. -/
theorem polyTimeTuringReducibleRel_of_karp {S R : List Bool → List Bool → Prop}
    (F : List Bool → List Bool) (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (hM : ∀ x, OutputsWithin M x (F x) (p.eval x.length)) (B : Polynomial ℕ)
    (hsol : ∀ x, (∃ v, S x v) → ∃ u, R (F x) u ∧ u.length ≤ B.eval (F x).length)
    (hback : ∀ x u, (∃ v, S x v) → R (F x) u → S x u) :
    PolyTimeTuringReducibleRel S (IsBQPHard.shortAnswers B R) := by
  -- the length of `F x` is at most `L |x|`
  let L : Polynomial ℕ := Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * p
  have hF : ∀ x : List Bool, (F x).length ≤ L.eval x.length := by
    intro x
    obtain ⟨h⟩ := hM x
    have := TM2.length_output_le M.tm h
    simpa [L, List.length_map] using this
  refine ⟨karpMachine M, .inl TagStack.query, .inl TagStack.answer,
    .inl TagLabel.ask, .inl TagLabel.fetch, M.inputAlphabet, Equiv.refl Bool, Equiv.refl Bool,
    Equiv.refl Bool, p + Polynomial.C 4 * L + Polynomial.C 2 * B.comp L + Polynomial.C 7,
    ⟨fun h => TagStack.noConfusion (Sum.inl.inj h), Sum.inl_ne_inr,
      fun h => TagStack.noConfusion (Sum.inl.inj h), Sum.inl_ne_inr,
      fun h => TagStack.noConfusion (Sum.inl.inj h),
      fun h => TagLabel.noConfusion (Sum.inl.inj h)⟩, inferInstance, ?_⟩
  intro O hO x hx
  obtain ⟨u₀, hu₀, hlen₀⟩ := hsol x hx
  obtain ⟨u, hOu, hRu, hlen⟩ := hO (F x) ⟨u₀, hu₀, hlen₀⟩
  refine ⟨haltList (karpMachine M) (u.map (Equiv.refl Bool).symm), rfl, ?_, ?_⟩
  · rw [FinTM2.haltList_stk_k₁]
    exact ((List.map_id _).trans (List.map_id _)).symm ▸ hback x u hx hRu
  obtain ⟨n₁, hn₁, r₁⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hM x)
  have hu : (fun y : List Bool => (O (y.map (Equiv.refl Bool))).map
      (List.map (Equiv.refl Bool).symm)) (F x) = some u := by
    simpa using hOu
  have run := karpMachine_stepsTo M (fun y : List Bool => (O (y.map (Equiv.refl Bool))).map
    (List.map (Equiv.refl Bool).symm)) r₁ hu
  refine nonempty_evalsToInTime_iff.2 ⟨n₁ + 4 * (F x).length + 2 * u.length + 7, ?_, ?_⟩
  · have h₁ : u.length ≤ (B.comp L).eval x.length :=
      hlen.trans (Polynomial.eval_le_eval_comp_nat B L (hF x))
    have h₂ := hF x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  · have eu : u.map (Equiv.refl Bool).symm = u := by simp
    exact Eq.mp (congrArg (fun z : List Bool => StepsTo
      (oracleStep (karpMachine M) (.inl TagStack.query) (.inl TagStack.answer)
        (.inl TagLabel.ask) (.inl TagLabel.fetch) fun y : List Bool =>
          (O (y.map (Equiv.refl Bool))).map (List.map (Equiv.refl Bool).symm))
      (n₁ + 4 * (F x).length + 2 * u.length + 7)
      (initList (karpMachine M) (x.map M.inputAlphabet.invFun)) (haltList (karpMachine M) z))
      eu.symm) run

end Complexity.CircuitAcceptance
