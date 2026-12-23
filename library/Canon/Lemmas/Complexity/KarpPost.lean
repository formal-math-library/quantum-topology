import Canon.Lemmas.Complexity.CircuitAcceptance.Karp
import Canon.Lemmas.Complexity.PolyFun.Basic

/-!
# A many-one reduction followed by a computation on the answer of the oracle

A polynomial-time computable map `F` from the instances of a search problem `S` to instances of a
search problem `R` whose solutions have polynomially bounded length, and a polynomial-time
computable map `Post` that turns every solution of `F x` into a solution of `x`, give a
polynomial-time Turing reduction of `S` to `R`: the oracle machine computes `F x`, asks the oracle
once, and computes `Post` of the answer.

## Main declarations

* `Turing.FinTM2.seqMachine_oracle_first_stepsTo`: in
  `Turing.FinTM2.seqMachine tm₁ tm₂ tr` the first machine may be an oracle machine; a halting
  run of `tm₁` with its oracle followed by a halting run of `tm₂` is a halting run of the
  combined machine with that oracle.
* `Complexity.karpPostMachine`: the machine that runs a first machine, asks the oracle its
  output, and runs a second machine on the answer.
* `Complexity.polyTimeTuringReducibleRel_of_karp_post`: the Turing reduction.
* `Complexity.polyTimeTuringReducibleRel_shortAnswers_of_karp_post`: the same for a problem
  restricted to its short answers.
-/

namespace Turing.FinTM2

open StateTransition TM2 Complexity

section SeqOracleFirst

variable (tm₁ tm₂ : FinTM2) (tr : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀) (kq ka : tm₁.K)
  (qs as : tm₁.Λ) (O : List (tm₁.Γ kq) → Option (List (tm₁.Γ ka)))

/-- The step function of `seqMachine tm₁ tm₂ tr` run with the oracle `O` of its first machine,
whose query stack is `kq` and whose answer stack is `ka`. -/
noncomputable def seqOracleFirstStep :
    (seqMachine tm₁ tm₂ tr).Cfg → Option (seqMachine tm₁ tm₂ tr).Cfg :=
  oracleStep (seqMachine tm₁ tm₂ tr) (.inr (.inl kq)) (.inr (.inl ka)) (.inr (.inl qs)) (.inr (.inl as)) O

/-- At the two labels that move the output of the first machine, the oracle is not consulted. -/
theorem seqOracleFirstStep_move (b : Bool) (v : Seqσ tm₁ tm₂)
    (S : ∀ k, List (seqΓ tm₁ tm₂ k)) :
    seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O ⟨some (.inr (.inr b)), v, S⟩ =
      (seqMachine tm₁ tm₂ tr).step ⟨some (.inr (.inr b)), v, S⟩ :=
  oracleStep_of_ne (seqMachine tm₁ tm₂ tr) (.inr (.inl kq)) (.inr (.inl ka))
    (.inr (.inl qs)) (.inr (.inl as)) O (l := .inr (.inr b))
    (fun h => Sum.inr_ne_inl (Sum.inr.inj h)) v S

/-- In its first phase `seqMachine`, run with the oracle of its first machine, steps as the first
machine does with that oracle. -/
theorem seqOracleFirstStep_first {c c' : tm₁.Cfg}
    (h : oracleStep tm₁ kq ka qs as O c = some c') :
    seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O (seqCfg₁ tm₁ tm₂ tr c) =
      some (seqCfg₁ tm₁ tm₂ tr c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · by_cases hl : l = qs
    · subst hl
      cases hO : O (S kq) with
      | none =>
        rw [oracleStep_of_unanswered tm₁ kq ka l as O v S hO] at h
        obtain rfl : TM2.stepAux (tm₁.m l) v S = c' := Option.some.inj h
        refine (oracleStep_of_unanswered (seqMachine tm₁ tm₂ tr) (.inr (.inl kq))
          (.inr (.inl ka)) (.inr (.inl l)) (.inr (.inl as)) O _ _ hO).trans (congrArg some ?_)
        change TM2.stepAux ((tm₁.m l).sub _ _) _ _ = _
        exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _
      | some u =>
        rw [oracleStep_of_answered tm₁ kq ka l as O v S hO] at h
        obtain rfl := Option.some.inj h
        refine (oracleStep_of_answered (seqMachine tm₁ tm₂ tr) (.inr (.inl kq)) (.inr (.inl ka))
          (.inr (.inl l)) (.inr (.inl as)) O _ _ (u := u) hO).trans (congrArg some ?_)
        have e : Function.update (Function.update (seqStk tm₁ tm₂ (fun _ => []) S [])
            (.inr (.inl kq)) []) (.inr (.inl ka)) u =
            seqStk tm₁ tm₂ (fun _ => []) (Function.update (Function.update S kq []) ka u) [] := by
          rw [update_seqStk_inr_inl, update_seqStk_inr_inl]
        exact congrArg (fun R => (⟨some (.inr (.inl as)), (tm₂.initialState, v, none), R⟩ :
          (seqMachine tm₁ tm₂ tr).Cfg)) e
    · rw [oracleStep_of_ne tm₁ kq ka qs as O hl v S] at h
      obtain rfl : TM2.stepAux (tm₁.m l) v S = c' := Option.some.inj h
      refine (oracleStep_of_ne (seqMachine tm₁ tm₂ tr) (.inr (.inl kq))
        (.inr (.inl ka)) (.inr (.inl qs)) (.inr (.inl as)) O (l := .inr (.inl l))
        (fun h => hl (Sum.inl.inj (Sum.inr.inj h))) _ _).trans (congrArg some ?_)
      change TM2.stepAux ((tm₁.m l).sub _ _) _ _ = _
      exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _

/-- The first loop, run with the oracle of the first machine, moves the whole output of the first
machine, translated and mirrored, to the spare stack. -/
theorem seqOracleFirst_unload_stepsTo (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    StepsTo (seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O) ((S₁ tm₁.k₁).length + 1)
      ⟨some (.inr (.inr false)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩
      ⟨some (.inr (.inr true)), (v₂, v₁, none),
        seqStk tm₁ tm₂ S₂ (Function.update S₁ tm₁.k₁ []) (((S₁ tm₁.k₁).map tr).reverse ++ T)⟩ := by
  generalize hx : S₁ tm₁.k₁ = x
  induction x generalizing S₁ r T with
  | nil =>
    exact StepsTo.single ((seqOracleFirstStep_move tm₁ tm₂ tr kq ka qs as O false _ _).trans
      (seqStep_unload_nil tm₁ tm₂ tr v₂ v₁ r S₂ S₁ T hx))
  | cons γ x ih =>
    have h := StepsTo.head ((seqOracleFirstStep_move tm₁ tm₂ tr kq ka qs as O false _ _).trans
        (seqStep_unload_cons tm₁ tm₂ tr v₂ v₁ r S₂ S₁ T hx))
      (ih (some (tr γ)) (Function.update S₁ tm₁.k₁ x) (tr γ :: T) (Function.update_self _ _ _))
    have e₁ : Function.update (Function.update S₁ tm₁.k₁ x) tm₁.k₁ [] =
        Function.update S₁ tm₁.k₁ [] := Function.update_idem _ _ _
    have e₂ : ((γ :: x).map tr).reverse ++ T = (x.map tr).reverse ++ tr γ :: T := by simp
    rw [e₂, ← e₁]
    exact h

/-- The second loop, run with the oracle of the first machine, moves the spare stack, mirrored,
to the input stack of the second machine and starts it. -/
theorem seqOracleFirst_reload_stepsTo (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    StepsTo (seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O) (T.length + 1)
      ⟨some (.inr (.inr true)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩
      ⟨some (.inl tm₂.main), (v₂, v₁, none),
        seqStk tm₁ tm₂ (Function.update S₂ tm₂.k₀ (T.reverse ++ S₂ tm₂.k₀)) S₁ []⟩ := by
  induction T generalizing S₂ r with
  | nil =>
    have e : Function.update S₂ tm₂.k₀ (([] : List (tm₂.Γ tm₂.k₀)).reverse ++ S₂ tm₂.k₀) = S₂ := by
      simp
    rw [e]
    exact StepsTo.single ((seqOracleFirstStep_move tm₁ tm₂ tr kq ka qs as O true _ _).trans
      (seqStep_reload_nil tm₁ tm₂ tr v₂ v₁ r S₂ S₁))
  | cons γ t ih =>
    have h := StepsTo.head ((seqOracleFirstStep_move tm₁ tm₂ tr kq ka qs as O true _ _).trans
        (seqStep_reload_cons tm₁ tm₂ tr v₂ v₁ r S₂ S₁ t γ))
      (ih (some γ) (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)))
    have e : Function.update (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)) tm₂.k₀
        (t.reverse ++ Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀) tm₂.k₀) =
          Function.update S₂ tm₂.k₀ ((γ :: t).reverse ++ S₂ tm₂.k₀) := by
      simp
    rw [← e]
    exact h

/-- In its last phase `seqMachine`, run with the oracle of its first machine, steps as the second
machine does: the oracle is not consulted any more. -/
theorem seqOracleFirstStep_lift (t : tm₁.σ × Option (tm₂.Γ tm₂.k₀))
    (T : ∀ k, List (TM2.sumΓ tm₁.Γ (fun _ : Unit => tm₂.Γ tm₂.k₀) k)) (c : tm₂.Cfg) :
    seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O (c.lift t T) =
      (tm₂.step c).map (TM2.Cfg.lift t T) := by
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · refine (oracleStep_of_ne (seqMachine tm₁ tm₂ tr) (.inr (.inl kq))
      (.inr (.inl ka)) (.inr (.inl qs)) (.inr (.inl as)) O (l := .inl l) Sum.inl_ne_inr _ _).trans
      (congrArg some ?_)
    exact TM2.stepAux_lift _ _ _ _ _

/-- A run of the second machine is a run of `seqMachine` with the oracle of its first machine,
on the lifted configurations. -/
theorem seqOracleFirst_lift_stepsTo (t : tm₁.σ × Option (tm₂.Γ tm₂.k₀))
    (T : ∀ k, List (TM2.sumΓ tm₁.Γ (fun _ : Unit => tm₂.Γ tm₂.k₀) k)) {n : ℕ} {c c' : tm₂.Cfg}
    (h : StepsTo tm₂.step n c c') :
    StepsTo (seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O) n (c.lift t T) (c'.lift t T) :=
  h.map (TM2.Cfg.lift t T) fun a _ hab =>
    (seqOracleFirstStep_lift tm₁ tm₂ tr kq ka qs as O t T a).trans
      (congrArg (Option.map (TM2.Cfg.lift t T)) hab)

/-- A halting run of the first machine with its oracle `O` and output `u`, and a halting run of
the second machine on the translation of `u`, give a halting run of `seqMachine` with the oracle
`O`; it is longer than the two runs together by the `2 * u.length + 2` steps that move `u`. -/
theorem seqMachine_oracle_first_stepsTo {n₁ n₂ : ℕ} {w : List (tm₁.Γ tm₁.k₀)}
    {u : List (tm₁.Γ tm₁.k₁)} {v : List (tm₂.Γ tm₂.k₁)}
    (h₁ : StepsTo (oracleStep tm₁ kq ka qs as O) n₁ (initList tm₁ w) (haltList tm₁ u))
    (h₂ : StepsTo tm₂.step n₂ (initList tm₂ (u.map tr)) (haltList tm₂ v)) :
    StepsTo (seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O)
      (n₁ + (u.length + 1) + (u.length + 1) + n₂)
      (initList (seqMachine tm₁ tm₂ tr) w) (haltList (seqMachine tm₁ tm₂ tr) v) := by
  rw [seqMachine_initList, seqMachine_haltList]
  -- the run of the first machine with its oracle
  have r₁ : StepsTo (seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O) n₁
      (seqCfg₁ tm₁ tm₂ tr (initList tm₁ w)) (seqCfg₁ tm₁ tm₂ tr (haltList tm₁ u)) :=
    h₁.map _ fun _ _ hab => seqOracleFirstStep_first tm₁ tm₂ tr kq ka qs as O hab
  -- its output is moved to the spare stack
  have r₂ := seqOracleFirst_unload_stepsTo tm₁ tm₂ tr kq ka qs as O tm₂.initialState
    tm₁.initialState none (fun _ => []) (haltList tm₁ u).stk []
  rw [haltList_stk_k₁, update_haltList_stk, List.append_nil] at r₂
  -- and from there to the input stack of the second machine
  have r₃ := seqOracleFirst_reload_stepsTo tm₁ tm₂ tr kq ka qs as O tm₂.initialState
    tm₁.initialState none (fun _ => []) (fun _ => []) (u.map tr).reverse
  rw [List.reverse_reverse, List.append_nil, ← initList_stk_eq_update, List.length_reverse,
    List.length_map] at r₃
  -- the run of the second machine
  have r₄ : StepsTo (seqOracleFirstStep tm₁ tm₂ tr kq ka qs as O) n₂
      ((initList tm₂ (u.map tr)).lift (tm₁.initialState, none)
        (TM2.liftStk (fun _ => []) fun _ => []))
      ((haltList tm₂ v).lift (tm₁.initialState, none) (TM2.liftStk (fun _ => []) fun _ => [])) :=
    seqOracleFirst_lift_stepsTo tm₁ tm₂ tr kq ka qs as O _ _ h₂
  exact ((r₁.trans r₂).trans r₃).trans r₄

end SeqOracleFirst

end Turing.FinTM2

namespace Complexity

open Turing StateTransition CircuitAcceptance

/-- The oracle machine of a many-one reduction computed by `M` whose answers are worked up by
`N`: it runs `M`, asks the oracle the output of `M`, runs `N` on the answer and outputs what `N`
outputs. -/
noncomputable def karpPostMachine (M N : TM2ComputableAux Bool Bool) : FinTM2 :=
  FinTM2.seqMachine (karpMachine M) N.tm fun b : Bool => N.inputAlphabet.invFun b

/-- The run of `karpPostMachine M N`: if `M` outputs `y` on `x` after `n₁` steps, the oracle
answers `y` by `u`, and `N` outputs `z` on `u` after `n₂` steps, then the machine, started on `x`
with this oracle, halts with output `z` after `n₁ + 4 * y.length + 4 * u.length + n₂ + 9`
steps. -/
theorem karpPostMachine_stepsTo (M N : TM2ComputableAux Bool Bool)
    (O : List Bool → Option (List Bool)) {x y u z : List Bool} {n₁ n₂ : ℕ}
    (h₁ : StepsTo M.tm.step n₁ (initList M.tm (x.map M.inputAlphabet.invFun))
      (haltList M.tm (y.map M.outputAlphabet.invFun)))
    (hu : O y = some u)
    (h₂ : StepsTo N.tm.step n₂ (initList N.tm (u.map N.inputAlphabet.invFun))
      (haltList N.tm (z.map N.outputAlphabet.invFun))) :
    StepsTo (oracleStep (karpPostMachine M N) (.inr (.inl (.inl TagStack.query)))
        (.inr (.inl (.inl TagStack.answer))) 
        (.inr (.inl (.inl TagLabel.ask))) (.inr (.inl (.inl TagLabel.fetch))) O)
      (n₁ + 4 * y.length + 4 * u.length + n₂ + 9)
      (initList (karpPostMachine M N) (x.map M.inputAlphabet.invFun))
      (haltList (karpPostMachine M N) (z.map N.outputAlphabet.invFun)) := by
  have h : StepsTo (oracleStep (karpPostMachine M N) (.inr (.inl (.inl TagStack.query)))
        (.inr (.inl (.inl TagStack.answer))) 
        (.inr (.inl (.inl TagLabel.ask))) (.inr (.inl (.inl TagLabel.fetch))) O)
      (n₁ + 4 * y.length + 2 * u.length + 7 + (u.length + 1) + (u.length + 1) + n₂)
      (initList (karpPostMachine M N) (x.map M.inputAlphabet.invFun))
      (haltList (karpPostMachine M N) (z.map N.outputAlphabet.invFun)) :=
    FinTM2.seqMachine_oracle_first_stepsTo (karpMachine M) N.tm
      (fun b : Bool => N.inputAlphabet.invFun b) (.inl TagStack.query) (.inl TagStack.answer)
      (.inl TagLabel.ask) (.inl TagLabel.fetch) O (karpMachine_stepsTo M O h₁ hu) h₂
  have en : n₁ + 4 * y.length + 2 * u.length + 7 + (u.length + 1) + (u.length + 1) + n₂ =
      n₁ + 4 * y.length + 4 * u.length + n₂ + 9 := by
    omega
  rw [en] at h
  exact h

/-- **From a many-one reduction with a computation on the answer to a Turing reduction.** Let
`F` be computed in polynomial time on a set `D` of words that contains every instance of the
search problem `S` that has a solution, and `Post` on a set `E` of words. Let every instance `x`
of `S` that has a solution be sent to an instance `F x` of the search problem `R` that has a
solution, let every solution `u` of `F x` have length at most `B (F x).length`, lie in `E`, and
give the solution `Post u` of `x`. Then `S` is polynomial-time Turing reducible to `R`: the oracle
machine computes `F x`, asks the oracle once, and outputs `Post` of the answer. -/
theorem polyTimeTuringReducibleRel_of_karp_post {S R : List Bool → List Bool → Prop}
    {D E : Set (List Bool)} {F Post : List Bool → List Bool} (hF : PolyFunOn D F)
    (hPost : PolyFunOn E Post) (B : Polynomial ℕ) (hD : ∀ x, (∃ v, S x v) → x ∈ D)
    (hsol : ∀ x, (∃ v, S x v) → ∃ u, R (F x) u)
    (hlen : ∀ x u, (∃ v, S x v) → R (F x) u → u.length ≤ B.eval (F x).length)
    (hE : ∀ x u, (∃ v, S x v) → R (F x) u → u ∈ E)
    (hback : ∀ x u, (∃ v, S x v) → R (F x) u → S x (Post u)) :
    PolyTimeTuringReducibleRel S R := by
  obtain ⟨M, p, hM⟩ := hF
  obtain ⟨N, p', hN⟩ := hPost
  -- the length of `F x` is at most `L |x|`
  let L : Polynomial ℕ := Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * p
  have hFlen : ∀ x ∈ D, (F x).length ≤ L.eval x.length := by
    intro x hx
    obtain ⟨h⟩ := hM x hx
    have := TM2.length_output_le M.tm h
    simpa [L, List.length_map] using this
  refine ⟨karpPostMachine M N, .inr (.inl (.inl TagStack.query)),
    .inr (.inl (.inl TagStack.answer)), .inr (.inl (.inl TagLabel.ask)),
    .inr (.inl (.inl TagLabel.fetch)), M.inputAlphabet, N.outputAlphabet,
    Equiv.refl Bool, Equiv.refl Bool,
    p + Polynomial.C 4 * L + Polynomial.C 4 * B.comp L + p'.comp (B.comp L) + Polynomial.C 9,
    ⟨fun h => TagStack.noConfusion (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))),
      fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl,
      fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl,
      fun h => TagLabel.noConfusion (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))⟩, inferInstance, ?_⟩
  intro O hO x hx
  obtain ⟨u₀, hu₀⟩ := hsol x hx
  obtain ⟨u, hOu, hRu⟩ := hO (F x) ⟨u₀, hu₀⟩
  refine ⟨haltList (karpPostMachine M N) ((Post u).map N.outputAlphabet.symm), rfl, ?_, ?_⟩
  · rw [FinTM2.haltList_stk_k₁]
    have e : ((Post u).map N.outputAlphabet.symm).map N.outputAlphabet = Post u := by
      simp [List.map_map, Function.comp_def]
    exact (congrArg (S x) e).mpr (hback x u hx hRu)
  obtain ⟨n₁, hn₁, r₁⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hM x (hD x hx))
  obtain ⟨n₂, hn₂, r₂⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hN u (hE x u hx hRu))
  have hu : (fun y : List Bool => (O (y.map (Equiv.refl Bool))).map
      (List.map (Equiv.refl Bool).symm)) (F x) = some u := by
    simpa using hOu
  have run := karpPostMachine_stepsTo M N (fun y : List Bool =>
    (O (y.map (Equiv.refl Bool))).map (List.map (Equiv.refl Bool).symm)) r₁ hu r₂
  refine nonempty_evalsToInTime_iff.2
    ⟨n₁ + 4 * (F x).length + 4 * u.length + n₂ + 9, ?_, run⟩
  have h₁ : (F x).length ≤ L.eval x.length := hFlen x (hD x hx)
  have h₂ : u.length ≤ (B.comp L).eval x.length :=
    (hlen x u hx hRu).trans (Polynomial.eval_le_eval_comp_nat B L h₁)
  have h₃ : p'.eval u.length ≤ (p'.comp (B.comp L)).eval x.length :=
    Polynomial.eval_le_eval_comp_nat p' (B.comp L) h₂
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

/-- **The same for a problem restricted to its short answers.** Let `F` be computed in polynomial
time on a set `D` of words that contains every instance of the search problem `S` that has a
solution, and `Post` on a set `E` of words. Let every instance `x` of `S` that has a solution be
sent to an instance `F x` of the search problem `R` that has a solution of length at most
`B (F x).length`, and let every such solution `u` lie in `E` and give the solution `Post u` of
`x`. Then `S` is polynomial-time Turing reducible to `R` restricted to its answers of length at
most `B` of the length of the instance. -/
theorem polyTimeTuringReducibleRel_shortAnswers_of_karp_post
    {S R : List Bool → List Bool → Prop} {D E : Set (List Bool)}
    {F Post : List Bool → List Bool} (hF : PolyFunOn D F) (hPost : PolyFunOn E Post)
    (B : Polynomial ℕ) (hD : ∀ x, (∃ v, S x v) → x ∈ D)
    (hsol : ∀ x, (∃ v, S x v) → ∃ u, R (F x) u ∧ u.length ≤ B.eval (F x).length)
    (hE : ∀ x u, (∃ v, S x v) → R (F x) u → u.length ≤ B.eval (F x).length → u ∈ E)
    (hback : ∀ x u, (∃ v, S x v) → R (F x) u → u.length ≤ B.eval (F x).length →
      S x (Post u)) :
    PolyTimeTuringReducibleRel S (IsBQPHard.shortAnswers B R) :=
  polyTimeTuringReducibleRel_of_karp_post hF hPost B hD hsol (fun _ _ _ h => h.2)
    (fun x u hx h => hE x u hx h.1 h.2) fun x u hx h => hback x u hx h.1 h.2

end Complexity
