import Canon.Lemmas.JonesCounting.QueryReducible

/-!
# A reduction by questions is carried to another problem, one question becoming many

`Complexity.QueryReducible.transfer` replaces every question of a reduction by one question to
another problem. Here every question is replaced by a list of questions to the other problem,
and the answer to the old question is computed from the answers to the questions of its list:
the form in which a value is found by interpolation from the values at the points of a grid.

* `Complexity.regroupStep`, `Complexity.regroup`: the answers to the new questions are cut into
  the lists that belong to the old questions, and each list is turned into an old answer.
* `Complexity.QueryReducible.transfer_list`: the reduction is carried to the other problem.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {α β α' β' : Type} {g : List Bool → ℕ} {enc : α → List Γ'} {out : β → List Γ'}
  {f : α → β}

/-- One step of the regrouping of the answers `us`: after `s.1.length` answers have been used
and the old answers `s.2` found, the question `q` uses the next `(S q).length` answers, from
which `C` computes its answer. -/
def regroupStep (S : List Γ' → List (List Γ')) (C : List Γ' × List (List Γ') → List Γ')
    (us : List (List Γ')) (s : List Unit × List (List Γ')) (q : List Γ') :
    List Unit × List (List Γ') :=
  (s.1 ++ List.replicate (S q).length (),
    s.2 ++ [C (q, (us.drop s.1.length).take (S q).length)])

/-- The answers to the questions `qs`, computed by `C` from the list `us` of the answers to the
questions of the lists `S q`, `q` in `qs`, in their order. -/
def regroup (S : List Γ' → List (List Γ')) (C : List Γ' × List (List Γ') → List Γ')
    (qs us : List (List Γ')) : List (List Γ') :=
  (qs.foldl (regroupStep S C us) ([], [])).2

/-- The regrouping of the answers to the new questions gives the answers to the old ones. -/
theorem foldl_regroupStep {enc' : α' → List Γ'} {S : List Γ' → List (List Γ')}
    {C : List Γ' × List (List Γ') → List Γ'} {o : α → List Γ'} {o' : α' → List Γ'}
    (hval : ∀ a (l : List α'), l.map enc' = S (enc a) → C (enc a, l.map o') = o a) :
    ∀ (l : List α) (pre : List (List Γ')) (l' : List α') (acc : List (List Γ')),
      l'.map enc' = (l.map enc).flatMap S →
      ((l.map enc).foldl (regroupStep S C (pre ++ l'.map o'))
        (List.replicate pre.length (), acc)).2 = acc ++ l.map o
  | [], _, _, acc, _ => by simp
  | a :: l, pre, l', acc, h => by
    rw [List.map_cons, List.flatMap_cons] at h
    obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 h
    have hlen : (S (enc a)).length = l₁.length := by rw [← h₁, List.length_map]
    have hstep : regroupStep S C (pre ++ (l₁ ++ l₂).map o') (List.replicate pre.length (), acc)
        (enc a) = (List.replicate (pre ++ l₁.map o').length (), acc ++ [o a]) := by
      unfold regroupStep
      rw [List.length_replicate, List.drop_left, hlen, List.map_append,
        List.take_left' (List.length_map _), hval a l₁ h₁, ← List.replicate_add,
        List.length_append, List.length_map]
    rw [List.map_cons, List.foldl_cons, hstep]
    have key := foldl_regroupStep hval l (pre ++ l₁.map o') l₂ (acc ++ [o a]) h₂
    rw [List.append_assoc, ← List.map_append] at key
    rw [key, List.map_cons, List.append_assoc, List.singleton_append]

/-- The regrouping of the answers is computed in polynomial time, when the lists of questions
and the answers from the lists are. -/
theorem polyTime_regroup {S : List Γ' → List (List Γ')} (hS : PolyTime S)
    {C : List Γ' × List (List Γ') → List Γ'} (hC : PolyTime C) {Q : List Bool → List (List Γ')}
    (hQ : PolyTime Q) :
    PolyTime fun p : List Bool × List (List Γ') => regroup S C (Q p.1) p.2 := by
  obtain ⟨qS, hqS⟩ := hS.size_le
  obtain ⟨qC, hqC⟩ := hC.size_le
  obtain ⟨qQ, hqQ⟩ := hQ.size_le
  have hstep : PolyTime fun p : (List Bool × List (List Γ')) ×
      (List Unit × List (List Γ')) × List Γ' => regroupStep S C p.1.2 p.2.1 p.2.2 := by
    unfold regroupStep
    fun_prop
  have hfold := PolyTime.foldl_of_size_le_add (f := fun c : List Bool × List (List Γ') =>
      regroupStep S C c.2) (init := fun _ => (([] : List Unit), ([] : List (List Γ'))))
    (l := fun c => Q c.1) hstep (polyTime_const _) (hQ.comp PolyTime.fst')
    (qS.comp qQ + qC.comp (qQ + Polynomial.X) + 1) fun c b q hq => by
      have h₁ : size q ≤ qQ.eval (size c) :=
        (size_le_of_mem hq).trans ((hqQ c.1).trans (Polynomial.eval_mono_nat qQ (by
          rw [size_prod]
          exact Nat.le_add_right _ _)))
      have h₂ : (S q).length ≤ (qS.comp qQ).eval (size c) := by
        rw [Polynomial.eval_comp]
        exact (length_le_size (S q)).trans ((hqS q).trans (Polynomial.eval_mono_nat qS h₁))
      have h₃ : size (C (q, (c.2.drop b.1.length).take (S q).length)) ≤
          (qC.comp (qQ + Polynomial.X)).eval (size c) := by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        refine (hqC _).trans (Polynomial.eval_mono_nat qC ?_)
        rw [size_prod]
        have e₁ := size_take_le (c.2.drop b.1.length) (S q).length
        have e₂ := size_drop_le c.2 b.1.length
        have e₃ : size c.2 ≤ size c := by
          rw [size_prod]
          exact Nat.le_add_left _ _
        exact Nat.add_le_add h₁ (e₁.trans (e₂.trans e₃))
      unfold regroupStep
      rw [size_prod, size_prod, size_append, size_append, size_replicate_unit, size_cons,
        size_nil, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one]
      omega
  exact hfold.snd

/-- **A reduction by questions is carried to another problem, one question becoming a list.**
Let `g` be computed by questions to the problem `f`. Let `S`, computed in polynomial time, send
the code of every instance `a` of `f` to a list of codes of instances of a second problem `f'`,
and let `C`, computed in polynomial time, send the code of `a` and the words of the values of
any instances of `f'` with the codes `S (enc a)` to the word of the value of `a`; let these
words of values of `f'` be no longer than a polynomial in the length of the code of `a`. Then
`g` is computed by questions to `f'`: every question is replaced by its list, and the answers
to the lists are turned back by `C`. -/
theorem QueryReducible.transfer_list {enc' : α' → List Γ'} {out' : β' → List Γ'}
    {f' : α' → β'} (h : QueryReducible g enc out f) {S : List Γ' → List (List Γ')}
    (hS : PolyTime S) {C : List Γ' × List (List Γ') → List Γ'} (hC : PolyTime C)
    (B' : Polynomial ℕ) (hinst : ∀ a, ∀ q ∈ S (enc a), ∃ a', enc' a' = q)
    (hlen : ∀ a a', enc' a' ∈ S (enc a) → (out' (f' a')).length ≤ B'.eval (enc a).length)
    (hval : ∀ a (l : List α'), l.map enc' = S (enc a) →
      C (enc a, l.map fun a' => out' (f' a')) = out (f a)) :
    QueryReducible g enc' out' f' := by
  obtain ⟨Q, P, B, hQ, hP, hQinst, -, hback⟩ := h
  obtain ⟨qs, hqs⟩ := hQ.size_le
  have hQ' : PolyTime fun x => (Q x).flatMap S :=
    PolyTime.flatMap (g := fun _ q => S q) (hS.comp PolyTime.snd') hQ
  have hP' : PolyTime fun p : List Bool × List (List Γ') => P (p.1, regroup S C (Q p.1) p.2) :=
    hP.comp (PolyTime.fst'.prodMk (polyTime_regroup hS hC hQ))
  refine ⟨_, _, B'.comp (qs.comp (Polynomial.C 2 * Polynomial.X)), hQ', hP',
    fun x q' hq' => ?_, fun x a' ha' => ?_, fun x l' hl' => ?_⟩
  · obtain ⟨q, hq, hq''⟩ := List.mem_flatMap.1 hq'
    obtain ⟨a, rfl⟩ := hQinst x q hq
    exact hinst a q' hq''
  · obtain ⟨q, hq, e⟩ := List.mem_flatMap.1 ha'
    obtain ⟨a, rfl⟩ := hQinst x q hq
    refine (hlen a a' e).trans ?_
    rw [Polynomial.eval_comp]
    refine Polynomial.eval_mono_nat B' ?_
    have h₁ := hqs x
    have h₂ : size (enc a) ≤ size (Q x) := size_le_of_mem hq
    have h₃ := length_le_size (enc a)
    rw [size_list_bool] at h₁
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  · obtain ⟨l, hl⟩ := exists_map_eq_of_forall_mem (Q x) (hQinst x)
    rw [← hback x l hl]
    refine congrArg (fun v => P (x, v)) ?_
    rw [← hl] at hl' ⊢
    have key := foldl_regroupStep (o := fun a => out (f a)) (o' := fun a' => out' (f' a'))
      hval l [] l' [] hl'
    rw [List.nil_append, List.nil_append] at key
    exact key

end Complexity
