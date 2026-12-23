import Canon.Lemmas.Complexity.PolyTime.Basic

/-!
# Case distinctions computed in polynomial time

The choice between finitely many functions by a value of a finite type written as one letter
(`Complexity.PolyTime.finCases`), in particular the choice between two functions by a truth
value (`Complexity.PolyTime.bif`, `Complexity.PolyTime.ite`), and the value of an option or
a default (`Complexity.PolyTime.getD`).

The word functions behind them are transducers: on a word made of a first letter and marked
pieces, a transducer remembers the first letter and copies the pieces whose mark agrees
with it.
-/

namespace Complexity

open PCode

variable {α β γ δ : Type} [PCode α] [PCode β] [PCode γ] [PCode δ]

section Transducer

variable {A B Q : Type} (step : Q → A → Q × List B) (out : Q → List B)

/-- On a piece of a word whose letters do not change the state, a transducer writes the words of
these letters one after the other. -/
theorem fwdRun_append_of_fixed (q : Q) (w w' : List A) (h : ∀ a ∈ w, (step q a).1 = q) :
    fwdRun step out q (w ++ w') = (w.flatMap fun a => (step q a).2) ++ fwdRun step out q w' := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append, fwdRun_cons, h a List.mem_cons_self, ih fun b hb =>
      h b (List.mem_cons_of_mem _ hb), List.flatMap_cons, List.append_assoc]

/-- On a word whose letters do not change the state, a transducer writes the words of these
letters one after the other, and then its last word. -/
theorem fwdRun_of_fixed (q : Q) (w : List A) (h : ∀ a ∈ w, (step q a).1 = q) :
    fwdRun step out q w = (w.flatMap fun a => (step q a).2) ++ out q := by
  have := fwdRun_append_of_fixed step out q w [] h
  rwa [List.append_nil, fwdRun_nil] at this

end Transducer

/-- The concatenation of the values of finitely many functions computed in polynomial time. -/
theorem PolyFunOn.flatMap_list {Γ₀ Γ₁ ι : Type} [Fintype Γ₀] [Fintype Γ₁] {D : Set (List Γ₀)}
    (g : ι → List Γ₀ → List Γ₁) (hg : ∀ i, PolyFunOn D (g i)) (L : List ι) :
    PolyFunOn D fun w => L.flatMap fun i => g i w := by
  induction L with
  | nil => exact (polyFun_const ([] : List Γ₁)).polyFunOn D
  | cons i L ih => exact (hg i).append ih

/-- In a list without repetitions that contains `j`, the concatenation of the words `X i` over
the members `i` equal to `j` is `X j`. -/
theorem flatMap_ite_eq_of_nodup {ι B : Type} [DecidableEq ι] (X : ι → List B) (j : ι) :
    ∀ L : List ι, L.Nodup → j ∈ L → (L.flatMap fun i => if i = j then X i else []) = X j
  | [], _, h => absurd h List.not_mem_nil
  | i :: L, hL, h => by
    rw [List.flatMap_cons]
    by_cases hij : i = j
    · subst hij
      have h' : (L.flatMap fun k => if k = i then X k else []) = [] := by
        refine List.flatMap_eq_nil_iff.2 fun k hk => ?_
        rw [if_neg]
        rintro rfl
        exact (List.nodup_cons.1 hL).1 hk
      rw [if_pos rfl, h', List.append_nil]
    · rw [if_neg hij, List.nil_append]
      refine flatMap_ite_eq_of_nodup X j L (List.nodup_cons.1 hL).2 ?_
      rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hij
      · exact h

/-- The choice between finitely many functions computed in polynomial time, by a value of a
finite type written as one letter that is itself computed in polynomial time. -/
theorem PolyTime.finCases {ι : Type} [Fintype ι] [PCode ι] (e : ι → Letter ι)
    (he : ∀ i : ι, enc i = [e i]) {c : α → ι} {f : ι → α → β} (hc : PolyTime c)
    (hf : ∀ i, PolyTime (f i)) : PolyTime fun a => f (c a) a := by
  classical
  obtain ⟨C, hC, hC'⟩ := hc
  choose G hG hG' using hf
  have he' : Function.Injective e := fun i j hij =>
    enc_injective ((he i).trans ((congrArg (fun x => [x]) hij).trans (he j).symm))
  -- the code of `c a`, followed by the codes of all the values `f i a`, marked by `i`
  let H : List (Letter α) → List (Letter ι ⊕ ι × Letter β) := fun w =>
    (C w).map Sum.inl ++ (Finset.univ.toList.flatMap fun i => (G i w).map fun y => Sum.inr (i, y))
  have hH : PolyFunOn (Set.range enc) H :=
    ((polyFun_map Sum.inl).comp_polyFunOn hC).append
      (PolyFunOn.flatMap_list (fun i w => (G i w).map fun y => Sum.inr (i, y))
        (fun i => (polyFun_map fun y => Sum.inr (i, y)).comp_polyFunOn (hG i)) _)
  -- the transducer that keeps the letters whose mark is the first letter
  let step : Option (Letter ι) → Letter ι ⊕ ι × Letter β → Option (Letter ι) × List (Letter β) :=
    fun q x => match x with
      | .inl z => (some z, [])
      | .inr (i, y) => (q, if q = some (e i) then [y] else [])
  have hS : PolyFun (fwdRun step (fun _ => []) none) := polyFun_fwdRun step (fun _ => []) none
  refine ⟨fun w => fwdRun step (fun _ => []) none (H w), hS.comp_polyFunOn hH, fun a => ?_⟩
  change fwdRun step (fun _ => []) none ((C (enc a)).map Sum.inl ++ _) = _
  rw [hC', he, List.map_cons, List.map_nil, List.singleton_append, fwdRun_cons]
  change [] ++ fwdRun step (fun _ => []) (some (e (c a))) _ = _
  rw [List.nil_append, fwdRun_of_fixed]
  · rw [List.append_nil, List.flatMap_assoc]
    have key : ∀ i, (((G i (enc a)).map fun y => (Sum.inr (i, y) : Letter ι ⊕ ι × Letter β)).flatMap
        fun x => (step (some (e (c a))) x).2) = if i = c a then G i (enc a) else [] := by
      intro i
      by_cases hi : i = c a
      · subst hi
        rw [if_pos rfl, List.flatMap_map]
        change ((G (c a) (enc a)).flatMap fun y =>
          if some (e (c a)) = some (e (c a)) then [y] else []) = _
        simp
      · rw [if_neg hi, List.flatMap_map]
        refine List.flatMap_eq_nil_iff.2 fun y _ => ?_
        change (if some (e (c a)) = some (e i) then [y] else []) = []
        rw [if_neg]
        exact fun h => hi (he' (Option.some.inj h)).symm
    rw [List.flatMap_congr fun i _ => key i,
      flatMap_ite_eq_of_nodup (fun i => G i (enc a)) (c a) _ (Finset.nodup_toList _)
        (Finset.mem_toList.2 (Finset.mem_univ _)), hG']
  · intro x hx
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rfl

/-- The choice between two functions computed in polynomial time, by a truth value computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.bif {c : α → Bool} {f g : α → β} (hc : PolyTime c) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => cond (c a) (f a) (g a) :=
  PolyTime.finCases (ι := Bool) (fun b => b) (fun _ => rfl)
    (f := fun b a => _root_.cond b (f a) (g a)) hc fun b => by cases b <;> assumption

/-- The choice between two functions computed in polynomial time, by a decidable condition whose
truth value is computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.ite {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyTime fun a => decide (p a)) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => if p a then f a else g a :=
  (PolyTime.bif hp hf hg).congr fun a => by by_cases h : p a <;> simp [h]

/-- Every function on a finite type written as one letter is computed in polynomial time. -/
theorem PolyTime.of_fintype {ι : Type} [Fintype ι] [PCode ι] (e : ι → Letter ι)
    (he : ∀ i : ι, enc i = [e i]) (f : ι → β) : PolyTime f :=
  PolyTime.finCases e he (f := fun i _ => f i) polyTime_id fun i => polyTime_const (f i)

/-- Every function on truth values is computed in polynomial time. -/
theorem PolyTime.of_bool (f : Bool → β) : PolyTime f :=
  PolyTime.of_fintype (fun b => b) (fun _ => rfl) f

/-- Every function on the numbers below `n` is computed in polynomial time. -/
theorem PolyTime.of_fin {n : ℕ} (f : Fin n → β) : PolyTime f :=
  PolyTime.of_fintype (fun b => b) (fun _ => rfl) f

/-- The negation of a truth value computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.bnot {c : α → Bool} (hc : PolyTime c) : PolyTime fun a => !c a :=
  (PolyTime.of_bool fun b => !b).comp hc

/-- The conjunction of two truth values computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.band {c d : α → Bool} (hc : PolyTime c) (hd : PolyTime d) :
    PolyTime fun a => c a && d a :=
  (PolyTime.bif hc hd (polyTime_const false)).congr fun a => by cases c a <;> rfl

/-- The value of an option, or a default, is computed in polynomial time. -/
theorem polyTime_getD : PolyTime fun p : Option α × α => p.1.getD p.2 := by
  -- the state says whether the option holds a value
  let step : Bool → Option (Letter α) ⊕ Letter α → Bool × List (Letter α) := fun q x =>
    match x with
    | .inl Option.none => (true, [])
    | .inl (Option.some y) => (q, [y])
    | .inr y => (q, if q then [] else [y])
  refine PolyTime.of_polyFun (polyFun_fwdRun step (fun _ => []) false) fun p => ?_
  obtain ⟨o, d⟩ := p
  cases o with
  | none =>
    change fwdRun step _ false (([] : List (Option (Letter α))).map Sum.inl ++
      (enc d).map Sum.inr) = enc d
    rw [List.map_nil, List.nil_append, fwdRun_of_fixed _ _ _ _ fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rfl]
    rw [List.append_nil, List.flatMap_map]
    change ((enc d).flatMap fun y => [y]) = enc d
    simp
  | some a =>
    change fwdRun step _ false ((none :: (enc a).map Option.some).map Sum.inl ++
      (enc d).map Sum.inr) = enc a
    rw [List.map_cons, List.cons_append, fwdRun_cons]
    change [] ++ fwdRun step _ true _ = _
    rw [List.nil_append, fwdRun_of_fixed _ _ _ _ fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
        rfl
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        rfl]
    rw [List.append_nil, List.flatMap_append, List.flatMap_map, List.flatMap_map,
      List.flatMap_map]
    change ((enc a).flatMap fun y => [y]) ++ ((enc d).flatMap fun _ => []) = enc a
    simp

/-- The value of an option computed in polynomial time, or a default computed in polynomial
time. -/
@[fun_prop]
theorem PolyTime.getD {f : α → Option β} {g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).getD (g a) :=
  polyTime_getD.comp (hf.prodMk hg)

end Complexity
