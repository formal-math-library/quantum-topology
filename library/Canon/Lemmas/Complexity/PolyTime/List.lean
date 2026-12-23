import Canon.Lemmas.Complexity.PolyTime.Cases

/-!
# Lists and bounded loops computed in polynomial time

The first functions on lists (the list with a new first member, the first member, the rest, the
test for the empty list, concatenation, the length as a list of units) are computed by
transducers on the codes. A function repeated a number of times that is given in unary
(`Complexity.PolyTime.iterate`) is computed in polynomial time as long as the sizes of the
intermediate values are polynomially bounded; so is the left fold of a list
(`Complexity.PolyTime.foldl`).
-/

namespace Complexity

open PCode

/-- One round of a loop on states made of a counter, a parameter and a value: if the counter is
not empty, one unit is taken off and the function is applied to the value. -/
def loopBody {γ α : Type} (f : γ → α → α) (s : List Unit × γ × α) : List Unit × γ × α :=
  bif s.1.isEmpty then s else (s.1.tail, s.2.1, f s.2.1 s.2.2)

/-- The rounds of a loop: the counter goes down to zero, and the function is applied once for
each unit taken off. -/
theorem loopBody_iterate {γ α : Type} (f : γ → α → α) (c : γ) (a : α) (k i : ℕ) :
    (loopBody f)^[i] (List.replicate k (), c, a) =
      (List.replicate (k - i) (), c, (f c)^[min i k] a) := by
  induction i generalizing k a with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases k with
    | zero =>
      have h : loopBody f (List.replicate 0 (), c, a) = (List.replicate 0 (), c, a) := rfl
      rw [h, ih]
      simp
    | succ k =>
      have h : loopBody f (List.replicate (k + 1) (), c, a) = (List.replicate k (), c, f c a) :=
        rfl
      rw [h, ih, Nat.add_sub_add_right, Nat.add_min_add_right, Function.iterate_succ_apply]

variable {α β γ δ : Type} [PCode α] [PCode β] [PCode γ] [PCode δ]

section Transducer

variable {A B Q : Type} (step : Q → A → Q × List B) (out : Q → List B)

/-- In a state that no letter changes and in which nothing is written, a transducer writes
nothing. -/
theorem fwdRun_of_sink (q : Q) (w : List A) (h : ∀ a, step q a = (q, [])) (hq : out q = []) :
    fwdRun step out q w = [] := by
  rw [fwdRun_of_fixed step out q w fun a _ => by rw [h a], hq, List.append_nil]
  exact List.flatMap_eq_nil_iff.2 fun a _ => by rw [h a]

/-- In a state that no letter changes and in which every letter is copied, a transducer copies
the word. -/
theorem fwdRun_of_copy {A Q : Type} (step : Q → A → Q × List A) (out : Q → List A) (q : Q)
    (w : List A) (h : ∀ a, step q a = (q, [a])) (hq : out q = []) :
    fwdRun step out q w = w := by
  rw [fwdRun_of_fixed step out q w fun a _ => by rw [h a], hq, List.append_nil]
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.flatMap_cons, ih, h a]; rfl

end Transducer

/-- The size of a pair is the sum of the sizes of its components. -/
theorem size_prod (p : α × β) : size p = size p.1 + size p.2 := by
  change ((enc p.1).map Sum.inl ++ (enc p.2).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]
  rfl

/-- The size of the empty list is zero. -/
theorem size_nil : size ([] : List α) = 0 :=
  rfl

/-- The size of a list with a new first member. -/
theorem size_cons (a : α) (l : List α) : size (a :: l) = size a + size l + 1 := by
  change (none :: ((enc a).map some ++ encList l)).length = _
  rw [List.length_cons, List.length_append, List.length_map]
  rfl

/-- The size of a concatenation. -/
theorem size_append (l l' : List α) : size (l ++ l') = size l + size l' := by
  change (encList (l ++ l')).length = _
  rw [encList_append, List.length_append]
  rfl

/-- A list has at most as many members as its size. -/
theorem length_le_size (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => rw [size_cons, List.length_cons]; omega

/-- A member of a list is at most as large as the list. -/
theorem size_le_of_mem {a : α} {l : List α} (h : a ∈ l) : size a ≤ size l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [size_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

/-- The first members of a list are at most as large as the list. -/
theorem size_take_le (l : List α) (i : ℕ) : size (l.take i) ≤ size l := by
  have h := size_append (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  omega

/-- The last members of a list are at most as large as the list. -/
theorem size_drop_le (l : List α) (i : ℕ) : size (l.drop i) ≤ size l := by
  have h := size_append (l.take i) (l.drop i)
  rw [List.take_append_drop] at h
  omega

/-- The code of a list of units: one separator for each member. -/
theorem enc_replicate_unit (k : ℕ) :
    enc (List.replicate k ()) = List.replicate k (none : Option Empty) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (none : Option Empty) ::
      (([] : List Empty).map some ++ encList (List.replicate k ())) = _
    rw [List.map_nil, List.nil_append]
    exact congrArg (none :: ·) ih

/-- The size of a list of units is its length. -/
theorem size_replicate_unit (k : ℕ) : size (List.replicate k ()) = k := by
  change (enc (List.replicate k ())).length = k
  rw [enc_replicate_unit, List.length_replicate]

/-- The list with a new first member is computed in polynomial time. -/
theorem polyTime_cons : PolyTime fun p : α × List α => p.1 :: p.2 :=
  PolyTime.of_polyFunOn
    (((polyFun_const (Γ₀ := Letter (α × List α)) ([none] : List (Option (Letter α)))).polyFunOn
      _).append ((polyFun_map (Sum.elim some fun x => x)).polyFunOn _)) fun p => by
    change [none] ++ ((enc p.1).map Sum.inl ++ (encList p.2).map Sum.inr).map
      (Sum.elim some fun x => x) = none :: ((enc p.1).map some ++ encList p.2)
    simp

/-- A list with a new first member, both computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.cons {f : α → β} {g : α → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a :: g a :=
  polyTime_cons.comp (hf.prodMk hg)

/-- The first member of a list, if any, is computed in polynomial time. -/
theorem polyTime_head? : PolyTime (List.head? : List α → Option α) := by
  -- the state counts the separators that have been read, up to two
  let step : Fin 3 → Option (Letter α) → Fin 3 × List (Option (Letter α)) := fun q x =>
    match q, x with
    | 0, Option.none => (1, [none])
    | 0, Option.some _ => (0, [])
    | 1, Option.none => (2, [])
    | 1, Option.some y => (1, [some y])
    | 2, _ => (2, [])
  refine PolyTime.of_polyFun (polyFun_fwdRun step (fun _ => []) 0) fun l => ?_
  cases l with
  | nil => rfl
  | cons a l =>
    change fwdRun step _ 0 (none :: ((enc a).map some ++ encList l)) = none :: (enc a).map some
    rw [fwdRun_cons]
    change [none] ++ fwdRun step _ 1 _ = _
    rw [fwdRun_append_of_fixed _ _ _ _ _ fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rfl]
    have h₁ : ((enc a).map some).flatMap (fun x => (step 1 x).2) = (enc a).map some := by
      rw [List.flatMap_map]
      change ((enc a).flatMap fun y => [some y]) = _
      induction enc a with
      | nil => rfl
      | cons y w ih => rw [List.flatMap_cons, ih]; rfl
    have h₂ : fwdRun step (fun _ => []) 1 (encList l) = [] := by
      cases l with
      | nil => rfl
      | cons b l =>
        change fwdRun step _ 1 (none :: _) = []
        rw [fwdRun_cons]
        change [] ++ fwdRun step _ 2 _ = _
        rw [List.nil_append]
        exact fwdRun_of_sink _ _ _ _ (fun _ => rfl) rfl
    rw [h₁, h₂, List.append_nil]
    rfl

/-- The first member, if any, of a list computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.head? {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).head? :=
  polyTime_head?.comp hf

/-- The rest of a list is computed in polynomial time. -/
theorem polyTime_tail : PolyTime (List.tail : List α → List α) := by
  -- the state counts the separators that have been read, up to two
  let step : Fin 3 → Option (Letter α) → Fin 3 × List (Option (Letter α)) := fun q x =>
    match q, x with
    | 0, Option.none => (1, [])
    | 0, Option.some _ => (0, [])
    | 1, Option.none => (2, [none])
    | 1, Option.some _ => (1, [])
    | 2, y => (2, [y])
  refine PolyTime.of_polyFun (polyFun_fwdRun step (fun _ => []) 0) fun l => ?_
  cases l with
  | nil => rfl
  | cons a l =>
    change fwdRun step _ 0 (none :: ((enc a).map some ++ encList l)) = encList l
    rw [fwdRun_cons]
    change [] ++ fwdRun step _ 1 _ = _
    rw [List.nil_append, fwdRun_append_of_fixed _ _ _ _ _ fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rfl]
    have h₁ : ((enc a).map some).flatMap (fun x => (step 1 x).2) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rfl
    have h₂ : fwdRun step (fun _ => []) 1 (encList l) = encList l := by
      cases l with
      | nil => rfl
      | cons b l =>
        change fwdRun step _ 1 (none :: _) = none :: _
        rw [fwdRun_cons]
        change [none] ++ fwdRun step _ 2 _ = _
        rw [fwdRun_of_copy _ _ _ _ (fun _ => rfl) rfl]
        rfl
    rw [h₁, h₂, List.nil_append]

/-- The rest of a list computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.tail {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).tail :=
  polyTime_tail.comp hf

/-- Whether a list is empty is computed in polynomial time. -/
theorem polyTime_isEmpty : PolyTime (List.isEmpty : List α → Bool) := by
  let step : Bool → Option (Letter α) → Bool × List Bool := fun q _ =>
    (true, if q then [] else [false])
  refine PolyTime.of_polyFun (polyFun_fwdRun step (fun q => if q then [] else [true]) false)
    fun l => ?_
  cases l with
  | nil => rfl
  | cons a l =>
    change fwdRun step _ false (none :: _) = [false]
    rw [fwdRun_cons]
    change [false] ++ fwdRun step _ true _ = _
    rw [fwdRun_of_sink _ _ _ _ (fun _ => rfl) rfl]
    rfl

/-- Whether a list computed in polynomial time is empty. -/
@[fun_prop]
theorem PolyTime.isEmpty {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).isEmpty :=
  polyTime_isEmpty.comp hf

/-- The concatenation of two lists is computed in polynomial time. -/
theorem polyTime_append : PolyTime fun p : List α × List α => p.1 ++ p.2 :=
  PolyTime.of_polyFun (polyFun_map (Sum.elim (fun x => x) fun x => x)) fun p => by
    change ((encList p.1).map Sum.inl ++ (encList p.2).map Sum.inr).map
      (Sum.elim (fun x => x) fun x => x) = encList (p.1 ++ p.2)
    simp

/-- The concatenation of two lists computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.append {f g : α → List β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a ++ g a :=
  polyTime_append.comp (hf.prodMk hg)

/-- The length of a list, as a list of units, is computed in polynomial time. -/
theorem polyTime_length : PolyTime fun l : List α => List.replicate l.length () := by
  refine PolyTime.of_polyFun (polyFun_filterMap fun x : Option (Letter α) =>
    if x = none then some (none : Option Empty) else none) fun l => ?_
  rw [enc_replicate_unit]
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h₁ : ((enc a).map some).filterMap (fun x : Option (Letter α) =>
        if x = none then some (none : Option Empty) else none) = [] := by
      refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp
    change (none :: ((enc a).map some ++ encList l)).filterMap (fun x : Option (Letter α) =>
        if x = none then some (none : Option Empty) else none) = _
    rw [List.filterMap_cons_some (b := (none : Option Empty)) (by simp), List.filterMap_append,
      h₁, List.nil_append, List.length_cons, List.replicate_succ]
    exact congrArg (none :: ·) ih

/-- The length, as a list of units, of a list computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.length {f : α → List β} (hf : PolyTime f) :
    PolyTime fun a => List.replicate (f a).length () :=
  polyTime_length.comp hf

section Iterate

/-- The code of a state of a loop starts with a separator exactly when the counter is not
empty. -/
theorem head?_enc_loopState (k : ℕ) (x : γ × α) :
    (enc (List.replicate k (), x)).head? = some (Sum.inl none) ↔ k ≠ 0 := by
  change ((enc (List.replicate k ())).map Sum.inl ++ (enc x).map Sum.inr).head? = _ ↔ _
  rw [enc_replicate_unit]
  cases k with
  | zero =>
    rw [List.replicate_zero, List.map_nil, List.nil_append]
    constructor
    · intro h
      cases hx : enc x with
      | nil => rw [hx] at h; cases h
      | cons y w => rw [hx] at h; cases h
    · exact fun h => absurd rfl h
  | succ k => exact ⟨fun _ => Nat.succ_ne_zero k, fun _ => rfl⟩

/-- A function computed in polynomial time, applied a number of times that is computed in
polynomial time in unary, is computed in polynomial time when the sizes of the intermediate
values are polynomially bounded. -/
theorem PolyTime.iterate {f : γ → α → α} {init : γ → α} {n : γ → ℕ}
    (hf : PolyTime fun p : γ × α => f p.1 p.2) (hinit : PolyTime init)
    (hn : PolyTime fun c => List.replicate (n c) ()) (q : Polynomial ℕ)
    (hq : ∀ c, ∀ i ≤ n c, size ((f c)^[i] (init c)) ≤ q.eval (size c)) :
    PolyTime fun c => (f c)^[n c] (init c) := by
  classical
  have hbody : PolyTime (loopBody f) := by
    unfold loopBody
    fun_prop
  have hstart : PolyTime fun c => (List.replicate (n c) (), c, init c) := by fun_prop
  have hproj : PolyTime fun s : List Unit × γ × α => s.2.2 := by fun_prop
  obtain ⟨B, hB, hB'⟩ := hbody
  obtain ⟨I, hI, hI'⟩ := hstart
  obtain ⟨P, hP, hP'⟩ := hproj
  -- the rounds on codes
  have hiter : ∀ (i : ℕ) (s : List Unit × γ × α), B^[i] (enc s) = enc ((loopBody f)^[i] s) := by
    intro i
    induction i with
    | zero => exact fun s => rfl
    | succ i ih =>
      intro s
      rw [Function.iterate_succ_apply, hB', ih, ← Function.iterate_succ_apply]
  obtain ⟨M, p, hM⟩ := hB
  let ok : Option (Letter (List Unit × γ × α)) → Bool := fun o =>
    decide (o ≠ some (Sum.inl none))
  let Q : Polynomial ℕ := Polynomial.X + q
  -- the sizes of the states
  have hsize : ∀ c i, (B^[i] (enc (List.replicate (n c) (), c, init c))).length ≤
      Q.eval (enc (List.replicate (n c) (), c, init c)).length := by
    intro c i
    rw [hiter, loopBody_iterate]
    change size (List.replicate (n c - i) (), c, (f c)^[min i (n c)] (init c)) ≤
      Q.eval (size (List.replicate (n c) (), c, init c))
    rw [size_prod, size_prod, size_prod, size_prod, size_replicate_unit, size_replicate_unit]
    have h₁ := hq c (min i (n c)) (min_le_right _ _)
    have h₂ : q.eval (size c) ≤ q.eval (n c + (size c + size (init c))) :=
      q.eval_mono_nat (by omega)
    simp only [Q, Polynomial.eval_add, Polynomial.eval_X]
    omega
  -- the machine of the loop
  have hloop : ∃ (M' : Turing.TM2ComputableAux (Letter (List Unit × γ × α))
      (Letter (List Unit × γ × α))) (p' : Polynomial ℕ), ∀ c,
      OutputsWithin M' (enc (List.replicate (n c) (), c, init c))
        (enc (([] : List Unit), c, (f c)^[n c] (init c)))
        (p'.eval (enc (List.replicate (n c) (), c, init c)).length) := by
    refine ⟨M.loop ok, (Polynomial.X + 1) * (p.comp Q + 2 * Q + 3), fun c => ?_⟩
    set w := enc (List.replicate (n c) (), c, init c) with hw
    have hres : B^[n c - 1 + 1] w = enc (([] : List Unit), c, (f c)^[n c] (init c)) := by
      rw [hw, hiter, loopBody_iterate]
      have h₁ : n c - (n c - 1 + 1) = 0 := by omega
      have h₂ : min (n c - 1 + 1) (n c) = n c := by omega
      rw [h₁, h₂]
      rfl
    rw [← hres]
    have hrun : ∀ i ≤ n c - 1, OutputsWithin M (B^[i] w) (B^[i + 1] w)
        ((p.comp Q).eval w.length) := by
      intro i _
      rw [Function.iterate_succ_apply']
      refine (hM _ ?_).of_le (Polynomial.eval_le_eval_comp_nat p Q (hsize c i))
      rw [hw, hiter]
      exact ⟨_, rfl⟩
    have hgo : ∀ i < n c - 1, ok (B^[i + 1] w).head? = false := by
      intro i hi
      rw [hw, hiter, loopBody_iterate]
      have : (enc (List.replicate (n c - (i + 1)) (), c,
          (f c)^[min (i + 1) (n c)] (init c))).head? = some (Sum.inl none) :=
        (head?_enc_loopState _ _).2 (by omega)
      simp [ok, this]
    have hok : ok (B^[n c - 1 + 1] w).head? = true := by
      rw [hw, hiter, loopBody_iterate]
      have : ¬ (enc (List.replicate (n c - (n c - 1 + 1)) (), c,
          (f c)^[min (n c - 1 + 1) (n c)] (init c))).head? = some (Sum.inl none) :=
        fun h => (head?_enc_loopState _ _).1 h (by omega)
      simp [ok, this]
    refine (outputsWithin_loop M ok B w (n c - 1) (Q.eval w.length) _ hrun hgo hok
      fun i _ => hsize c (i + 1)).of_le ?_
    have hlen : n c ≤ w.length := by
      change n c ≤ size (List.replicate (n c) (), c, init c)
      rw [size_prod, size_replicate_unit]
      exact Nat.le_add_right _ _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨g, hg, hgP⟩ := exists_polyFunOn_range
    (enc := fun c => enc (List.replicate (n c) (), c, init c))
    (val := fun c => enc (([] : List Unit), c, (f c)^[n c] (init c))) hloop
  refine ⟨fun w => P (g (I w)), hP.comp (hgP.comp hI ?_) ?_, fun c => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨c, (hI' c).symm⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨(([] : List Unit), c, (f c)^[n c] (init c)), ?_⟩
    simp only [hI', hg]
  · simp only [hI', hg, hP']

end Iterate

end Complexity
