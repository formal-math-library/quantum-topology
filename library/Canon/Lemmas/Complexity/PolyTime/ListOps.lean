import Canon.Lemmas.Complexity.PolyTime.List

/-!
# Folds and the usual functions on lists computed in polynomial time

The left fold of a list is a bounded loop on the pairs made of the rest of the list and the value
so far, so it is computed in polynomial time as long as the intermediate values have polynomial
size (`Complexity.PolyTime.foldl`); this holds in particular when each step adds at most a
polynomial amount to the size of the value (`Complexity.PolyTime.foldl_of_size_le_add`).

From the fold come, without any condition on sizes: the concatenation of the images of the
members (`Complexity.PolyTime.flatMap`), the image of a list (`Complexity.PolyTime.map`), the
members that pass a test (`Complexity.PolyTime.filter`), the mirror image
(`Complexity.PolyTime.reverse`), the pairs of members of two lists and the values of a function
on them (`Complexity.PolyTime.zip`, `Complexity.PolyTime.zipWith`), and the test of all members
(`Complexity.PolyTime.all`). The functions applied to the members may depend on the parameter: a
function `g : γ → α → β` of the parameter and a member is given as the function
`fun p : γ × α => g p.1 p.2` on pairs.

Numbers of members are given in unary, as a list of units or as the length of a list: the list
without its first `n` members (`Complexity.PolyTime.drop`), its first `n` members
(`Complexity.PolyTime.take`), its member at the place `n` (`Complexity.PolyTime.listGetD`) and
the list of `n` copies of a value (`Complexity.PolyTime.replicate`).
-/

namespace Complexity

open PCode

variable {α β γ δ : Type} [PCode α] [PCode β] [PCode γ] [PCode δ]

section Fold

/-- One round of a left fold, on the pairs made of the rest of the list and the value so far: the
first member of the rest, if any, is taken off and put into the value. The member `a₀` is a
default that is never used. -/
def foldBody {γ α β : Type} (f : γ → β → α → β) (a₀ : α) (c : γ) (s : List α × β) :
    List α × β :=
  bif s.1.isEmpty then s else (s.1.tail, f c s.2 (s.1.head?.getD a₀))

/-- The rounds of a left fold: after `i` rounds the first `i` members have been put into the
value. -/
theorem foldBody_iterate {γ α β : Type} (f : γ → β → α → β) (a₀ : α) (c : γ) (l : List α)
    (b : β) (i : ℕ) :
    (foldBody f a₀ c)^[i] (l, b) = (l.drop i, (l.take i).foldl (f c) b) := by
  induction i generalizing l b with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil =>
      have h : foldBody f a₀ c (([] : List α), b) = ([], b) := rfl
      rw [h, ih]
      simp
    | cons a l =>
      have h : foldBody f a₀ c (a :: l, b) = (l, f c b a) := rfl
      rw [h, ih]
      simp

/-- **The left fold of a list.** If `f`, as a function of the parameter, the value and a member,
the first value `init` and the list `l` are computed in polynomial time, and the values of the
fold along the beginnings of the list have polynomially bounded size, then the fold is computed
in polynomial time. -/
theorem PolyTime.foldl {f : γ → β → α → β} {init : γ → β} {l : γ → List α}
    (hf : PolyTime fun p : γ × β × α => f p.1 p.2.1 p.2.2) (hinit : PolyTime init)
    (hl : PolyTime l) (q : Polynomial ℕ)
    (hq : ∀ c, ∀ i ≤ (l c).length,
      size (((l c).take i).foldl (f c) (init c)) ≤ q.eval (size c)) :
    PolyTime fun c => (l c).foldl (f c) (init c) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · refine hinit.congr fun c => ?_
    cases h : l c with
    | nil => rfl
    | cons a _ => exact (hα.false a).elim
  · obtain ⟨ql, hql⟩ := hl.size_le
    have hbody : PolyTime fun p : γ × List α × β => foldBody f a₀ p.1 p.2 := by
      unfold foldBody
      fun_prop
    have hstart : PolyTime fun c => (l c, init c) := by fun_prop
    have hn : PolyTime fun c => List.replicate (l c).length () := by fun_prop
    have hiter := PolyTime.iterate (f := foldBody f a₀) (init := fun c => (l c, init c))
      (n := fun c => (l c).length) hbody hstart hn (ql + q) fun c i hi => by
        rw [foldBody_iterate, size_prod]
        have h₁ := size_drop_le (l c) i
        have h₂ := hql c
        have h₃ := hq c i hi
        simp only [Polynomial.eval_add]
        omega
    refine hiter.snd.congr fun c => ?_
    rw [foldBody_iterate, List.take_length]

omit [PCode α] in
/-- The size of a left fold whose steps add at most `r` to the size of the value. -/
theorem size_foldl_le {f : β → α → β} {r : ℕ} (l : List α)
    (h : ∀ b, ∀ a ∈ l, size (f b a) ≤ size b + r) (b : β) :
    size (l.foldl f b) ≤ size b + l.length * r := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, List.length_cons]
    have h₁ := ih (fun b a' ha' => h b a' (List.mem_cons_of_mem _ ha')) (f b a)
    have h₂ := h b a List.mem_cons_self
    have h₃ : (l.length + 1) * r = l.length * r + r := by ring
    omega

/-- **The left fold of a list whose steps add little.** If `f`, as a function of the parameter,
the value and a member, the first value `init` and the list `l` are computed in polynomial time,
and each step of the fold makes the value larger by at most a polynomial in the size of the
parameter, then the fold is computed in polynomial time. -/
theorem PolyTime.foldl_of_size_le_add {f : γ → β → α → β} {init : γ → β} {l : γ → List α}
    (hf : PolyTime fun p : γ × β × α => f p.1 p.2.1 p.2.2) (hinit : PolyTime init)
    (hl : PolyTime l) (r : Polynomial ℕ)
    (hr : ∀ c b, ∀ a ∈ l c, size (f c b a) ≤ size b + r.eval (size c)) :
    PolyTime fun c => (l c).foldl (f c) (init c) := by
  obtain ⟨ql, hql⟩ := hl.size_le
  obtain ⟨qi, hqi⟩ := hinit.size_le
  refine PolyTime.foldl hf hinit hl (qi + ql * r) fun c i _ => ?_
  have h₁ := size_foldl_le ((l c).take i) (f := f c) (r := r.eval (size c))
    (fun b a ha => hr c b a (List.mem_of_mem_take ha)) (init c)
  have h₂ : ((l c).take i).length ≤ ql.eval (size c) :=
    (List.length_take_le' i (l c)).trans ((length_le_size (l c)).trans (hql c))
  have h₃ := Nat.mul_le_mul_right (r.eval (size c)) h₂
  have h₄ := hqi c
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  omega

end Fold

section ListFunctions

/-- The concatenation of the images of the members of a list under a function of the parameter
and a member, both computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.flatMap {g : γ → α → List β} {l : γ → List α}
    (hg : PolyTime fun p : γ × α => g p.1 p.2) (hl : PolyTime l) :
    PolyTime fun c => (l c).flatMap (g c) := by
  obtain ⟨ql, hql⟩ := hl.size_le
  obtain ⟨qg, hqg⟩ := hg.size_le
  have hf : PolyTime fun p : γ × List β × α => p.2.1 ++ g p.1 p.2.2 := by fun_prop
  have h := PolyTime.foldl_of_size_le_add (f := fun c acc a => acc ++ g c a)
    (init := fun _ => ([] : List β)) hf (polyTime_const _) hl
    (qg.comp (Polynomial.X + ql)) fun c b a ha => by
      rw [size_append]
      have h₁ : size (g c a) ≤ qg.eval (size c + size a) := by
        have := hqg (c, a)
        rwa [size_prod] at this
      have h₂ : size c + size a ≤ (Polynomial.X + ql).eval (size c) := by
        have := (size_le_of_mem ha).trans (hql c)
        simp only [Polynomial.eval_add, Polynomial.eval_X]
        omega
      have h₃ := Polynomial.eval_le_eval_comp_nat qg (Polynomial.X + ql) h₂
      omega
  refine h.congr fun c => ?_
  rw [List.flatMap_eq_foldl]

/-- The image of a list under a function of the parameter and a member, both computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.map {g : γ → α → β} {l : γ → List α}
    (hg : PolyTime fun p : γ × α => g p.1 p.2) (hl : PolyTime l) :
    PolyTime fun c => (l c).map (g c) := by
  have h : PolyTime fun c => (l c).flatMap fun a => [g c a] :=
    PolyTime.flatMap (g := fun c a => [g c a]) (by fun_prop) hl
  refine h.congr fun c => ?_
  induction l c with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

/-- The members of a list that pass a test depending on the parameter, both computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.filter {p : γ → α → Bool} {l : γ → List α}
    (hp : PolyTime fun x : γ × α => p x.1 x.2) (hl : PolyTime l) :
    PolyTime fun c => (l c).filter (p c) := by
  have h : PolyTime fun c => (l c).flatMap fun a => bif p c a then [a] else [] :=
    PolyTime.flatMap (g := fun c a => bif p c a then [a] else []) (by fun_prop) hl
  refine h.congr fun c => ?_
  induction l c with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases p c a <;> rfl

/-- The mirror image of a list computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.reverse {l : γ → List α} (hl : PolyTime l) :
    PolyTime fun c => (l c).reverse := by
  obtain ⟨ql, hql⟩ := hl.size_le
  have hf : PolyTime fun p : γ × List α × α => p.2.2 :: p.2.1 := by fun_prop
  have h := PolyTime.foldl_of_size_le_add (f := fun (_ : γ) (acc : List α) a => a :: acc)
    (init := fun _ => ([] : List α)) hf (polyTime_const _) hl (ql + 1) fun c b a ha => by
      rw [size_cons]
      have := (size_le_of_mem ha).trans (hql c)
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      omega
  refine h.congr fun c => ?_
  have key : ∀ (m acc : List α), m.foldl (fun acc a => a :: acc) acc = m.reverse ++ acc := by
    intro m
    induction m with
    | nil => exact fun _ => rfl
    | cons a m ih => exact fun acc => by rw [List.foldl_cons, ih, List.reverse_cons,
        List.append_assoc, List.singleton_append]
  rw [key, List.append_nil]

end ListFunctions

section Index

/-- The mirror image of a list has the same size. -/
theorem size_reverse (l : List α) : size l.reverse = size l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, size_append, ih, size_cons, size_cons, size_nil]
    omega

/-- Taking the rest of a list `i` times drops its first `i` members. -/
theorem iterate_tail {α : Type} (l : List α) (i : ℕ) : List.tail^[i] l = l.drop i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, List.tail_drop]

/-- A list without its first `n` members, the number `n` being computed in unary: as a list of
units, or as the length of a list. -/
@[fun_prop]
theorem PolyTime.drop {l : γ → List α} {n : γ → ℕ} (hn : PolyTime fun c => List.replicate (n c) ())
    (hl : PolyTime l) : PolyTime fun c => (l c).drop (n c) := by
  obtain ⟨ql, hql⟩ := hl.size_le
  have hbody : PolyTime fun p : γ × List α => p.2.tail := by fun_prop
  have h := PolyTime.iterate (f := fun (_ : γ) (s : List α) => s.tail) (init := l) (n := n)
    hbody hl hn ql fun c i _ => by
      rw [iterate_tail]
      exact (size_drop_le (l c) i).trans (hql c)
  exact h.congr fun c => iterate_tail (l c) (n c)

/-- The member of a list at a place computed in unary, or a default value. -/
@[fun_prop]
theorem PolyTime.listGetD {l : γ → List α} {n : γ → ℕ} {d : γ → α}
    (hl : PolyTime l) (hn : PolyTime fun c => List.replicate (n c) ()) (hd : PolyTime d) :
    PolyTime fun c => (l c).getD (n c) (d c) := by
  have h : PolyTime fun c => ((l c).drop (n c)).head?.getD (d c) := by fun_prop
  refine h.congr fun c => ?_
  rw [List.head?_drop, List.getD_eq_getElem?_getD]

/-- The list of `n` copies of a value, the number `n` being computed in unary. -/
@[fun_prop]
theorem PolyTime.replicate {n : γ → ℕ} {a : γ → α}
    (hn : PolyTime fun c => List.replicate (n c) ()) (ha : PolyTime a) :
    PolyTime fun c => List.replicate (n c) (a c) := by
  have h : PolyTime fun c => (List.replicate (n c) ()).map fun _ => a c :=
    PolyTime.map (g := fun c (_ : Unit) => a c) (by fun_prop) hn
  exact h.congr fun c => List.map_replicate

end Index

section Zip

/-- One round of the pairing of two lists, on the pairs made of the rest of the second list and
the mirror image of the pairs so far: a member of the first list is paired with the first member
of the rest, if any. The member `b₀` is a default that is never used. -/
def zipBody {α β : Type} (b₀ : β) (s : List β × List (α × β)) (a : α) : List β × List (α × β) :=
  bif s.1.isEmpty then s else (s.1.tail, (a, s.1.head?.getD b₀) :: s.2)

/-- The rounds of the pairing of two lists. -/
theorem foldl_zipBody {α β : Type} (b₀ : β) (l₁ : List α) (l₂ : List β)
    (acc : List (α × β)) :
    l₁.foldl (zipBody b₀) (l₂, acc) = (l₂.drop l₁.length, (l₁.zip l₂).reverse ++ acc) := by
  induction l₁ generalizing l₂ acc with
  | nil => rfl
  | cons a l₁ ih =>
    rw [List.foldl_cons]
    cases l₂ with
    | nil =>
      have h : zipBody b₀ (([] : List β), acc) a = ([], acc) := rfl
      rw [h, ih]
      simp
    | cons b l₂ =>
      have h : zipBody b₀ (b :: l₂, acc) a = (l₂, (a, b) :: acc) := rfl
      rw [h, ih]
      simp

/-- The list of pairs of two lists is at most as large as the two lists together. -/
theorem size_zip_le (l₁ : List α) (l₂ : List β) : size (l₁.zip l₂) ≤ size l₁ + size l₂ := by
  induction l₁ generalizing l₂ with
  | nil => rw [List.zip_nil_left, size_nil]; exact Nat.zero_le _
  | cons a l₁ ih =>
    cases l₂ with
    | nil => rw [List.zip_nil_right, size_nil]; exact Nat.zero_le _
    | cons b l₂ =>
      have hp : size (a, b) = size a + size b := size_prod (a, b)
      rw [List.zip_cons_cons, size_cons, size_cons, size_cons, hp]
      have := ih l₂
      omega

/-- The list of pairs of the members of two lists computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.zip {l₁ : γ → List α} {l₂ : γ → List β} (h₁ : PolyTime l₁)
    (h₂ : PolyTime l₂) : PolyTime fun c => (l₁ c).zip (l₂ c) := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · refine (polyTime_const ([] : List (α × β))).congr fun c => ?_
    cases h : l₂ c with
    | nil => rw [List.zip_nil_right]
    | cons b _ => exact (hβ.false b).elim
  · obtain ⟨q₁, hq₁⟩ := h₁.size_le
    obtain ⟨q₂, hq₂⟩ := h₂.size_le
    have hf : PolyTime fun p : γ × (List β × List (α × β)) × α => zipBody b₀ p.2.1 p.2.2 := by
      unfold zipBody
      fun_prop
    have hinit : PolyTime fun c => (l₂ c, ([] : List (α × β))) := by fun_prop
    have h := PolyTime.foldl (f := fun (_ : γ) s a => zipBody b₀ s a)
      (init := fun c => (l₂ c, ([] : List (α × β)))) hf hinit h₁ (q₂ + (q₁ + q₂))
      fun c i _ => by
        rw [foldl_zipBody, size_prod, List.append_nil, size_reverse]
        have e₁ := size_drop_le (l₂ c) ((l₁ c).take i).length
        have e₂ := size_zip_le ((l₁ c).take i) (l₂ c)
        have e₃ := size_take_le (l₁ c) i
        have e₄ := hq₁ c
        have e₅ := hq₂ c
        simp only [Polynomial.eval_add]
        omega
    have h' : PolyTime fun c => ((l₁ c).foldl (zipBody b₀) (l₂ c, [])).2.reverse := by
      fun_prop
    refine h'.congr fun c => ?_
    rw [foldl_zipBody, List.append_nil, List.reverse_reverse]

/-- The list of the values of a function of the parameter and two members on the members of two
lists, taken in pairs; all computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.zipWith {g : γ → α → β → δ} {l₁ : γ → List α} {l₂ : γ → List β}
    (hg : PolyTime fun p : γ × α × β => g p.1 p.2.1 p.2.2) (h₁ : PolyTime l₁)
    (h₂ : PolyTime l₂) : PolyTime fun c => List.zipWith (g c) (l₁ c) (l₂ c) := by
  have h : PolyTime fun c => ((l₁ c).zip (l₂ c)).map fun p => g c p.1 p.2 := by fun_prop
  refine h.congr fun c => ?_
  rw [List.zip_eq_zipWith, List.map_zipWith]

/-- The first `n` members of a list, the number `n` being computed in unary: as a list of units,
or as the length of a list. -/
@[fun_prop]
theorem PolyTime.take {l : γ → List α} {n : γ → ℕ}
    (hn : PolyTime fun c => List.replicate (n c) ()) (hl : PolyTime l) :
    PolyTime fun c => (l c).take (n c) := by
  have h : PolyTime fun c => List.zipWith (fun a (_ : Unit) => a) (l c)
      (List.replicate (n c) ()) :=
    PolyTime.zipWith (g := fun (_ : γ) a (_ : Unit) => a) (by fun_prop) hl hn
  refine h.congr fun c => ?_
  generalize l c = m
  generalize n c = k
  induction m generalizing k with
  | nil => simp
  | cons a m ih =>
    cases k with
    | zero => simp
    | succ k => rw [List.replicate_succ, List.zipWith_cons_cons, ih, List.take_succ_cons]

end Zip

section Tests

/-- Whether every member of a list passes a test depending on the parameter, both computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.all {p : γ → α → Bool} {l : γ → List α}
    (hp : PolyTime fun x : γ × α => p x.1 x.2) (hl : PolyTime l) :
    PolyTime fun c => (l c).all (p c) := by
  have h : PolyTime fun c => ((l c).filter fun a => !p c a).isEmpty := by fun_prop
  refine h.congr fun c => ?_
  induction l c with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.all_cons, ← ih]
    cases p c a <;> rfl

end Tests

end Complexity
