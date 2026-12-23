/-
Diagrams that reverse three neighbouring red colours.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Orders

/-!
# Three red colours reversed

Let `a`, `b`, `c` be neighbours in an order of the red colours.  A diagram from a list of colours
in the order with these three reversed to a list in the order itself is a combination of diagrams
through lists in which `a`, `b`, `c` stand next to each other in this order: a strand at an end
that is none of the three is taken off, and otherwise a black strand next to the first or the last
red one is brought to the end by one crossing.

## Main definitions

* `FloerLinks.Webster.tripleLists`: the lists with the three colours next to each other.
* `FloerLinks.Webster.throughTriple`: the combinations of diagrams through such lists.

## Main results

* `FloerLinks.Webster.mul_mul_mem_throughTriple`: every diagram between the two orders is one.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster

variable {I : Type u}

/-- The lists of `n` colours in which `a`, `b`, `c` stand next to each other, the colours of `S`
before them in the order `l₁` and those behind them in the order `l₂`. -/
def tripleLists (S : Set I) (l₁ : List I) (a b c : I) (l₂ : List I) (n : ℕ) : Set (List I) :=
  {z | z.length = n ∧ ∃ u₁ u₂, z = u₁ ++ a :: b :: c :: u₂ ∧ u₁ ∈ orderLists S l₁ ∧
    u₂ ∈ orderLists S l₂}

variable {S : Set I} {l₁ l₂ σ : List I} {a b c d : I}

/-- Reversing a list reverses its order. -/
theorem reverse_mem_orderLists {L : List I} (h : L ∈ orderLists S σ) :
    L.reverse ∈ orderLists S σ.reverse := by
  rw [mem_orderLists, List.filter_reverse, h]

/-- The colours of an order are red. -/
theorem mem_of_mem_orderLists {L : List I} (h : L ∈ orderLists S σ) {x : I} (hx : x ∈ σ) :
    x ∈ S ∧ x ∈ L := by
  rw [← h, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.symm

/-- The reversed order has no repetitions. -/
theorem nodup_reverse_triple (h : (l₁ ++ a :: b :: c :: l₂).Nodup) :
    (l₂.reverse ++ c :: b :: a :: l₁.reverse).Nodup := by
  simpa using List.nodup_reverse.2 h

/-- A strand at the right end, none of the three, is taken off both lists. -/
theorem exists_peel {s t : List I} {p : ℕ} (hs : s ++ [d] ∈ orderLists S (l₁ ++ a :: b :: c :: l₂))
    (ht : t ∈ orderLists S (l₁ ++ c :: b :: a :: l₂))
    (hnd : (l₁ ++ a :: b :: c :: l₂).Nodup) (hd : d ≠ c) (hp : t[p]? = some d) :
    ∃ l₂', (l₁ ++ a :: b :: c :: l₂').Nodup ∧ s ∈ orderLists S (l₁ ++ a :: b :: c :: l₂') ∧
      t.eraseIdx p ∈ orderLists S (l₁ ++ c :: b :: a :: l₂') ∧
      ∀ u ∈ orderLists S l₂', u ++ [d] ∈ orderLists S l₂ := by
  by_cases hS : d ∈ S
  swap
  · refine ⟨l₂, hnd, ?_, eraseIdx_mem_orderLists ht hS hp, fun u hu => ?_⟩
    · simpa [mem_orderLists, hS] using hs
    · simpa [mem_orderLists, hS] using hu
  have hs' : s.filter (fun x => decide (x ∈ S)) ++ [d] = l₁ ++ a :: b :: c :: l₂ := by
    simpa [mem_orderLists, hS] using hs
  rcases l₂.eq_nil_or_concat' with rfl | ⟨l₂', e, rfl⟩
  · rw [show l₁ ++ [a, b, c] = (l₁ ++ [a, b]) ++ [c] by simp] at hs'
    exact absurd (List.append_inj' hs' rfl).2 (by simpa using hd)
  rw [show l₁ ++ a :: b :: c :: (l₂' ++ [e]) = (l₁ ++ a :: b :: c :: l₂') ++ [e] by simp] at hs' hnd
  obtain ⟨hs'', he⟩ := List.append_inj' hs' rfl
  obtain rfl : d = e := by simpa using he
  refine ⟨l₂', hnd.of_append_left, hs'', ?_, fun u hu => ?_⟩
  · have hperm : (l₁ ++ c :: b :: a :: l₂').Perm (l₁ ++ a :: b :: c :: l₂') :=
      (((List.Perm.swap b c _).trans ((List.Perm.swap a c _).cons b)).trans
        (List.Perm.swap a b _)).append_left l₁
    rw [show l₁ ++ c :: b :: a :: (l₂' ++ [d]) = (l₁ ++ c :: b :: a :: l₂') ++ [d] by simp] at ht
    have hnd' : ((l₁ ++ c :: b :: a :: l₂') ++ [d]).Nodup :=
      (hperm.append_right [d]).nodup_iff.2 hnd
    have h := eraseIdx_mem_orderLists_erase ht hnd' hS hp
    rwa [List.erase_append_right _ fun hm => (List.nodup_append.1 hnd').2.2 d hm d (by simp) rfl,
      List.erase_cons_head, List.append_nil] at h
  · rw [mem_orderLists] at hu ⊢
    simp [hu, hS]

variable [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k}

variable (P) in
/-- The combinations of diagrams through lists with the three colours next to each other. -/
def throughTriple (S : Set I) (l₁ : List I) (a b c : I) (l₂ : List I) (n : ℕ) :
    AddSubgroup (SizeAlgebra P n) :=
  AddSubgroup.closure {y | ∃ u v, ∃ z ∈ tripleLists S l₁ a b c l₂ n, y = u * E P z * v}

variable {n : ℕ}

omit [Fintype I] in
/-- An additive map that keeps such diagrams keeps their combinations. -/
theorem map_mem_throughTriple {N : ℕ} {m₁ m₂ : List I} {a' b' c' : I}
    (f : SizeAlgebra P n →+ SizeAlgebra P N)
    (h : ∀ u v, ∀ z ∈ tripleLists S l₁ a b c l₂ n,
      f (u * E P z * v) ∈ throughTriple P S m₁ a' b' c' m₂ N)
    {y : SizeAlgebra P n} (hy : y ∈ throughTriple P S l₁ a b c l₂ n) :
    f y ∈ throughTriple P S m₁ a' b' c' m₂ N := by
  suffices h' : throughTriple P S l₁ a b c l₂ n ≤
      (throughTriple P S m₁ a' b' c' m₂ N).comap f from h' hy
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨u, v, z, hz, rfl⟩
  exact h u v z hz

/-- The combinations form an ideal. -/
theorem mul_mul_mem_of_mem_throughTriple (r r' : SizeAlgebra P n) {y : SizeAlgebra P n}
    (hy : y ∈ throughTriple P S l₁ a b c l₂ n) : r * y * r' ∈ throughTriple P S l₁ a b c l₂ n :=
  map_mem_throughTriple ((AddMonoidHom.mulRight r').comp (AddMonoidHom.mulLeft r))
    (fun u v z hz => AddSubgroup.subset_closure
      ⟨r * u, v * r', z, hz, by simp [mul_assoc]⟩) hy

/-- A strand added at the right end keeps the three next to each other. -/
theorem mul_addLast_mul_mem_throughTriple {l₂' : List I} (w w' : SizeAlgebra P (n + 1))
    (hd : ∀ u ∈ orderLists S l₂', u ++ [d] ∈ orderLists S l₂) {y : SizeAlgebra P n}
    (hy : y ∈ throughTriple P S l₁ a b c l₂' n) :
    w * addLast P n d y * w' ∈ throughTriple P S l₁ a b c l₂ (n + 1) := by
  refine map_mem_throughTriple ((AddMonoidHom.mulRight w').comp ((AddMonoidHom.mulLeft w).comp
    (addLast P n d : SizeAlgebra P n →+ SizeAlgebra P (n + 1)))) (fun u v z hz => ?_) hy
  obtain ⟨hz, u₁, u₂, rfl, h₁, h₂⟩ := hz
  refine AddSubgroup.subset_closure ⟨w * addLast P n d u, addLast P n d v * w',
    (u₁ ++ a :: b :: c :: u₂) ++ [d], ⟨by simp [← hz]; omega, u₁, u₂ ++ [d], by simp, h₁,
      hd u₂ h₂⟩, ?_⟩
  show w * addLast P n d _ * w' = _
  rw [map_mul, map_mul, addLast_E d hz]
  simp only [mul_assoc]

/-- The flip from left to right turns the three colours around. -/
theorem flipSize_mem_throughTriple {y : SizeAlgebra P n}
    (hy : y ∈ throughTriple P S l₂.reverse c b a l₁.reverse n) :
    flipSize P n y ∈ throughTriple P S l₁ a b c l₂ n := by
  refine map_mem_throughTriple (flipSize P n).toRingHom.toAddMonoidHom (fun u v z hz => ?_) hy
  obtain ⟨hz, u₁, u₂, rfl, h₁, h₂⟩ := hz
  refine AddSubgroup.subset_closure ⟨flipSize P n u, flipSize P n v,
    (u₁ ++ c :: b :: a :: u₂).reverse, ⟨by rw [List.length_reverse, hz], u₂.reverse, u₁.reverse,
      by simp, by simpa using reverse_mem_orderLists h₂, by simpa using reverse_mem_orderLists h₁⟩,
    ?_⟩
  show flipSize P n _ = _
  rw [map_mul, map_mul, flipSize_E]

variable (P) in
/-- All diagrams of `n` strands between two lists in the two orders factor as wanted. -/
def FactorsThroughTriple (S : Set I) (n : ℕ) : Prop :=
  ∀ (l₁ : List I) (a b c : I) (l₂ s t : List I), (l₁ ++ a :: b :: c :: l₂).Nodup →
    s ∈ orderLists S (l₁ ++ a :: b :: c :: l₂) → t ∈ orderLists S (l₁ ++ c :: b :: a :: l₂) →
    s.length = n → t.length = n → ∀ x : SizeAlgebra P n,
      E P s * x * E P t ∈ throughTriple P S l₁ a b c l₂ n

variable {s t : List I}

/-- The last strand of either list, none of the three at its end, is taken off. -/
theorem mem_throughTriple_of_getLast (ih : FactorsThroughTriple P S n)
    (hnd : (l₁ ++ a :: b :: c :: l₂).Nodup) (hs : s ∈ orderLists S (l₁ ++ a :: b :: c :: l₂))
    (ht : t ∈ orderLists S (l₁ ++ c :: b :: a :: l₂)) (hsl : s.length = n + 1)
    (htl : t.length = n + 1) (x : SizeAlgebra P (n + 1))
    (h : s.getLast? ≠ some c ∨ t.getLast? ≠ some a) :
    E P s * x * E P t ∈ throughTriple P S l₁ a b c l₂ (n + 1) := by
  have hperm : (l₁ ++ c :: b :: a :: l₂).Nodup :=
    ((((List.Perm.swap b c _).trans ((List.Perm.swap a c _).cons b)).trans
      (List.Perm.swap a b _)).append_left l₁).nodup_iff.2 hnd
  set y := E P s * x * E P t with hy
  have hEs : E P s * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, (isIdempotentElem_E s).eq]
  have hEt : y * E P t = y := by rw [hy, mul_assoc, (isIdempotentElem_E t).eq]
  rcases h with h | h
  · obtain ⟨s', d, rfl⟩ : ∃ s' d, s = s' ++ [d] :=
      s.eq_nil_or_concat'.resolve_left (by rintro rfl; simp at hsl)
    have hs'l : s'.length = n := by simpa using hsl
    have hd : d ≠ c := by simpa using h
    obtain ⟨g, -, hg⟩ := (isLeftFree_addLast (P := P) d htl).exists_coeff y
      (by rw [addLast_one, ← hEs, ← mul_assoc, colour_mul_E, if_pos (by simp [← hs'l])])
      hEt
    have hy' : y = g.sum fun m r =>
        addLast P n d (E P s' * r * E P (t.eraseIdx m.1.1)) * lastWord P t n d m := by
      conv_lhs => rw [← hEs, ← hg, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun m _ => ?_
      rw [← addLast_E d hs'l, map_mul, map_mul]
      simp only [mul_assoc, (isLeftFree_addLast (P := P) d htl).left_mul m]
    rw [hy']
    refine sum_mem fun m _ => ?_
    obtain ⟨l₂', hnd', hs', ht', hl⟩ := exists_peel hs ht hnd hd m.1.2
    have h0 := mul_addLast_mul_mem_throughTriple (w := 1) (w' := lastWord P t n d m) hl
      (ih l₁ a b c l₂' _ _ hnd' hs' ht' hs'l
        (by rw [List.length_eraseIdx_of_lt (by omega), htl, Nat.add_sub_cancel]) (g m))
    rwa [one_mul] at h0
  · obtain ⟨t', d, rfl⟩ : ∃ t' d, t = t' ++ [d] :=
      t.eq_nil_or_concat'.resolve_left (by rintro rfl; simp at htl)
    have ht'l : t'.length = n := by simpa using htl
    have hd : d ≠ a := by simpa using h
    obtain ⟨g, -, hg⟩ := (isRightFree_addLast (P := P) d hsl).exists_coeff y hEs
      (by rw [addLast_one, ← hEt, mul_assoc, E_mul_colour, if_pos (by simp [← ht'l])])
    have hy' : y = g.sum fun m r =>
        (reflect P (n + 1) ∘ lastWord P s n d) m *
          addLast P n d (E P (s.eraseIdx m.1.1) * r * E P t') := by
      conv_lhs => rw [← hEt, ← hg, Finsupp.sum_mul]
      refine Finsupp.sum_congr fun m _ => ?_
      rw [← addLast_E d ht'l, map_mul, map_mul]
      simp only [← mul_assoc, (isRightFree_addLast (P := P) d hsl).mul_right m]
    rw [hy']
    refine sum_mem fun m _ => ?_
    obtain ⟨l₂', hnd', ht', hs', hl⟩ := exists_peel ht hs hperm hd m.1.2
    have hnd'' : (l₁ ++ a :: b :: c :: l₂').Nodup :=
      ((((List.Perm.swap b c _).trans ((List.Perm.swap a c _).cons b)).trans
        (List.Perm.swap a b _)).append_left l₁).nodup_iff.1 hnd'
    have h0 := mul_addLast_mul_mem_throughTriple (w := (reflect P (n + 1) ∘ lastWord P s n d) m)
      (w' := 1) hl
      (ih l₁ a b c l₂' _ _ hnd'' hs' ht'
        (by rw [List.length_eraseIdx_of_lt (by omega), hsl, Nat.add_sub_cancel]) ht'l (g m))
    rwa [mul_one] at h0

/-- The first strand of either list, none of the three at its end, is taken off. -/
theorem mem_throughTriple_of_head (ih : FactorsThroughTriple P S n)
    (hnd : (l₁ ++ a :: b :: c :: l₂).Nodup) (hs : s ∈ orderLists S (l₁ ++ a :: b :: c :: l₂))
    (ht : t ∈ orderLists S (l₁ ++ c :: b :: a :: l₂)) (hsl : s.length = n + 1)
    (htl : t.length = n + 1) (x : SizeAlgebra P (n + 1))
    (h : s.head? ≠ some a ∨ t.head? ≠ some c) :
    E P s * x * E P t ∈ throughTriple P S l₁ a b c l₂ (n + 1) := by
  have h0 := flipSize_mem_throughTriple (l₁ := l₁) (a := a) (b := b) (c := c) (l₂ := l₂)
    (mem_throughTriple_of_getLast ih (nodup_reverse_triple hnd) (s := s.reverse) (t := t.reverse)
      (by simpa using reverse_mem_orderLists hs) (by simpa using reverse_mem_orderLists ht)
      (by simpa) (by simpa) (flipSize P (n + 1) x) (by simpa using h))
  rwa [map_mul, map_mul, flipSize_E, flipSize_E, List.reverse_reverse, List.reverse_reverse,
    flipSize_flipSize] at h0

/-- A colour next to the first one that is not the middle one is brought to the left end. -/
theorem mem_throughTriple_of_second (ih : FactorsThroughTriple P S n)
    (hnd : [a, b, c].Nodup) (hs : s ∈ orderLists S [a, b, c]) (ht : t ∈ orderLists S [c, b, a])
    (hsl : s.length = n + 1) (htl : t.length = n + 1) (x : SizeAlgebra P (n + 1))
    (h0 : s.head? = some a) (hlast : t.getLast? = some a) (h : s[1]? ≠ some b) :
    E P s * x * E P t ∈ throughTriple P S [] a b c [] (n + 1) := by
  obtain ⟨d, r, rfl⟩ : ∃ d r, s = a :: d :: r := by
    rcases s with _ | ⟨a', _ | ⟨d, r⟩⟩
    · simp at h0
    · have := (mem_of_mem_orderLists hs (x := b) (by simp)).2
      simp at h0 this
      subst h0 this
      simp at hnd
    · exact ⟨d, r, by simpa using h0⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨r.length, by simpa using hsl.symm⟩
  have haS : a ∈ S := (mem_of_mem_orderLists hs (by simp)).1
  have hf : (d :: r).filter (fun x => decide (x ∈ S)) = [b, c] := by
    simpa [mem_orderLists, List.filter_cons, haS] using hs
  have hdS : d ∉ S := fun hdS => h (by
    rw [List.filter_cons, if_pos (decide_eq_true hdS)] at hf
    simpa using (List.cons.inj hf).1)
  have hnot : a ∉ d :: r := fun hm => by
    have hmem : a ∈ (d :: r).filter (fun x => decide (x ∈ S)) :=
      List.mem_filter.2 ⟨hm, decide_eq_true haS⟩
    rw [hf] at hmem
    exact (List.nodup_cons.1 hnd).1 hmem
  obtain ⟨t', a', rfl⟩ : ∃ t' a', t = t' ++ [a'] :=
    t.eq_nil_or_concat'.resolve_left (by rintro rfl; simp at htl)
  obtain rfl : a' = a := by simpa using hlast
  have ht'l : t'.length = m + 1 := by simpa using htl
  set y := E P (a' :: d :: r) * x * E P (t' ++ [a']) with hy
  have hEs : E P (a' :: d :: r) * y = y := by
    rw [hy, ← mul_assoc, ← mul_assoc, (isIdempotentElem_E _).eq]
  have hEt : y * E P (t' ++ [a']) = y := by rw [hy, mul_assoc, (isIdempotentElem_E _).eq]
  obtain ⟨g, -, hg⟩ := (isRightFree_addLast (P := P) a' hsl).exists_coeff y hEs
    (by rw [addLast_one, ← hEt, mul_assoc, E_mul_colour, if_pos (by simp [← ht'l])])
  rw [← hEt, ← hg, Finsupp.sum_mul]
  refine sum_mem fun q _ => ?_
  obtain ⟨⟨⟨p, hp⟩, hq⟩, j⟩ := q
  obtain rfl : p = 0 := by
    rcases p with _ | p
    · rfl
    · exact absurd (List.mem_of_getElem? (by simpa using hq)) hnot
  have hsw : swapAt (d :: a' :: r) 0 = a' :: d :: r := swapAt_append [] r d a'
  have hword : (reflect P (m + 1 + 1) ∘ lastWord P (a' :: d :: r) (m + 1) a')
      (⟨⟨0, hp⟩, hq⟩, j) = T P 0 * (E P (d :: a' :: r) *
        (reflect P (m + 1 + 1) (cycle P (m + 1) m) * X P (m + 1) ^ j)) := by
    rw [← mul_assoc, T_mul_E, hsw, Function.comp_apply, lastWord, reflect_mul, reflect_mul,
      reflect_E, reflect_pow, reflect_X, Nat.sub_zero, cycle, reflect_mul, reflect_T,
      show m + 1 - 1 - m = 0 by omega]
    simp only [mul_assoc]
  dsimp only
  rw [hword, show ∀ p q r s : SizeAlgebra P (m + 1 + 1),
    p * (q * r) * s * E P (t' ++ [a']) = p * (q * (r * s) * E P (t' ++ [a'])) from
      fun _ _ _ _ => by simp only [mul_assoc]]
  have h1 := mul_mul_mem_of_mem_throughTriple (T P 0) 1 (mem_throughTriple_of_head ih
    (l₁ := []) (l₂ := []) hnd (s := d :: a' :: r) (t := t' ++ [a'])
    (by simpa [mem_orderLists, List.filter_cons, haS, hdS] using hs) ht (by simpa using hsl) htl
    (reflect P (m + 1 + 1) (cycle P (m + 1) m) * X P (m + 1) ^ j *
      addLast P (m + 1) a' (g (⟨⟨0, hp⟩, hq⟩, j)))
    (.inl fun e => hdS (by simpa using (Option.some.inj e) ▸ haS)))
  rwa [mul_one] at h1

/-- The statement for every number of strands. -/
theorem factorsThroughTriple : ∀ n, FactorsThroughTriple P S n
  | 0 => fun l₁ a b c l₂ s t _ hs _ hsl _ _ => by
    obtain rfl := List.length_eq_zero_iff.1 hsl
    simp [mem_orderLists] at hs
  | n + 1 => fun l₁ a b c l₂ s t hnd hs ht hsl htl x => by
    have ih := factorsThroughTriple n
    by_cases hlast : s.getLast? ≠ some c ∨ t.getLast? ≠ some a
    · exact mem_throughTriple_of_getLast ih hnd hs ht hsl htl x hlast
    by_cases hhead : s.head? ≠ some a ∨ t.head? ≠ some c
    · exact mem_throughTriple_of_head ih hnd hs ht hsl htl x hhead
    simp only [not_or, not_not] at hlast hhead
    have haS : a ∈ S := (mem_of_mem_orderLists hs (by simp)).1
    have hcS : c ∈ S := (mem_of_mem_orderLists hs (by simp)).1
    -- the first and the last red colours of `s` are `a` and `c`
    obtain rfl : l₁ = [] := by
      have h := hs
      rw [mem_orderLists] at h
      obtain ⟨r, rfl⟩ : ∃ r, s = a :: r := by
        rcases s with _ | ⟨a', r⟩ <;> simp_all
      rw [List.filter_cons, if_pos (decide_eq_true haS)] at h
      rcases l₁ with _ | ⟨e, l₁⟩
      · rfl
      · obtain rfl : a = e := (List.cons.inj h).1
        exact absurd hnd (by simp)
    obtain rfl : l₂ = [] := by
      have h := hs
      rw [mem_orderLists] at h
      obtain ⟨r, rfl⟩ : ∃ r, s = r ++ [c] := by
        rcases s.eq_nil_or_concat' with rfl | ⟨r, c', rfl⟩
        · simp at hsl
        · exact ⟨r, by simpa using hlast.1⟩
      rcases l₂.eq_nil_or_concat' with rfl | ⟨l₂', e, rfl⟩
      · rfl
      · rw [List.filter_append, List.filter_cons_of_pos (by simpa using hcS), List.filter_nil,
          show [] ++ a :: b :: c :: (l₂' ++ [e]) = ([a, b, c] ++ l₂') ++ [e] by simp] at h
        obtain rfl : c = e := by simpa using (List.append_inj' h rfl).2
        exact absurd hnd (by simp)
    simp only [List.nil_append] at hnd hs ht ⊢
    by_cases h1 : s[1]? ≠ some b
    · exact mem_throughTriple_of_second ih hnd hs ht hsl htl x hhead.1 hlast.2 h1
    by_cases h2 : s.reverse[1]? ≠ some b
    · have h0 := flipSize_mem_throughTriple (l₁ := []) (a := a) (b := b) (c := c) (l₂ := [])
        (mem_throughTriple_of_second ih (s := s.reverse) (t := t.reverse) (a := c) (b := b)
          (c := a) (by simpa using List.nodup_reverse.2 hnd)
          (by simpa using reverse_mem_orderLists hs) (by simpa using reverse_mem_orderLists ht)
          (by simpa) (by simpa) (flipSize P (n + 1) x) (by simpa using hlast.1)
          (by simpa using hhead.2) h2)
      rwa [map_mul, map_mul, flipSize_E, flipSize_E, List.reverse_reverse, List.reverse_reverse,
        flipSize_flipSize] at h0
    rw [not_not] at h1 h2
    -- only the three are left
    obtain rfl : s = [a, b, c] := by
      obtain ⟨r, rfl⟩ : ∃ r, s = a :: b :: r := by
        rcases s with _ | ⟨a', _ | ⟨b', r⟩⟩ <;> simp at h1 hhead ⊢ <;> simp_all
      have hbS : b ∈ S := (mem_of_mem_orderLists hs (x := b) (by simp)).1
      simp only [mem_orderLists, List.filter_cons, decide_eq_true haS, decide_eq_true hbS,
        if_true, List.cons.injEq, true_and] at hs
      rcases r.eq_nil_or_concat' with rfl | ⟨r, c', rfl⟩
      · simp at hs
      obtain rfl : c' = c := by simpa [List.getLast?_cons] using hlast.1
      rcases r.eq_nil_or_concat' with rfl | ⟨r, b', rfl⟩
      · rfl
      obtain rfl : b' = b := by simpa using h2
      simp [hbS, hcS] at hs
      exact absurd (congrArg List.length hs) (by simp)
    refine AddSubgroup.subset_closure ⟨E P [a, b, c], x * E P t, [a, b, c],
      ⟨hsl, [], [], rfl, rfl, rfl⟩, ?_⟩
    rw [(isIdempotentElem_E [a, b, c]).eq, mul_assoc]

/-- **Every diagram from the order with three neighbours reversed to the order itself is a
combination of diagrams through lists with the three next to each other.** -/
theorem mul_mul_mem_throughTriple (hnd : (l₁ ++ a :: b :: c :: l₂).Nodup)
    (hs : s ∈ orderLists S (l₁ ++ a :: b :: c :: l₂))
    (ht : t ∈ orderLists S (l₁ ++ c :: b :: a :: l₂)) (hsl : s.length = n) (htl : t.length = n)
    (x : SizeAlgebra P n) : E P s * x * E P t ∈ throughTriple P S l₁ a b c l₂ n :=
  factorsThroughTriple n l₁ a b c l₂ s t hnd hs ht hsl htl x

end FloerLinks.Webster

end
