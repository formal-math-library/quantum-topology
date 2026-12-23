/-
Orders of the red colours of colour lists.
-/
import Canon.FoamCategories.Webster.Proofs.CrossingStrand

/-!
# Orders of red colours

For a set `S` of colours, the red ones, the lists of colours whose letters in `S` form a given
list `σ` cut out a corner of the algebra of a number of strands. An order lies between two others
when it agrees with each pair on which these two agree; the numbers of exchanged pairs then add
up. An order that differs from another has two neighbours that the other exchanges.

## Main definitions

* `FloerLinks.Webster.orderLists`: the lists with the colours of `S` in a given order.
* `FloerLinks.Webster.orderIdem`: their idempotent.
* `FloerLinks.Webster.IsBetween`: an order between two others.
* `FloerLinks.Webster.exchangedPairs`: the pairs that two orders exchange.

## Main results

* `FloerLinks.Webster.cornerIdem_eq_sum`: a corner idempotent as a finite sum.
* `FloerLinks.Webster.IsBetween.exists_step`: a neighbour towards the other order.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster

variable {I : Type u}

/-! ### Pairs in lists -/

/-- Exchanging two neighbours only changes the order of these two. -/
theorem pair_sublist_swap {x y a b : I} : ∀ {l₁ l₂ : List I},
    [x, y].Sublist (l₁ ++ a :: b :: l₂) → [x, y].Sublist (l₁ ++ b :: a :: l₂) ∨ (x = a ∧ y = b)
  | [], l₂, h => by
    cases h with
    | cons _ h => cases h with
      | cons _ h => exact .inl ((h.cons _).cons _)
      | cons_cons _ h => exact .inl ((h.cons _).cons_cons _)
    | cons_cons _ h =>
      rcases List.mem_cons.1 (List.singleton_sublist.1 h) with rfl | h
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl (((List.singleton_sublist.2 h).cons_cons x).cons _)
  | z :: l₁, l₂, h => by
    cases h with
    | cons _ h => exact (pair_sublist_swap (l₁ := l₁) h).imp_left fun h => h.cons z
    | cons_cons _ h =>
      refine .inl ((List.singleton_sublist.2 ?_).cons_cons x)
      exact ((List.Perm.swap b a l₂).append_left l₁).subset (List.singleton_sublist.1 h)

/-- Of two members of a list one comes before the other. -/
theorem pair_sublist_total {x y : I} : ∀ {L : List I}, x ∈ L → y ∈ L → x ≠ y →
    [x, y].Sublist L ∨ [y, x].Sublist L
  | z :: L, hx, hy, hne => by
    rcases List.mem_cons.1 hx with e | hx <;> rcases List.mem_cons.1 hy with e' | hy
    · exact absurd (e.trans e'.symm) hne
    · exact .inl (e ▸ (List.singleton_sublist.2 hy).cons_cons z)
    · exact .inr (e' ▸ (List.singleton_sublist.2 hx).cons_cons z)
    · exact (pair_sublist_total hx hy hne).imp (·.cons z) (·.cons z)

/-- In a list without repetitions two members come in one order only. -/
theorem not_pair_sublist_swap {x y : I} : ∀ {L : List I}, L.Nodup → [x, y].Sublist L →
    ¬ [y, x].Sublist L
  | z :: L, hnd, h, h' => by
    obtain ⟨hz, hL⟩ := List.nodup_cons.1 hnd
    cases h with
    | cons _ h => cases h' with
      | cons _ h' => exact not_pair_sublist_swap hL h h'
      | cons_cons _ _ => exact hz (h.subset (by simp))
    | cons_cons _ h => cases h' with
      | cons _ h' => exact hz (h'.subset (by simp))
      | cons_cons _ h' => exact hz (h.subset (by simp))

/-- An order that differs from a second one has two neighbours that the second exchanges. -/
theorem exists_adjacent_exchange : ∀ {ρ τ : List I}, ρ.Nodup → τ.Perm ρ → τ ≠ ρ →
    ∃ l₁ b a l₂, ρ = l₁ ++ b :: a :: l₂ ∧ [a, b].Sublist τ
  | [], τ, _, hp, hne => absurd hp.eq_nil hne
  | r :: ρ, τ, hnd, hp, hne => by
    obtain ⟨hr, hρ⟩ := List.nodup_cons.1 hnd
    have hτ : τ.Nodup := hp.nodup_iff.2 hnd
    have hp' : (τ.erase r).Perm ρ := by simpa using hp.erase r
    by_cases he : τ.erase r = ρ
    · cases τ with
      | nil => exact absurd hp.symm.eq_nil (by simp)
      | cons z τ =>
        have hzr : z ≠ r := fun hz => hne (by subst hz; simpa using he)
        rw [List.erase_cons_tail (by simpa using hzr)] at he
        refine ⟨[], r, z, τ.erase r, by rw [← he]; rfl, ?_⟩
        refine List.Sublist.cons_cons z (List.singleton_sublist.2 ?_)
        exact (List.mem_cons.1 (hp.symm.subset (by simp : r ∈ r :: ρ))).resolve_left (Ne.symm hzr)
    · obtain ⟨l₁, b, a, l₂, rfl, h⟩ := exists_adjacent_exchange hρ hp' he
      exact ⟨r :: l₁, b, a, l₂, rfl, h.trans List.erase_sublist⟩

/-! ### Orders -/

/-- The lists of colours whose letters in `S` form the list `σ`. -/
def orderLists (S : Set I) (σ : List I) : Set (List I) :=
  {L | L.filter (fun a => decide (a ∈ S)) = σ}

theorem mem_orderLists {S : Set I} {σ L : List I} :
    L ∈ orderLists S σ ↔ L.filter (fun a => decide (a ∈ S)) = σ := Iff.rfl

/-- A list without one of its entries outside `S`. -/
theorem eraseIdx_mem_orderLists {S : Set I} {σ L : List I} (h : L ∈ orderLists S σ) {c : I}
    (hc : c ∉ S) {p : ℕ} (hp : L[p]? = some c) : L.eraseIdx p ∈ orderLists S σ := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  rw [mem_orderLists, List.eraseIdx_eq_take_drop_succ] at *
  rw [← List.take_append_drop p L, List.drop_eq_getElem_cons hlt, List.filter_append,
    List.filter_cons, if_neg (by simpa using hc)] at h
  rw [List.filter_append, h]

/-- A list without one of its entries in `S`, if these do not repeat. -/
theorem eraseIdx_mem_orderLists_erase {S : Set I} {σ L : List I} (h : L ∈ orderLists S σ)
    (hσ : σ.Nodup) {c : I} (hc : c ∈ S) {p : ℕ} (hp : L[p]? = some c) :
    L.eraseIdx p ∈ orderLists S (σ.erase c) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  rw [mem_orderLists, List.eraseIdx_eq_take_drop_succ] at *
  rw [← List.take_append_drop p L, List.drop_eq_getElem_cons hlt, List.filter_append,
    List.filter_cons, if_pos (decide_eq_true hc)] at h
  subst h
  have hnot : L[p] ∉ (L.take p).filter (fun a => decide (a ∈ S)) := fun hm =>
    (List.nodup_append.1 hσ).2.2 _ hm _ (by simp) rfl
  rw [List.erase_append_right _ hnot, List.erase_cons_head, List.filter_append]

/-- The middle order agrees with each pair on which the outer two agree. -/
structure IsBetween (σ τ ρ : List I) : Prop where
  perm_left : σ.Perm τ
  perm_right : τ.Perm ρ
  pair : ∀ a b, [a, b].Sublist σ → [a, b].Sublist ρ → [a, b].Sublist τ

/-- Betweenness is symmetric in the outer orders. -/
theorem IsBetween.symm {σ τ ρ : List I} (h : IsBetween σ τ ρ) : IsBetween ρ τ σ :=
  ⟨h.perm_right.symm, h.perm_left.symm, fun a b ha hb => h.pair a b hb ha⟩

/-- Betweenness after removing one colour. -/
theorem IsBetween.erase {σ τ ρ : List I} (h : IsBetween σ τ ρ) (hσ : σ.Nodup) (c : I) :
    IsBetween (σ.erase c) (τ.erase c) (ρ.erase c) where
  perm_left := h.perm_left.erase c
  perm_right := h.perm_right.erase c
  pair a b ha hb := by
    have hne : ∀ x ∈ [a, b], x ≠ c := fun x hx e => hσ.not_mem_erase (e ▸ ha.subset hx)
    have h' := (h.pair a b (ha.trans List.erase_sublist) (hb.trans List.erase_sublist)).erase c
    rwa [List.erase_cons_tail (by simpa using hne a (by simp)),
      List.erase_cons_tail (by simpa using hne b (by simp)), List.erase_nil] at h'

/-- The pairs that two orders exchange. -/
def exchangedPairs (τ ρ : List I) : Finset (I × I) :=
  (τ.toFinset ×ˢ τ.toFinset).filter fun x => [x.1, x.2].Sublist τ ∧ [x.2, x.1].Sublist ρ

/-- Where the middle order differs from an outer one, one exchange of neighbours of the latter
goes towards the middle one and stays between. -/
theorem IsBetween.exists_step {σ τ ρ : List I} (h : IsBetween σ τ ρ) (hσ : σ.Nodup)
    (hne : τ ≠ ρ) : ∃ l₁ b a l₂, ρ = l₁ ++ b :: a :: l₂ ∧
      IsBetween σ τ (l₁ ++ a :: b :: l₂) ∧ IsBetween σ (l₁ ++ a :: b :: l₂) ρ ∧
      IsBetween τ (l₁ ++ a :: b :: l₂) ρ ∧
      (exchangedPairs τ (l₁ ++ a :: b :: l₂)).card < (exchangedPairs τ ρ).card := by
  have hτ : τ.Nodup := h.perm_left.nodup_iff.1 hσ
  obtain ⟨l₁, b, a, l₂, rfl, hab⟩ :=
    exists_adjacent_exchange (h.perm_right.nodup_iff.1 hτ) h.perm_right hne
  have hperm : (l₁ ++ b :: a :: l₂).Perm (l₁ ++ a :: b :: l₂) :=
    (List.Perm.swap a b l₂).append_left l₁
  have hba : ¬ [b, a].Sublist τ := not_pair_sublist_swap hτ hab
  have hmid : IsBetween τ (l₁ ++ a :: b :: l₂) (l₁ ++ b :: a :: l₂) :=
    ⟨h.perm_right.trans hperm, hperm.symm, fun x y hx hy =>
      (pair_sublist_swap hy).resolve_right fun e => hba (e.1 ▸ e.2 ▸ hx)⟩
  refine ⟨l₁, b, a, l₂, rfl, ⟨h.perm_left, h.perm_right.trans hperm, fun x y hx hy => ?_⟩,
    ⟨h.perm_left.trans (h.perm_right.trans hperm), hperm.symm,
      fun x y hx hy => hmid.pair x y (h.pair x y hx hy) hy⟩, hmid, ?_⟩
  · rcases pair_sublist_swap hy with hy | ⟨rfl, rfl⟩
    · exact h.pair x y hx hy
    · exact hab
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩)
    · simp only [exchangedPairs, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, (pair_sublist_swap hx.2.2).resolve_right fun e =>
        hba (by rw [← e.1, ← e.2] at hab ⊢; exact hx.2.1)⟩
    · have hin : (a, b) ∈ exchangedPairs τ (l₁ ++ b :: a :: l₂) := by
        simp only [exchangedPairs, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
        exact ⟨⟨hab.subset (by simp), hab.subset (by simp)⟩, hab,
          ((List.nil_sublist l₂).cons_cons a).cons_cons b |>.trans
            (List.sublist_append_right _ _)⟩
      rw [← e] at hin
      simp only [exchangedPairs, Finset.mem_filter] at hin
      exact not_pair_sublist_swap (hperm.nodup_iff.1 (h.perm_right.nodup_iff.1 hτ))
        (((List.nil_sublist l₂).cons_cons b).cons_cons a |>.trans
          (List.sublist_append_right _ _)) hin.2.2

/-! ### Idempotents -/

variable [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) (n : ℕ)

/-- The idempotent of the lists with the colours of `S` in the order `σ`. -/
abbrev orderIdem (S : Set I) (σ : List I) : SizeAlgebra P n := cornerIdem P n (orderLists S σ)

/-- The lists of `n` colours in a set. -/
def listsOfLength (n : ℕ) (O : Set (List I)) : Finset (List I) :=
  ((Finset.univ : Finset (Fin n → I)).image List.ofFn).filter (· ∈ O)

omit [Field k] in
theorem mem_listsOfLength {n : ℕ} {O : Set (List I)} {L : List I} :
    L ∈ listsOfLength n O ↔ L.length = n ∧ L ∈ O := by
  simp only [listsOfLength, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨fun i => L[(i : ℕ)], ?_⟩⟩
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · subst h
    exact List.ofFn_getElem

/-- A corner idempotent is the sum of the idempotents of its lists. -/
theorem cornerIdem_eq_sum (O : Set (List I)) :
    cornerIdem P n O = ∑ L ∈ listsOfLength n O, E P L :=
  ext_e fun ν s => by
    have hterm : ∀ L : List I, (L : Multiset I) ≠ Finsupp.toMultiset ν.1 ∨ L ≠ s.1 →
        E (n := n) P L ν * e P s = 0 := fun L h => by
      by_cases h1 : (L : Multiset I) = Finsupp.toMultiset ν.1
      · rw [show E (n := n) P L ν = e P ⟨L, h1⟩ from dif_pos h1]
        exact e_mul_of_ne P fun e => (h.resolve_left (not_not.2 h1)) (congrArg (fun q => q.1) e)
      · rw [E_apply_of_ne _ h1, zero_mul]
    rw [cornerIdem_mul_e, Finset.sum_apply, Finset.sum_mul]
    split_ifs with hs
    · rw [Finset.sum_eq_single s.1 (fun L _ hL => hterm L (.inr hL))
        (fun h => absurd (mem_listsOfLength.2 ⟨s.length_eq.trans ν.2, hs⟩) h),
        E_apply, e_mul_self]
    · refine (Finset.sum_eq_zero fun L hL => hterm L (.inr fun e => hs ?_)).symm
      exact e ▸ (mem_listsOfLength.1 hL).2

end FloerLinks.Webster

end
