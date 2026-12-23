/-
Products of the strips between orders of red colours.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Orders
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Products

/-!
# Strips between orders of red colours compose without higher Tor

In the algebra of a number of strands let red colours occur in three orders, the middle one
between the outer two. Then the product of the two strips over the corner of the middle order is
bijective and their higher `Tor` vanishes. For an exchange of two neighbours the first or the last
strand of the outer sequence is split off, by induction on the number of strands; the general case
follows along a chain of exchanges.

## Main results

* `FloerLinks.Webster.orderStrip_exchange`: one exchange of neighbours, for single sequences.
* `FloerLinks.Webster.orderStrip_reduced`: the general case.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {n : ℕ} {S : Set I}

omit [Fintype I] in
/-- The idempotents of lists are orthogonal. -/
theorem E_mul_E_eq_zero {l l' : List I} (h : l ≠ l') : E P l * E (n := n) P l' = 0 := by
  rw [E_mul_E, if_neg h]

/-- The idempotent of an order, without the strand added at the right end, under that with it. -/
theorem addLast_orderIdem_mul {τ τ' : List I} (c : I)
    (hup : ∀ u ∈ orderLists S τ', u ++ [c] ∈ orderLists S τ) :
    addLast P n c (orderIdem P n S τ') * orderIdem P (n + 1) S τ =
        addLast P n c (orderIdem P n S τ') ∧
      orderIdem P (n + 1) S τ * addLast P n c (orderIdem P n S τ') =
        addLast P n c (orderIdem P n S τ') := by
  rw [orderIdem, cornerIdem_eq_sum P n, map_sum, Finset.sum_mul, Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun u hu => ?_
  · rw [addLast_E c (mem_listsOfLength.1 hu).1, E_mul_cornerIdem,
      if_pos (hup u (mem_listsOfLength.1 hu).2)]
  · rw [addLast_E c (mem_listsOfLength.1 hu).1, cornerIdem_mul_E,
      if_pos (hup u (mem_listsOfLength.1 hu).2)]

/-- The idempotent of an order, without the strand added at the left end, under that with it. -/
theorem addFirst_orderIdem_mul {τ τ' : List I} (c : I)
    (hup : ∀ u ∈ orderLists S τ', c :: u ∈ orderLists S τ) :
    addFirst P n c (orderIdem P n S τ') * orderIdem P (n + 1) S τ =
        addFirst P n c (orderIdem P n S τ') ∧
      orderIdem P (n + 1) S τ * addFirst P n c (orderIdem P n S τ') =
        addFirst P n c (orderIdem P n S τ') := by
  rw [orderIdem, cornerIdem_eq_sum P n, map_sum, Finset.sum_mul, Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun u hu => ?_
  · rw [addFirst_E c (mem_listsOfLength.1 hu).1, E_mul_cornerIdem,
      if_pos (hup u (mem_listsOfLength.1 hu).2)]
  · rw [addFirst_E c (mem_listsOfLength.1 hu).1, cornerIdem_mul_E,
      if_pos (hup u (mem_listsOfLength.1 hu).2)]

/-- A strand at the right end splits off. -/
theorem orderStrip_append {τ τ' s t : List I} (c : I) (hs : s.length = n + 1)
    (ht : t.length = n) (hup : ∀ u ∈ orderLists S τ', u ++ [c] ∈ orderLists S τ)
    (hdown : ∀ u ∈ orderLists S τ, ∀ p, u[p]? = some c → u.eraseIdx p ∈ orderLists S τ')
    (hIH : ∀ p, s[p]? = some c → HasExactProduct (R := SizeAlgebra P n)
      (isIdempotentElem_E (s.eraseIdx p)) (isIdempotentElem_cornerIdem (orderLists S τ'))
      (isIdempotentElem_E t)) :
    HasExactProduct (R := SizeAlgebra P (n + 1)) (isIdempotentElem_E s)
      (isIdempotentElem_cornerIdem (orderLists S τ)) (isIdempotentElem_E (t ++ [c])) := by
  obtain ⟨h₁, h₂⟩ := addLast_orderIdem_mul (P := P) (n := n) c hup
  have hP := IsRightFree.sum (U := listsOfLength (n + 1) (orderLists S τ))
    (E := fun u => E (n := n + 1) P u)
    (x := fun u (m : Places u n c) => E P (u.eraseIdx m.1.1))
    (y := fun u => reflect P (n + 1) ∘ lastWord P u n c)
    (fun u _ => isIdempotentElem_E u) (fun u _ v _ h => E_mul_E_eq_zero h)
    (fun u hu => isRightFree_addLast c (mem_listsOfLength.1 hu).1)
  rw [← cornerIdem_eq_sum] at hP
  refine strip_product_of_pieces (addLast_E c ht) h₁ h₂ hP (fun m => ?_)
    (isRightFree_addLast c hs) fun m => hIH _ m.1.2
  have h := hdown _ (mem_listsOfLength.1 m.1.2).2 _ m.2.1.2
  exact ⟨by rw [cornerIdem_mul_E, if_pos h], by rw [E_mul_cornerIdem, if_pos h]⟩

/-- A strand at the left end splits off. -/
theorem orderStrip_cons {τ τ' s t : List I} (c : I) (hs : s.length = n + 1)
    (ht : t.length = n) (hup : ∀ u ∈ orderLists S τ', c :: u ∈ orderLists S τ)
    (hdown : ∀ u ∈ orderLists S τ, ∀ p, u[p]? = some c → u.eraseIdx p ∈ orderLists S τ')
    (hIH : ∀ p, s[p]? = some c → HasExactProduct (R := SizeAlgebra P n)
      (isIdempotentElem_E (s.eraseIdx p)) (isIdempotentElem_cornerIdem (orderLists S τ'))
      (isIdempotentElem_E t)) :
    HasExactProduct (R := SizeAlgebra P (n + 1)) (isIdempotentElem_E s)
      (isIdempotentElem_cornerIdem (orderLists S τ)) (isIdempotentElem_E (c :: t)) := by
  obtain ⟨h₁, h₂⟩ := addFirst_orderIdem_mul (P := P) (n := n) c hup
  have hP := IsRightFree.sum (U := listsOfLength (n + 1) (orderLists S τ))
    (E := fun u => E (n := n + 1) P u)
    (x := fun u (m : Places u n c) => E P (u.eraseIdx m.1.1))
    (y := fun u => reflect P (n + 1) ∘ firstWord P u n c)
    (fun u _ => isIdempotentElem_E u) (fun u _ v _ h => E_mul_E_eq_zero h)
    (fun u hu => isRightFree_addFirst c (mem_listsOfLength.1 hu).1)
  rw [← cornerIdem_eq_sum] at hP
  refine strip_product_of_pieces (addFirst_E c ht) h₁ h₂ hP (fun m => ?_)
    (isRightFree_addFirst c hs) fun m => hIH _ m.1.2
  have h := hdown _ (mem_listsOfLength.1 m.1.2).2 _ m.2.1.2
  exact ⟨by rw [cornerIdem_mul_E, if_pos h], by rw [E_mul_cornerIdem, if_pos h]⟩

omit [Fintype I] in
/-- A list that does not repeat, without its last entry. -/
theorem erase_append_singleton {L : List I} {c : I} (h : (L ++ [c]).Nodup) :
    (L ++ [c]).erase c = L := by
  rw [List.erase_append_right _ fun hm => (List.nodup_append.1 h).2.2 c hm c (by simp) rfl,
    List.erase_cons_head, List.append_nil]

/-- One exchange of neighbours in the right order, for single sequences on the outer sides. -/
theorem orderStrip_exchange (n : ℕ) : ∀ {σ l₁ l₂ : List I} {a b : I}, σ.Nodup →
    IsBetween σ (l₁ ++ a :: b :: l₂) (l₁ ++ b :: a :: l₂) →
    ∀ {s t : List I}, s.length = n → t.length = n → s ∈ orderLists S σ →
      t ∈ orderLists S (l₁ ++ b :: a :: l₂) → HasExactProduct (R := SizeAlgebra P n)
        (isIdempotentElem_E s) (isIdempotentElem_cornerIdem (orderLists S (l₁ ++ a :: b :: l₂)))
        (isIdempotentElem_E t) := by
  induction n with
  | zero =>
    intro σ l₁ l₂ a b _ h s t _ ht _ htO
    exact absurd htO (by rw [List.length_eq_zero_iff.1 ht, mem_orderLists]; simp)
  | succ n ih =>
    intro σ l₁ l₂ a b hσ h s t hs ht hsO htO
    by_cases hστ : σ = l₁ ++ a :: b :: l₂
    · exact .of_le_left (by rw [E_mul_cornerIdem, if_pos (hστ ▸ hsO)])
        (by rw [cornerIdem_mul_E, if_pos (hστ ▸ hsO)])
    have hκ := h.perm_left.nodup_iff.1 hσ
    have hρ := h.perm_right.nodup_iff.1 hκ
    obtain rfl | ⟨t', c, rfl⟩ := List.eq_nil_or_concat t
    · simp at ht
    rw [List.concat_eq_append] at htO ⊢
    have ht' : t'.length = n := by simpa using ht
    by_cases hc : c ∈ S
    swap
    · have htO' : t' ∈ orderLists S (l₁ ++ b :: a :: l₂) := by
        simpa [mem_orderLists, List.filter_cons, hc] using htO
      exact orderStrip_append c hs ht'
        (fun u hu => by simpa [mem_orderLists, List.filter_cons, hc] using hu)
        (fun u hu p hp => eraseIdx_mem_orderLists hu hc hp)
        fun p hp => ih hσ h (by
          rw [List.length_eraseIdx_of_lt (List.getElem?_eq_some_iff.1 hp).1, hs]; rfl) ht'
          (eraseIdx_mem_orderLists hsO hc hp) htO'
    have hfilter : t'.filter (fun x => decide (x ∈ S)) ++ [c] = l₁ ++ b :: a :: l₂ := by
      simpa [mem_orderLists, List.filter_cons, hc] using htO
    obtain rfl | ⟨l₂', z, rfl⟩ := List.eq_nil_or_concat l₂
    swap
    · simp only [List.concat_eq_append] at *
      obtain ⟨hF, hz⟩ : t'.filter (fun x => decide (x ∈ S)) = l₁ ++ b :: a :: l₂' ∧ c = z := by
        have := List.append_inj' (s₁ := t'.filter _) (t₁ := [c]) (s₂ := l₁ ++ b :: a :: l₂')
          (t₂ := [z]) (by simpa using hfilter) rfl
        exact ⟨this.1, by simpa using this.2⟩
      subst hz
      have eκ : (l₁ ++ a :: b :: (l₂' ++ [c])).erase c = l₁ ++ a :: b :: l₂' := by
        simpa using erase_append_singleton (L := l₁ ++ a :: b :: l₂') (c := c) (by simpa using hκ)
      have eρ : (l₁ ++ b :: a :: (l₂' ++ [c])).erase c = l₁ ++ b :: a :: l₂' := by
        simpa using erase_append_singleton (L := l₁ ++ b :: a :: l₂') (c := c) (by simpa using hρ)
      have h' := h.erase hσ c
      rw [eκ, eρ] at h'
      refine orderStrip_append c hs ht' (fun u hu => ?_) (fun u hu p hp => ?_)
        fun p hp => ih (hσ.erase c) h' (by
          rw [List.length_eraseIdx_of_lt (List.getElem?_eq_some_iff.1 hp).1, hs]; rfl) ht'
          (eraseIdx_mem_orderLists_erase hsO hσ hc hp) hF
      · simp [mem_orderLists, hc, mem_orderLists.1 hu]
      · have := eraseIdx_mem_orderLists_erase hu hκ hc hp
        rwa [eκ] at this
    rcases l₁ with _ | ⟨d₀, l₁⟩
    · exfalso
      refine hστ ?_
      have hab : [a, b].Sublist σ := by
        refine (pair_sublist_total (h.perm_left.symm.subset (by simp))
          (h.perm_left.symm.subset (by simp)) (by simp at hκ; exact hκ)).resolve_right
          fun hba => not_pair_sublist_swap hκ (h.pair b a hba (by simp)) (by simp)
      exact (hab.eq_of_length (by rw [h.perm_left.length_eq]; rfl)).symm
    obtain ⟨d, t'', htd⟩ : ∃ d t'', t' ++ [c] = d :: t'' := by
      cases t' with
      | nil => exact ⟨c, [], rfl⟩
      | cons d r => exact ⟨d, r ++ [c], rfl⟩
    simp only [htd] at htO ⊢
    have ht'' : t''.length = n := by
      have := congrArg List.length htd
      simp at this
      omega
    by_cases hd : d ∈ S
    swap
    · exact orderStrip_cons d hs ht''
        (fun u hu => by simpa [mem_orderLists, List.filter_cons, hd] using hu)
        (fun u hu p hp => eraseIdx_mem_orderLists hu hd hp)
        fun p hp => ih hσ h (by
          rw [List.length_eraseIdx_of_lt (List.getElem?_eq_some_iff.1 hp).1, hs]; rfl) ht''
          (eraseIdx_mem_orderLists hsO hd hp)
          (by simpa [mem_orderLists, List.filter_cons, hd] using htO)
    obtain ⟨rfl, hF⟩ : d = d₀ ∧ t''.filter (fun x => decide (x ∈ S)) = l₁ ++ [b, a] := by
      simpa [mem_orderLists, List.filter_cons, hd] using htO
    have h' := h.erase hσ d
    simp only [List.cons_append, List.erase_cons_head] at h'
    refine orderStrip_cons d hs ht'' (fun u hu => ?_) (fun u hu p hp => ?_)
      fun p hp => ih (hσ.erase d) h' (by
        rw [List.length_eraseIdx_of_lt (List.getElem?_eq_some_iff.1 hp).1, hs]; rfl) ht''
        (eraseIdx_mem_orderLists_erase hsO hσ hd hp) hF
    · simp [mem_orderLists, hd, mem_orderLists.1 hu]
    · simpa using eraseIdx_mem_orderLists_erase hu hκ hd hp

/-- One exchange of neighbours in the right order. -/
theorem orderStrip_exchange_orders {σ l₁ l₂ : List I} {a b : I} (hσ : σ.Nodup)
    (h : IsBetween σ (l₁ ++ a :: b :: l₂) (l₁ ++ b :: a :: l₂)) :
    HasExactProduct (R := SizeAlgebra P n) (isIdempotentElem_cornerIdem (orderLists S σ))
      (isIdempotentElem_cornerIdem (orderLists S (l₁ ++ a :: b :: l₂)))
      (isIdempotentElem_cornerIdem (orderLists S (l₁ ++ b :: a :: l₂))) :=
  .sum_left (cornerIdem_eq_sum P n _) (fun u _ => isIdempotentElem_E u)
    (fun _ _ _ _ h => E_mul_E_eq_zero h) fun _ hs =>
      .sum_right (cornerIdem_eq_sum P n _) (fun u _ => isIdempotentElem_E u)
        (fun _ _ _ _ h => E_mul_E_eq_zero h) fun _ ht =>
          orderStrip_exchange n hσ h (mem_listsOfLength.1 hs).1 (mem_listsOfLength.1 ht).1
            (mem_listsOfLength.1 hs).2 (mem_listsOfLength.1 ht).2

/-- Where the middle order lies between the outer ones, the product of the two strips is
bijective and their higher `Tor` over the middle corner vanishes. -/
theorem orderStrip_reduced {σ τ ρ : List I} (hσ : σ.Nodup) (h : IsBetween σ τ ρ) :
    HasExactProduct (R := SizeAlgebra P n) (isIdempotentElem_cornerIdem (orderLists S σ))
      (isIdempotentElem_cornerIdem (orderLists S τ))
      (isIdempotentElem_cornerIdem (orderLists S ρ)) := by
  induction hm : (exchangedPairs τ ρ).card using Nat.strong_induction_on generalizing ρ with
  | _ m ih =>
    by_cases hne : τ = ρ
    · subst hne
      exact .of_le_right cornerIdem_mul_self cornerIdem_mul_self
    obtain ⟨l₁, b, a, l₂, rfl, hl, hr, hmid, hlt⟩ := h.exists_step hσ hne
    exact (ih _ (hm ▸ hlt) hl rfl).trans
      (orderStrip_exchange_orders (h.perm_left.nodup_iff.1 hσ) hmid)
      (orderStrip_exchange_orders hσ hr)

end FloerLinks.Webster

end
