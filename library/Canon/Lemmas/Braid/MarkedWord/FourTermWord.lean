/-
The four-term relation between the alternating sums over four marked braid words.
-/
import Canon.Lemmas.Braid.MarkedWord.Realise
import Canon.Lemmas.Braid.MarkedWord.FourTermMiddle

/-!
# The four-term relation for marked words

Let `x`, `y`, `z` be three different slots. In the braid group the square of the crossing of the
strands `x`, `y` commutes with the product of the squares of the crossings of `x`, `z` and of
`y`, `z`. Written with marked letters this is an identity between the alternating sums over four
marked words whose lists of contacts differ only in two neighbouring contacts: the contact of
`x` and `y` stands before or after a contact of `z` with `y`, or before or after a contact of `z`
with `x`.
-/

namespace Braid

namespace MarkedWord

open BraidGroup

variable {n k : ℕ}

/-- A permutation that sends three different points to three given different points. -/
private theorem exists_perm_apply_eq_three {a b c x y z : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ g : Equiv.Perm (Fin n), g a = x ∧ g b = y ∧ g c = z := by
  obtain ⟨g, hga, hgb⟩ := exists_perm_apply_eq hab hxy
  have h1 : x ≠ g c := by
    rw [← hga]
    exact fun h => hac (g.injective h)
  have h2 : y ≠ g c := by
    rw [← hgb]
    exact fun h => hbc (g.injective h)
  refine ⟨Equiv.swap (g c) z * g, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hga, Equiv.swap_apply_of_ne_of_ne h1 hxz]
  · rw [Equiv.Perm.mul_apply, hgb, Equiv.swap_apply_of_ne_of_ne h2 hyz]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- The three slots moved by two neighbouring generators are different. -/
private theorem left_right_ne_of_succ {i i' : Fin (n - 1)} (hi : i.val + 1 = i'.val) :
    left i ≠ right i ∧ right i ≠ right i' ∧ left i ≠ right i' := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Fin.val h
    simp [left, right] at h'
  · have h' := congrArg Fin.val h
    simp only [right, Nat.add_right_cancel_iff] at h'
    omega
  · have h' := congrArg Fin.val h
    simp only [left, right] at h'
    omega

/-- The transpositions of two neighbouring generators on the three slots that they move. -/
private theorem adjSwap_apply_of_succ {i i' : Fin (n - 1)} (hi : i.val + 1 = i'.val) :
    left i' = right i ∧
      adjSwap n i (left i) = right i ∧ adjSwap n i (right i) = left i ∧
      adjSwap n i (right i') = right i' ∧
      adjSwap n i' (left i) = left i ∧ adjSwap n i' (right i) = right i' ∧
      adjSwap n i' (right i') = right i := by
  have h0 : left i' = right i := Fin.ext hi.symm
  obtain ⟨hab, hbc, hac⟩ := left_right_ne_of_succ hi
  have hs : adjSwap n i = Equiv.swap (left i) (right i) := rfl
  have hs' : adjSwap n i' = Equiv.swap (right i) (right i') := by
    rw [← h0]
    rfl
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, Equiv.swap_apply_left]
  · rw [hs, Equiv.swap_apply_right]
  · rw [hs, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · rw [hs', Equiv.swap_apply_of_ne_of_ne hab hac]
  · rw [hs', Equiv.swap_apply_left]
  · rw [hs', Equiv.swap_apply_right]

/-- The contacts of the four middle words of the four-term relation. -/
private theorem fourTerm_contacts {i i' : Fin (n - 1)} (hi : i.val + 1 = i'.val) (j₁ j₂ : Fin k) :
    contacts ([(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inr j₂), (i', Sum.inl true)] :
        MarkedWord n k) = [(j₁, left i, right i), (j₂, right i, right i')] ∧
      contacts ([(i', Sum.inr j₂), (i', Sum.inl true), (i, Sum.inr j₁), (i, Sum.inl true)] :
        MarkedWord n k) = [(j₂, right i, right i'), (j₁, left i, right i)] ∧
      contacts ([(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inl true), (i, Sum.inr j₂),
        (i, Sum.inl true), (i', Sum.inl true)] : MarkedWord n k) =
          [(j₁, left i, right i), (j₂, left i, right i')] ∧
      contacts ([(i', Sum.inl true), (i, Sum.inr j₂), (i, Sum.inl true), (i', Sum.inl true),
        (i, Sum.inr j₁), (i, Sum.inl true)] : MarkedWord n k) =
          [(j₂, left i, right i'), (j₁, left i, right i)] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := adjSwap_apply_of_succ hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [contacts, List.map_cons, List.map_nil, relabelC, h0, h1, h2, h3]
  · simp only [contacts, List.map_cons, List.map_nil, relabelC, h0, h4, h5, h6]
  · simp only [contacts, List.map_cons, List.map_nil, relabelC, h1, h2, h3, h4, h5]
  · simp only [contacts, List.map_cons, List.map_nil, relabelC, h1, h2, h3, h4, h5, h6]

/-- The four middle words of the four-term relation do not permute the strands. -/
private theorem fourTerm_perm (i i' : Fin (n - 1)) (j₁ j₂ : Fin k) :
    perm ([(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inr j₂), (i', Sum.inl true)] :
        MarkedWord n k) = 1 ∧
      perm ([(i', Sum.inr j₂), (i', Sum.inl true), (i, Sum.inr j₁), (i, Sum.inl true)] :
        MarkedWord n k) = 1 ∧
      perm ([(i, Sum.inr j₁), (i, Sum.inl true), (i', Sum.inl true), (i, Sum.inr j₂),
        (i, Sum.inl true), (i', Sum.inl true)] : MarkedWord n k) = 1 ∧
      perm ([(i', Sum.inl true), (i, Sum.inr j₂), (i, Sum.inl true), (i', Sum.inl true),
        (i, Sum.inr j₁), (i, Sum.inl true)] : MarkedWord n k) = 1 := by
  have hs : ∀ l : Fin (n - 1), adjSwap n l * adjSwap n l = 1 := fun l => Equiv.swap_mul_self _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [perm_cons, perm_nil, one_mul, mul_assoc, hs, mul_one]

/-- No letter of a marked word carries a mark that none of its contacts carries. -/
private theorem forall_ne_inr_of_forall_contacts (w : MarkedWord n k) (j : Fin k)
    (hj : ∀ c ∈ contacts w, c.1 ≠ j) : ∀ l ∈ w, l.2 ≠ Sum.inr j := by
  have h0 : w.countP (fun l => decide (l.2 = Sum.inr j)) = 0 := by
    rw [← count_map_fst_contacts, List.count_eq_zero]
    intro hmem
    obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hmem
    exact hj c hc hcj
  rw [List.countP_eq_zero] at h0
  intro l hl h
  exact h0 l hl (by simp [h])

/-- The four-term relation: for lists of contacts `cs₁`, `cs₂`, three different
slots `x`, `y`, `z` and two different marks `j₁`, `j₂`, the second of which has no contact in
`cs₁` and `cs₂`, there are four marked words with the contacts
`cs₁ ++ [(j₁, x, y), (j₂, y, z)] ++ cs₂`, `cs₁ ++ [(j₂, y, z), (j₁, x, y)] ++ cs₂`,
`cs₁ ++ [(j₁, x, y), (j₂, x, z)] ++ cs₂` and `cs₁ ++ [(j₂, x, z), (j₁, x, y)] ++ cs₂` and the
permutation `p`, such that the alternating sums of every function of braids over the four words,
taken with the signs plus, minus, plus, minus, add up to zero. -/
theorem exists_fourTerm (cs₁ cs₂ : List (Fin k × Fin n × Fin n))
    (hne₁ : ∀ c ∈ cs₁, c.2.1 ≠ c.2.2) (hne₂ : ∀ c ∈ cs₂, c.2.1 ≠ c.2.2)
    (p : Equiv.Perm (Fin n)) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂) (hj₁ : ∀ c ∈ cs₁, c.1 ≠ j₂) (hj₂ : ∀ c ∈ cs₂, c.1 ≠ j₂) :
    ∃ W₁ W₂ W₃ W₄ : MarkedWord n k,
      ev W₁ = ⟨cs₁ ++ [(j₁, x, y), (j₂, y, z)] ++ cs₂, p⟩ ∧
      ev W₂ = ⟨cs₁ ++ [(j₂, y, z), (j₁, x, y)] ++ cs₂, p⟩ ∧
      ev W₃ = ⟨cs₁ ++ [(j₁, x, y), (j₂, x, z)] ++ cs₂, p⟩ ∧
      ev W₄ = ⟨cs₁ ++ [(j₂, x, z), (j₁, x, y)] ++ cs₂, p⟩ ∧
      ∀ {A : Type*} [AddCommGroup A] (g : BraidGroup n → A),
        W₁.altSum (fun u => g (BraidGroup.mk n (FreeGroup.mk u))) -
          W₂.altSum (fun u => g (BraidGroup.mk n (FreeGroup.mk u))) +
          W₃.altSum (fun u => g (BraidGroup.mk n (FreeGroup.mk u))) -
          W₄.altSum (fun u => g (BraidGroup.mk n (FreeGroup.mk u))) = 0 := by
  have hn : 3 ≤ n := by
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    have h1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have h2 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
    have h3 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
    omega
  obtain ⟨i, i', hi⟩ : ∃ i i' : Fin (n - 1), i.val + 1 = i'.val :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl⟩
  obtain ⟨hab, hbc, hac⟩ := left_right_ne_of_succ hi
  obtain ⟨h, hx, hy, hz⟩ := exists_perm_apply_eq_three hxy hyz hxz hab hbc hac
  obtain ⟨U, hU⟩ := exists_ev_eq cs₁ hne₁ h
  obtain ⟨V, hV⟩ := exists_ev_eq (cs₂.map (relabelC h)) (by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact fun heq => hne₂ c' hc' (h.injective heq)) (p * h⁻¹)
  have hU1 : contacts U = cs₁ := congrArg Data.contacts hU
  have hU2 : U.perm = h := congrArg Data.perm hU
  have hV1 : contacts V = cs₂.map (relabelC h) := congrArg Data.contacts hV
  have hV2 : V.perm = p * h⁻¹ := congrArg Data.perm hV
  obtain ⟨hc1, hc2, hc3, hc4⟩ := fourTerm_contacts hi j₁ j₂
  obtain ⟨hp1, hp2, hp3, hp4⟩ := fourTerm_perm i i' j₁ j₂
  have hev : ∀ (M : MarkedWord n k) (mid : List (Fin k × Fin n × Fin n)), M.perm = 1 →
      (contacts M).map (relabelC h.symm) = mid →
        ev (U ++ M ++ V) = ⟨cs₁ ++ mid ++ cs₂, p⟩ := by
    intro M mid hM hmid
    have hid : relabelC (k := k) (h.symm ∘ h) = id := by
      funext c
      simp [relabelC]
    rw [ev, contacts_append, contacts_append, perm_append (U ++ M) V, perm_append U M, hU1, hU2,
      hV1, hV2, hM, one_mul, hmid, map_relabelC_map_relabelC, hid, List.map_id,
      inv_mul_cancel_right]
  have hsx : h.symm (left i) = x := by rw [← hx, Equiv.symm_apply_apply]
  have hsy : h.symm (right i) = y := by rw [← hy, Equiv.symm_apply_apply]
  have hsz : h.symm (right i') = z := by rw [← hz, Equiv.symm_apply_apply]
  refine ⟨_, _, _, _, hev _ _ hp1 ?_, hev _ _ hp2 ?_, hev _ _ hp3 ?_, hev _ _ hp4 ?_, ?_⟩
  · rw [hc1]
    simp only [List.map_cons, List.map_nil, relabelC, hsx, hsy, hsz]
  · rw [hc2]
    simp only [List.map_cons, List.map_nil, relabelC, hsx, hsy, hsz]
  · rw [hc3]
    simp only [List.map_cons, List.map_nil, relabelC, hsx, hsy, hsz]
  · rw [hc4]
    simp only [List.map_cons, List.map_nil, relabelC, hsx, hsy, hsz]
  · intro A _ g
    refine altSum_fourTerm_middle g U V i i' hi hj
      (forall_ne_inr_of_forall_contacts U j₂ (by rw [hU1]; exact hj₁))
      (forall_ne_inr_of_forall_contacts V j₂ ?_)
    rw [hV1]
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact hj₂ c' hc'

end MarkedWord

end Braid
