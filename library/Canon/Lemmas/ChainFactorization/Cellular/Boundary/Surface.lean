/-
The terms of the boundary of a surface are surfaces of one degree less.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Mathlib.Data.List.Rotate

/-!
# Degenerations of surfaces are surfaces

A component with word `V ++ U` in cyclic order becomes a component with word `U` and a new slot
`0`, a disc with word `V` and a new slot `1`, and an edge from `0` to `1`.  The first return of the
new boundary step to the old slots is the old step, so boundary circles and branes are unchanged.

## Main results

* `ChainFactorization.CellItem.degree_splitTerms`: a degeneration lowers the degree by one.
* `ChainFactorization.CellList.IsNodal.split`: a degeneration of a surface is a surface.
* `ChainFactorization.CellList.isNodal_boundaryTerms`: the terms of the boundary.
-/

universe u

namespace ChainFactorization

open List

variable {L : Type u}

/-- Neighbouring slots of a word are neighbours in the doubled word. -/
theorem infix_double {w A C : List (ℕ × Option L)} {a b : ℕ × Option L}
    (h : w = A ++ a :: b :: C) : [a.1, b.1] <:+: w.map Prod.fst ++ w.map Prod.fst :=
  ⟨A.map Prod.fst, C.map Prod.fst ++ w.map Prod.fst, by simp [h]⟩

/-- The last slot of a word and the first are neighbours in the doubled word. -/
theorem infix_wrap {w X T : List (ℕ × Option L)} {a b : ℕ × Option L} (h₁ : w = X ++ [a])
    (h₂ : w = b :: T) : [a.1, b.1] <:+: w.map Prod.fst ++ w.map Prod.fst := by
  refine ⟨X.map Prod.fst, T.map Prod.fst, ?_⟩
  conv_rhs => arg 1; rw [h₁]
  conv_rhs => arg 2; rw [h₂]
  simp

namespace CellItem

variable {W CI OI OO : Type}

/-- The cuts of a word are its decompositions in three. -/
theorem eq_of_mem_cuts {E : Type*} {w P B R : List E} (h : (P, B, R) ∈ cuts w) :
    w = P ++ B ++ R := by
  simp only [cuts, mem_flatMap, mem_map, mem_range, Prod.mk.injEq] at h
  obtain ⟨i, -, j, -, rfl, rfl, rfl⟩ := h
  rw [append_assoc, ← drop_drop, take_append_drop, take_append_drop]

/-- The three kinds of degeneration, with the words they come from. -/
theorem exists_of_mem_splitTerms {d : ℤ} {x : CellItem L W CI OI OO} {t}
    (ht : t ∈ x.splitTerms d) :
    ∃ (mk : List (ℕ × Option L) → CellItem L W CI OI OO) (w v V U : List (ℕ × Option L)),
      ((∀ z, mk z = disc z) ∧ 3 ≤ v.length ∧ 3 ≤ V.length + 1 ∨ ∃ c, ∀ z, mk z = annulus c z) ∧
        2 ≤ V.length ∧ x = mk w ∧ w ~r V ++ U ∧ v ~r U ++ [(0, lastBrane V)] ∧
        t.2 = [mk v, disc (V ++ [(1, lastBrane (V ++ U))]), edge 0 1] := by
  have hlast : ∀ {A P : List (ℕ × Option L)}, P ≠ [] →
      lastBrane (A ++ P) = lastBrane P := fun {A P} hP => by
    simp [lastBrane, getLast?_append_of_ne_nil _ hP]
  cases x with
  | disc w =>
    simp only [splitTerms, mem_filterMap] at ht
    obtain ⟨⟨P, B, R⟩, hc, hsome⟩ := ht
    by_cases hcond : P ≠ [] ∧ 2 ≤ B.length ∧ 2 ≤ P.length + R.length
    · rw [if_pos hcond] at hsome
      cases hsome
      obtain rfl := eq_of_mem_cuts hc
      refine ⟨disc, _, (splitWord P B R).1, B, R ++ P, Or.inl ⟨fun _ => rfl, ?_, ?_⟩,
        hcond.2.1, rfl, ?_, ?_, ?_⟩
      · simp [splitWord]
        omega
      · omega
      · have := @isRotated_append _ P (B ++ R)
        simpa using this
      · have := @isRotated_append _ (P ++ [(0, lastBrane B)]) R
        simpa [splitWord] using this
      · rw [← append_assoc, hlast hcond.1]
        rfl
    · rw [if_neg hcond] at hsome
      cases hsome
  | annulus c w =>
    simp only [splitTerms, mem_append, mem_filterMap] at ht
    rcases ht with ⟨⟨P, B, R⟩, hc, hsome⟩ | ⟨⟨P, M, R⟩, hc, hsome⟩
    · by_cases hcond : P ≠ [] ∧ 2 ≤ B.length
      · rw [if_pos hcond] at hsome
        cases hsome
        obtain rfl := eq_of_mem_cuts hc
        refine ⟨annulus c, P ++ B ++ R, (splitWord P B R).1, B, R ++ P, Or.inr ⟨c, fun _ => rfl⟩,
          hcond.2, rfl, ?_, ?_, ?_⟩
        · have := @isRotated_append _ P (B ++ R)
          simpa using this
        · have := @isRotated_append _ (P ++ [(0, lastBrane B)]) R
          simpa [splitWord] using this
        · rw [← append_assoc, hlast hcond.1]
          rfl
      · rw [if_neg hcond] at hsome
        cases hsome
    · by_cases hcond : P ≠ [] ∧ 2 ≤ P.length + R.length
      · rw [if_pos hcond] at hsome
        cases hsome
        obtain rfl := eq_of_mem_cuts hc
        refine ⟨annulus c, P ++ M ++ R, (0, lastBrane P) :: M, R ++ P, M,
          Or.inr ⟨c, fun _ => rfl⟩, by simp; omega, rfl, ?_, ?_, ?_⟩
        · have := @isRotated_append _ (P ++ M) R
          simpa using this
        · rw [hlast hcond.1]
          exact @isRotated_append _ [(0, lastBrane P)] M
        · have hPM : P ++ M ≠ [] := by simp [hcond.1]
          rw [append_assoc R P M, hlast hPM]
      · rw [if_neg hcond] at hsome
        cases hsome
  | freeDisc l => simp [splitTerms] at ht
  | edge a b => simp [splitTerms] at ht
  | closedIn c a => simp [splitTerms] at ht
  | openIn o a => simp [splitTerms] at ht
  | openOut o a => simp [splitTerms] at ht

/-- A degeneration lowers the degree by one. -/
theorem degree_splitTerms {d : ℤ} {x : CellItem L W CI OI OO} {t} (ht : t ∈ x.splitTerms d) :
    (t.2.map (CellItem.degree d)).sum = x.degree d - 1 := by
  obtain ⟨mk, w, v, V, U, hk, hV, rfl, hw, hv, h⟩ := exists_of_mem_splitTerms ht
  have lw := hw.perm.length_eq
  have lv := hv.perm.length_eq
  simp only [length_append, length_cons, length_nil] at lw lv
  rcases hk with ⟨hmk, h3, -⟩ | ⟨c, hmk⟩ <;>
    simp only [h, hmk, map_cons, map_nil, sum_cons, sum_nil, degree, cellDim, detCount,
      length_append, length_cons, length_nil]
  · have e : ((v.length - 3 : ℕ) : ℤ) + ((V.length + 1 - 3 : ℕ) : ℤ) + 1 =
        ((w.length - 3 : ℕ) : ℤ) := by omega
    linarith
  · have e : ((V.length + 1 - 3 : ℕ) : ℤ) + 2 = (V.length : ℤ) := by omega
    have e' : (v.length : ℤ) + V.length = w.length + 1 := by omega
    linarith

/-- Renamings that agree on the slots of an item rename it alike. -/
theorem mapSlots_eq_of_eq {f g : ℕ → ℕ} (x : CellItem L W CI OI OO)
    (hw : ∀ z ∈ x.word, f z.1 = g z.1) (he : ∀ a ∈ x.ends, f a = g a) :
    x.mapSlots f = x.mapSlots g := by
  cases x <;> simp [word, ends] at hw he <;> simp [mapSlots]
  · exact fun a b h => hw a b h
  · exact fun a b h => hw a b h
  · exact he
  · exact he
  · exact he
  · exact he

end CellItem

namespace CellList

open CellItem

variable {α β : OpenClosedBoundary L}

/-- The next slot read in a rotation of the word. -/
theorem next_of_infix {l : CellList α β} (hn : l.slots.Nodup) {x : CellItem L _ _ _ _}
    (hx : x ∈ l) {w : List (ℕ × Option L)} (hw : x.word ~r w) {a b : ℕ}
    (h : [a, b] <:+: w.map Prod.fst ++ w.map Prod.fst) : l.next a = b := by
  have hnx : (x.word.map Prod.fst).Nodup := by
    rw [slots_eq_flatten] at hn
    exact (nodup_flatten.1 hn).1 _ (mem_map.2 ⟨x, hx, rfl⟩)
  have hr := hw.map Prod.fst
  have ha : a ∈ x.word.map Prod.fst := by
    have := h.subset (mem_cons_self (a := a) (l := [b]))
    exact hr.mem_iff.2 (by simpa using this)
  rw [next_apply_of_mem_word hn hx ha, formPerm_eq_of_isRotated hnx hr,
    formPerm_eq_of_infix ((hr.perm.nodup_iff).1 hnx) h]

/-- The brane read in a rotation of the word. -/
theorem labelAfter_of_rotated {l : CellList α β} (hn : l.slots.Nodup) {x : CellItem L _ _ _ _}
    (hx : x ∈ l) {w : List (ℕ × Option L)} (hw : x.word ~r w) {z : ℕ × Option L} (hz : z ∈ w) :
    l.labelAfter z.1 = z.2 :=
  labelAfter_eq hn hx (hw.mem_iff.2 hz)

/-- A slot has a slot as opposite. -/
theorem IsNodal.opposite_mem_slots {l : CellList α β} (hl : l.IsNodal) {a : ℕ}
    (ha : a ∈ l.slots) : l.opposite a ∈ l.slots := by
  by_contra hc
  have h : l.opposite (l.opposite a) = l.opposite a :=
    opposite_apply_of_notMem fun hm => hc (hl.ends_perm.mem_iff.1 (by rwa [flatMap_def]))
  rw [l.opposite.injective h] at hc
  exact hc ha

/-- **A component at the front degenerates**: the general lemma for all three kinds. -/
theorem IsNodal.split_front {rest : CellList α β}
    {mk : List (ℕ × Option L) → CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)}
    (hmk : (∀ z, mk z = .disc z) ∨ ∃ c, ∀ z, mk z = .annulus c z)
    {w v V U : List (ℕ × Option L)} (hV : V ≠ []) (hw : w ~r V ++ U)
    (hv : v ~r U ++ [(0, lastBrane V)]) (hl : CellList.IsNodal (mk w :: rest))
    (h2 : ∀ a ∈ CellList.slots (mk w :: rest), 2 ≤ a) :
    CellList.IsNodal
      (mk v :: .disc (V ++ [(1, lastBrane (V ++ U))]) :: .edge 0 1 :: rest) := by
  set l : CellList α β := mk w :: rest with hldef
  set D : List (ℕ × Option L) := V ++ [(1, lastBrane (V ++ U))] with hDdef
  set l' : CellList α β := mk v :: .disc D :: .edge 0 1 :: rest with hldef'
  -- what a component of this kind carries
  have hword : ∀ z, (mk z).word = z := fun z => by
    rcases hmk with h | ⟨c, h⟩ <;> rw [h] <;> rfl
  have hends : ∀ z, (mk z).ends = [] := fun z => by
    rcases hmk with h | ⟨c, h⟩ <;> rw [h] <;> rfl
  -- slots
  have hsl : l'.slots.Perm (0 :: 1 :: l.slots) := by
    rw [perm_iff_count]
    intro a
    have e1 := (hv.perm.map Prod.fst).count_eq a
    have e2 := (hw.perm.map Prod.fst).count_eq a
    simp only [slots, hldef, hldef', flatMap_cons, hword] at e1 e2 ⊢
    simp [hDdef, CellItem.word, count_append, count_cons] at e1 e2 ⊢
    omega
  have hn : l.slots.Nodup := hl.nodup_slots
  have hn' : l'.slots.Nodup := by
    rw [hsl.nodup_iff]
    simp only [nodup_cons, mem_cons, not_or]
    exact ⟨⟨by omega, fun h => by have := h2 0 h; omega⟩,
      fun h => by have := h2 1 h; omega, hn⟩
  have hmem' : ∀ {a}, a ∈ l.slots → a ∈ l'.slots := fun {a} ha =>
    hsl.mem_iff.2 (mem_cons_of_mem _ (mem_cons_of_mem _ ha))
  -- opposite slots
  have hopp : ∀ a, a ∈ l.slots → l'.opposite a = l.opposite a := fun a ha => by
    have hne : ∀ b ∈ [0, 1], a ≠ b := fun b hb => by
      have := h2 a ha
      simp at hb
      omega
    have hne' : l.opposite a ≠ 0 ∧ l.opposite a ≠ 1 := by
      have := h2 _ (hl.opposite_mem_slots ha)
      omega
    simp only [CellList.opposite, CellItem.oppositeEnd, hldef, hldef', map_cons, prod_cons]
      at hne' ⊢
    have hf : ∀ z, (mk z).flip = 1 := fun z => by rcases hmk with h | ⟨c, h⟩ <;> rw [h] <;> rfl
    simp only [hf, one_mul] at hne' ⊢
    simp only [CellItem.flip, one_mul, Equiv.Perm.mul_apply] at hne' ⊢
    exact Equiv.swap_apply_of_ne_of_ne hne'.1 hne'.2
  have hmemE : CellItem.edge 0 1 ∈ l' := by simp [hldef']
  have hnodupE : (l'.map CellItem.ends).flatten.Nodup := by
    have hp : (l'.map CellItem.ends).flatten.Perm l'.slots := by
      refine Perm.trans ?_ hsl.symm
      simp only [hldef', map_cons, flatten_cons, hends, nil_append]
      simp only [CellItem.ends, nil_append, cons_append]
      refine (Perm.cons _ (Perm.cons _ ?_))
      refine Perm.trans (Perm.of_eq ?_) hl.ends_perm
      simp [hldef, hends, flatMap_def]
    exact hp.nodup_iff.2 hn'
  have hopp01 : l'.opposite 0 = 1 ∧ l'.opposite 1 = 0 := by
    have hm : [0, 1] ∈ l'.map CellItem.ends := mem_map.2 ⟨_, hmemE, rfl⟩
    rw [opposite_eq, prod_formPerm_apply_of_mem hnodupE hm mem_cons_self,
      prod_formPerm_apply_of_mem hnodupE hm (mem_cons_of_mem _ mem_cons_self)]
    simp
  -- the two new components and the old one
  have hx : mk w ∈ l := by simp [hldef]
  have hy : mk v ∈ l' := by simp [hldef']
  have hD : CellItem.disc D ∈ l' := by simp [hldef']
  have hxw : (mk w).word ~r V ++ U := by rw [hword]; exact hw
  have hyw : (mk v).word ~r U ++ [(0, lastBrane V)] := by rw [hword]; exact hv
  have hDw : (CellItem.disc D : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)).word ~r V ++ [(1, lastBrane (V ++ U))] := by
    rw [← hDdef]; exact IsRotated.refl _
  -- the brane after each slot
  have hafter : ∀ a ∈ l.slots, l'.labelAfter a = l.labelAfter a := fun a ha => by
    obtain ⟨⟨b, lb⟩, hb, rfl⟩ := mem_map.1 ha
    rw [hldef, flatMap_cons, mem_append, hword] at hb
    rcases hb with hb | hb
    · rw [labelAfter_eq hn hx (by rwa [hword])]
      rcases mem_append.1 (hw.mem_iff.1 hb) with hb' | hb'
      · exact labelAfter_of_rotated hn' hD hDw (mem_append_left _ hb')
      · exact labelAfter_of_rotated hn' hy hyw (mem_append_left _ hb')
    · obtain ⟨x, hxr, hbx⟩ := mem_flatMap.1 hb
      rw [labelAfter_eq hn (mem_cons_of_mem _ hxr) hbx,
        labelAfter_eq hn' (by simp [hldef', hxr]) hbx]
  have hafter0 : l'.labelAfter 0 = lastBrane V :=
    labelAfter_of_rotated hn' hy hyw (z := (0, lastBrane V)) (by simp)
  have hafter1 : l'.labelAfter 1 = lastBrane (V ++ U) :=
    labelAfter_of_rotated hn' hD hDw (z := (1, lastBrane (V ++ U))) (by simp)
  obtain ⟨V₀, vl, rfl⟩ : ∃ V₀ vl, V = V₀ ++ [vl] :=
    ⟨_, _, (dropLast_concat_getLast hV).symm⟩
  have hlastV : lastBrane (V₀ ++ [vl]) = vl.2 := by simp [lastBrane]
  have hafterV : l.labelAfter vl.1 = vl.2 := labelAfter_of_rotated hn hx hxw (by simp)
  have hvl : vl.1 ∈ l.slots :=
    mem_map_of_mem (mem_flatMap.2 ⟨_, hx, hxw.mem_iff.2 (by simp)⟩)
  have hnextV : l'.next vl.1 = 1 := next_of_infix hn' hD hDw
    ⟨V₀.map Prod.fst, (V₀ ++ [vl] ++ [(1, lastBrane (V₀ ++ [vl] ++ U))]).map Prod.fst, by simp⟩
  -- the step from each old slot
  have hstep : ∀ a ∈ l.slots,
      l'.next a = l.next a ∨
      (l'.next a = 0 ∧ l'.next 1 = l.next a ∧ l'.labelAfter 1 = l.labelAfter a) ∨
      (l'.next a = 1 ∧ l'.next 0 = l.next a ∧ l'.labelAfter 0 = l.labelAfter a) ∨
      (l'.next a = 1 ∧ l'.next 0 = 0 ∧ l'.next 1 = l.next a ∧
        l'.labelAfter 0 = l.labelAfter a ∧ l'.labelAfter 1 = l.labelAfter a) := fun a ha => by
    obtain ⟨⟨b, lb⟩, hb, rfl⟩ := mem_map.1 ha
    rw [hldef, flatMap_cons, mem_append, hword] at hb
    rcases hb with hb | hb
    · rcases mem_append.1 (hw.mem_iff.1 hb) with hb' | hb'
      · rcases mem_append.1 hb' with hb₀ | hbl
        · -- inside `V`
          left
          obtain ⟨A, C, rfl⟩ := append_of_mem hb₀
          obtain ⟨z, C', hC⟩ : ∃ z C', C ++ [vl] = z :: C' := exists_cons_of_ne_nil (by simp)
          have key : ∀ X : List (ℕ × Option L),
              A ++ (b, lb) :: C ++ [vl] ++ X = A ++ (b, lb) :: z :: (C' ++ X) := fun X =>
            calc A ++ (b, lb) :: C ++ [vl] ++ X = A ++ (b, lb) :: ((C ++ [vl]) ++ X) := by simp
              _ = A ++ (b, lb) :: z :: (C' ++ X) := by rw [hC, cons_append]
          rw [next_of_infix hn' hD hDw (infix_double (key _)),
            next_of_infix hn hx hxw (infix_double (key _))]
        · -- the last slot of `V`
          obtain rfl := mem_singleton.1 hbl
          obtain ⟨h₀, T, hT⟩ : ∃ h₀ T, V₀ ++ [(b, lb)] = h₀ :: T := exists_cons_of_ne_nil hV
          rcases eq_nil_or_concat U with rfl | ⟨U₀, ul, rfl⟩
          · refine Or.inr (Or.inr (Or.inr ⟨hnextV, next_of_infix hn' hy hyw ⟨[], [], by simp⟩,
              ?_, by rw [hafter0, hafterV, hlastV], by rw [hafter1, hafterV, append_nil, hlastV]⟩))
            rw [next_of_infix hn hx hxw (b := h₀.1) (infix_wrap (X := V₀) (T := T) (a := (b, lb))
                (append_nil _) (by rw [append_nil, hT])),
              next_of_infix hn' hD hDw (b := h₀.1) (infix_wrap (X := V₀ ++ [(b, lb)])
                (a := (1, _)) rfl (by rw [hT]; rfl))]
          · obtain ⟨u₀, T', hT'⟩ : ∃ u₀ T', U₀.concat ul = u₀ :: T' :=
              exists_cons_of_ne_nil (by simp)
            refine Or.inr (Or.inr (Or.inl ⟨hnextV, ?_, by rw [hafter0, hafterV, hlastV]⟩))
            rw [next_of_infix hn hx hxw (b := u₀.1) (infix_double (A := V₀) (a := (b, lb))
                (C := T') (by rw [hT', append_assoc]; rfl)),
              next_of_infix hn' hy hyw (b := u₀.1) (infix_wrap (X := U₀.concat ul)
                (a := (0, _)) rfl (by rw [hT']; rfl))]
      · -- inside `U`
        obtain ⟨A, C, rfl⟩ := append_of_mem hb'
        rcases C with _ | ⟨z, C⟩
        · obtain ⟨h₀, T, hT⟩ : ∃ h₀ T, V₀ ++ [vl] = h₀ :: T := exists_cons_of_ne_nil hV
          have hlast : lastBrane (V₀ ++ [vl] ++ (A ++ [(b, lb)])) = lb := by
            rw [← append_assoc, lastBrane, getLast?_concat, Option.bind_some]
          refine Or.inr (Or.inl ⟨next_of_infix hn' hy hyw (infix_double (A := A) (a := (b, lb))
            (b := (0, lastBrane (V₀ ++ [vl]))) (C := []) (by simp)), ?_, ?_⟩)
          · rw [next_of_infix hn hx hxw (b := h₀.1) (infix_wrap (X := V₀ ++ [vl] ++ A)
                (a := (b, lb)) (append_assoc _ _ _).symm (by rw [hT]; rfl)),
              next_of_infix hn' hD hDw (b := h₀.1) (infix_wrap (X := V₀ ++ [vl])
                (a := (1, _)) rfl (by rw [hT]; rfl))]
          · rw [hafter1, labelAfter_eq hn hx (by rwa [hword]), hlast]
        · left
          rw [next_of_infix hn' hy hyw (b := z.1) (infix_double (A := A) (a := (b, lb))
              (C := C ++ [(0, lastBrane (V₀ ++ [vl]))]) (by simp)),
            next_of_infix hn hx hxw (b := z.1) (infix_double (A := V₀ ++ [vl] ++ A) (a := (b, lb))
              (C := C) (by simp))]
    · -- another component
      left
      obtain ⟨x, hxr, hbx⟩ := mem_flatMap.1 hb
      rw [next_apply_of_mem_word hn' (by simp [hldef', hxr]) (mem_map_of_mem hbx),
        next_apply_of_mem_word hn (mem_cons_of_mem _ hxr) (mem_map_of_mem hbx)]
  -- branes before the slots
  have hbefore : ∀ a ∈ l.slots, l'.labelBefore a = l.labelBefore a := fun a ha => by
    obtain ⟨b, rfl⟩ := l.next.surjective a
    have hb : b ∈ l.slots := by simpa using next_symm_mem_of_nodup ha
    rw [labelBefore_next]
    rcases hstep b hb with h | ⟨-, h, hb'⟩ | ⟨-, h, hb'⟩ | ⟨-, -, h, -, hb'⟩
    · rw [← h, labelBefore_next, hafter b hb]
    all_goals rw [← h, labelBefore_next, hb']
  have hbefore0 : l'.labelBefore 0 = lastBrane (V₀ ++ [vl] ++ U) := by
    rcases eq_nil_or_concat U with rfl | ⟨U₀, ul, rfl⟩
    · have h0 : l'.next 0 = 0 := next_of_infix hn' hy hyw ⟨[], [], by simp⟩
      conv_lhs => rw [← h0, labelBefore_next, hafter0]
      rw [append_nil]
    · have h0 : l'.next ul.1 = 0 := next_of_infix hn' hy hyw
        ⟨U₀.map Prod.fst, (U₀.concat ul ++ [(0, lastBrane (V₀ ++ [vl]))]).map Prod.fst, by simp⟩
      conv_lhs => rw [← h0, labelBefore_next]
      rw [labelAfter_of_rotated hn' hy hyw (z := ul) (by simp), concat_eq_append, ← append_assoc,
        lastBrane, getLast?_concat, Option.bind_some]
  have hbefore1 : l'.labelBefore 1 = lastBrane (V₀ ++ [vl]) := by
    rw [← hnextV, labelBefore_next, hafter _ hvl, hafterV, hlastV]
  -- boundary circles
  have hS : ∀ a ∈ l.slots, l.faceStep a ∈ l.slots := fun a ha => by
    rw [faceStep, Equiv.Perm.mul_apply]
    exact hl.opposite_mem_slots (next_mem_of_nodup hn ha)
  have hret : ∀ a ∈ {a | a ∈ l.slots}, l.faceStep a ∈ {a | a ∈ l.slots} ∧ ∃ k : ℕ, 0 < k ∧
      (l'.faceStep ^ k) a = l.faceStep a ∧
        ∀ i, 0 < i → i < k → (l'.faceStep ^ i) a ∉ {a | a ∈ l.slots} := by
    intro a (ha : a ∈ l.slots)
    refine ⟨hS a ha, ?_⟩
    have hlow : ∀ z, z < 2 → z ∉ {a | a ∈ l.slots} := fun z hz (hzm : z ∈ l.slots) => by
      have := h2 z hzm
      omega
    have hf : ∀ z, l'.faceStep z = l'.opposite (l'.next z) := fun z => rfl
    have hlast : l'.opposite (l.next a) = l.faceStep a :=
      hopp _ (next_mem_of_nodup hn ha)
    rcases hstep a ha with h | ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨h, h0, h', -, -⟩
    · exact ⟨1, one_pos, by rw [pow_one, hf, h, hlast], fun i hi hi' => by omega⟩
    · refine ⟨2, two_pos, ?_, fun i hi hi' => ?_⟩
      · rw [pow_two, Equiv.Perm.mul_apply, hf a, h, hopp01.1, hf, h', hlast]
      · obtain rfl : i = 1 := by omega
        rw [pow_one, hf, h, hopp01.1]
        exact hlow 1 one_lt_two
    · refine ⟨2, two_pos, ?_, fun i hi hi' => ?_⟩
      · rw [pow_two, Equiv.Perm.mul_apply, hf a, h, hopp01.2, hf, h', hlast]
      · obtain rfl : i = 1 := by omega
        rw [pow_one, hf, h, hopp01.2]
        exact hlow 0 two_pos
    · refine ⟨3, by omega, ?_, fun i hi hi' => ?_⟩
      · rw [pow_succ, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf a, h, hopp01.2,
          hf 0, h0, hopp01.1, hf, h', hlast]
      · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · rw [pow_one, hf, h, hopp01.2]
          exact hlow 0 two_pos
        · rw [pow_two, Equiv.Perm.mul_apply, hf a, h, hopp01.2, hf, h0, hopp01.1]
          exact hlow 1 one_lt_two
  have hcyc := fun {a b : ℕ} (ha : a ∈ l.slots) (hb : b ∈ l.slots) =>
    sameCycle_iff_of_firstReturn hret (x := a) (z := b) ha hb
  have hci : l'.closedInSlots = l.closedInSlots := by
    rcases hmk with h | ⟨c, h⟩ <;>
      simp [closedInSlots, hldef, hldef', filterMap_cons, h, CellItem.closedInIndex]
  have hcmem : ∀ b ∈ l'.closedInSlots, b ∈ l.slots := fun b hb => by
    rw [hci] at hb
    obtain ⟨c, hc⟩ := mem_closedInSlots.1 hb
    exact hl.end_mem_slots hc (by simp [CellItem.ends])
  have hrest : ∀ x ∈ l', x.ends ≠ [] → x = .edge 0 1 ∨ x ∈ l := fun x hx hne => by
    simp only [hldef', mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact absurd (hends v) hne
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr (mem_cons_of_mem _ hx)
  exact ⟨hn', by
        refine Perm.trans ?_ hsl.symm
        simp only [hldef', flatMap_cons, hends, nil_append]
        simp only [CellItem.ends, nil_append, cons_append]
        refine (Perm.cons _ (Perm.cons _ ?_))
        refine Perm.trans (Perm.of_eq ?_) hl.ends_perm
        simp [hldef, hends], by
        refine Perm.trans (Perm.of_eq ?_) hl.annulus_perm
        rcases hmk with h | ⟨c, h⟩ <;>
          simp [hldef, hldef', filterMap_cons, h, CellItem.annulusIndex], by
        refine Perm.trans (Perm.of_eq ?_) hl.closedIn_perm
        rcases hmk with h | ⟨c, h⟩ <;>
          simp [hldef, hldef', filterMap_cons, h, CellItem.closedInIndex], by
        refine Perm.trans (Perm.of_eq ?_) hl.openIn_perm
        rcases hmk with h | ⟨c, h⟩ <;>
          simp [hldef, hldef', filterMap_cons, h, CellItem.openInIndex], by
        refine Perm.trans (Perm.of_eq ?_) hl.openOut_perm
        rcases hmk with h | ⟨c, h⟩ <;>
          simp [hldef, hldef', filterMap_cons, h, CellItem.openOutIndex], fun z hz => by
        simp only [hldef', mem_cons] at hz
        rcases hz with hz | hz | hz | hz
        · have := congrArg CellItem.word hz
          rw [hword] at this
          rintro rfl
          have hlen := hv.perm.length_eq
          simp [← (show ([] : List (ℕ × Option L)) = v from this)] at hlen
        · cases hz
          simp [hDdef]
        · cases hz
        · exact hl.disc_ne_nil z (mem_cons_of_mem _ hz), fun c z hz => by
        simp only [hldef', mem_cons] at hz
        rcases hz with hz | hz | hz | hz
        · have := congrArg CellItem.word hz
          rw [hword] at this
          rintro rfl
          have hlen := hv.perm.length_eq
          simp [← (show ([] : List (ℕ × Option L)) = v from this)] at hlen
        · cases hz
        · cases hz
        · exact hl.annulus_ne_nil c z (mem_cons_of_mem _ hz), fun p q hpq => by
        rcases hrest _ hpq (by simp [CellItem.ends]) with h | h
        · cases h
          exact ⟨hafter0.trans hbefore1.symm, hafter1.trans hbefore0.symm⟩
        · have hp := hl.end_mem_slots h (a := p) (by simp [CellItem.ends])
          have hq := hl.end_mem_slots h (a := q) (by simp [CellItem.ends])
          rw [hafter p hp, hafter q hq, hbefore p hp, hbefore q hq]
          exact hl.edge_labels p q h, fun o p hp => by
        rcases hrest _ hp (by simp [CellItem.ends]) with h | h
        · cases h
        · have hp' := hl.end_mem_slots h (a := p) (by simp [CellItem.ends])
          rw [hafter p hp', hbefore p hp']
          exact hl.openIn_labels o p h, fun o p hp => by
        rcases hrest _ hp (by simp [CellItem.ends]) with h | h
        · cases h
        · have hp' := hl.end_mem_slots h (a := p) (by simp [CellItem.ends])
          rw [hafter p hp', hbefore p hp']
          exact hl.openOut_labels o p h, fun o p hp => by
        rcases hrest _ hp (by simp [CellItem.ends]) with h | h
        · cases h
        · have hp' := hl.end_mem_slots h (a := p) (by simp [CellItem.ends])
          rw [hafter p hp', hbefore p hp']
          exact hl.closedIn_labels o p h, fun a ha hna => by
        have main : ∀ z ∈ l.slots, l.labelAfter z = none → l'.faceStep.SameCycle a z →
            ∃ b ∈ l'.closedInSlots, l'.faceStep.SameCycle a b := fun z hz hzn haz => by
          obtain ⟨b, hb, hzb⟩ := hl.closed_face z hz hzn
          exact ⟨b, hci ▸ hb, haz.trans ((hcyc hz (hcmem b (hci ▸ hb))).1 hzb)⟩
        have hto0 : l'.faceStep vl.1 = 0 := by
          rw [faceStep, Equiv.Perm.mul_apply, hnextV, hopp01.2]
        rcases mem_cons.1 (hsl.mem_iff.1 ha) with rfl | ha'
        · refine main _ hvl (by rw [hafterV, ← hlastV, ← hafter0, hna]) ?_
          exact (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, hto0]⟩)
        rcases mem_cons.1 ha' with rfl | ha'
        · rcases eq_nil_or_concat U with rfl | ⟨U₀, ul, rfl⟩
          · refine main _ hvl (by rw [hafterV, ← hlastV, ← append_nil (V₀ ++ [vl]), ← hafter1, hna])
              (Equiv.Perm.SameCycle.symm ⟨2, ?_⟩)
            have h0 : l'.next 0 = 0 := next_of_infix hn' hy hyw ⟨[], [], by simp⟩
            rw [zpow_two, Equiv.Perm.mul_apply, hto0, faceStep, Equiv.Perm.mul_apply, h0,
              hopp01.1]
          · have hul : ul.1 ∈ l.slots :=
              mem_map_of_mem (mem_flatMap.2 ⟨_, hx, hxw.mem_iff.2 (by simp)⟩)
            have h0 : l'.next ul.1 = 0 := next_of_infix hn' hy hyw
              ⟨U₀.map Prod.fst, (U₀.concat ul ++ [(0, lastBrane (V₀ ++ [vl]))]).map Prod.fst,
                by simp⟩
            refine main _ hul ?_ (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
            · rw [labelAfter_of_rotated hn hx hxw (z := ul) (by simp), ← hna, hafter1,
                concat_eq_append, ← append_assoc, lastBrane, getLast?_concat, Option.bind_some]
            · rw [zpow_one, faceStep, Equiv.Perm.mul_apply, h0, hopp01.1]
        · exact main a ha' (by rw [← hafter a ha', hna]) (Equiv.Perm.SameCycle.refl _ _),
    fun a ha b hb hab => by
        refine hl.closed_face_unique a (hci ▸ ha) b (hci ▸ hb) ?_
        exact (hcyc (hcmem a ha) (hcmem b hb)).2 hab⟩

/-- **A degeneration of a surface is a surface.** -/
theorem IsNodal.split {pre post : CellList α β} {x}
    (h : CellList.IsNodal (pre ++ x :: post))
    (h2 : ∀ a ∈ CellList.slots (pre ++ x :: post), 2 ≤ a) {d : ℤ} {t}
    (ht : t ∈ CellItem.splitTerms d x) : CellList.IsNodal (pre ++ t.2 ++ post) := by
  obtain ⟨mk, w, v, V, U, hk, hV, rfl, hw, hv, e⟩ := exists_of_mem_splitTerms ht
  have p : (pre ++ mk w :: post).Perm (mk w :: (pre ++ post)) := perm_middle
  have hs : (CellList.slots (pre ++ mk w :: post)).Perm
      (CellList.slots (mk w :: (pre ++ post) : CellList α β)) := (p.flatMap_right _).map _
  have hmk : (∀ z, mk z = .disc z) ∨ ∃ c, ∀ z, mk z = .annulus c z :=
    hk.imp (fun hz => hz.1) id
  have h' := (h.of_perm p).split_front hmk (ne_nil_of_length_pos (by omega)) hw hv
    fun a ha => h2 a (hs.mem_iff.2 ha)
  refine h'.of_perm ?_
  rw [e, append_assoc]
  exact perm_append_comm_assoc [mk v, .disc _, .edge 0 1] pre post

/-- The terms of a splitting of a list split one of its items. -/
theorem exists_of_mem_splitList {W CI OI OO : Type} {d : ℤ} :
    ∀ {g : List (CellItem L W CI OI OO)} {t}, t ∈ CellList.splitList d g →
      ∃ (pre : List (CellItem L W CI OI OO)) (x : CellItem L W CI OI OO)
        (post : List (CellItem L W CI OI OO)), g = pre ++ x :: post ∧
          ∃ u ∈ x.splitTerms d, t.2 = pre ++ u.2 ++ post
  | [], t, h => by simp [splitList] at h
  | x :: g, t, h => by
    simp only [splitList, mem_append, mem_map] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ⟨[], x, g, rfl, u, hu, rfl⟩
    · obtain ⟨pre, y, post, rfl, u', hu', e⟩ := exists_of_mem_splitList hu
      exact ⟨x :: pre, y, post, rfl, u', hu', by simp [e]⟩

/-- Moving the slots of a surface up by two is a renaming of all slots. -/
theorem IsNodal.exists_map_shift {l : CellList α β} (hl : l.IsNodal) :
    ∃ f : Equiv.Perm ℕ, l.map (CellItem.mapSlots (· + 2)) = l.map (CellItem.mapSlots f) := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ l.slots, a < n :=
    ⟨l.slots.sum + 1, fun a ha => Nat.lt_succ_of_le (le_sum_of_mem ha)⟩
  obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm ℕ, ∀ a < n, f a = a + 2 :=
    ⟨{ toFun := fun a => if a < n then a + 2 else if a < n + 2 then a - n else a
       invFun := fun b => if b < 2 then b + n else if b < n + 2 then b - 2 else b
       left_inv := fun a => by
        simp only
        split_ifs <;> omega
       right_inv := fun b => by
        simp only
        split_ifs <;> omega }, fun a ha => if_pos ha⟩
  refine ⟨f, map_congr_left fun x hx => ?_⟩
  refine (CellItem.mapSlots_eq_of_eq x (fun z hz => ?_) fun a ha => ?_).symm
  · exact hf _ (hn _ (mem_map_of_mem (mem_flatMap.2 ⟨x, hx, hz⟩)))
  · exact hf _ (hn _ (hl.end_mem_slots hx ha))

/-- A surface with its slots moved up by two, to make room for two new ones, is a surface. -/
theorem IsNodal.map_shift {l : CellList α β} (hl : l.IsNodal) :
    CellList.IsNodal (l.map (CellItem.mapSlots (· + 2)) : CellList α β) := by
  obtain ⟨f, hf⟩ := hl.exists_map_shift
  rw [hf]
  exact hl.map_slots f

/-- **The terms of the boundary of a surface are surfaces of one degree less.** -/
theorem isNodal_boundaryTerms (d : ℤ) {l : CellList α β} (hl : l.IsNodal) {t}
    (ht : t ∈ l.boundaryTerms d) : t.2.IsNodal ∧ t.2.degree d = l.degree d - 1 := by
  obtain ⟨pre, x, post, hg, u, hu, e⟩ := exists_of_mem_splitList ht
  have hsurf : CellList.IsNodal (pre ++ x :: post) := hg ▸ hl.map_shift
  refine ⟨e ▸ hsurf.split (fun a ha => ?_) hu, ?_⟩
  · rw [← hg] at ha
    simp [slots, flatMap_map, map_flatMap, word_mapSlots] at ha
    omega
  · have hd : CellList.degree (pre ++ x :: post) d = l.degree d := by
      rw [← hg, CellList.degree, CellList.degree, map_map]
      exact congrArg List.sum (map_congr_left fun y _ => degree_mapSlots d y _)
    simp only [CellList.degree, e, map_append, map_cons, sum_append, sum_cons] at hd ⊢
    rw [degree_splitTerms hu]
    omega

end CellList

end ChainFactorization
