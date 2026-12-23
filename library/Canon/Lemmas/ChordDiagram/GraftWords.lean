/-
Grafting the Gauss code of a diagram on two circles into a Gauss code: the combinatorics.
-/
import Canon.Lemmas.ChordDiagram.Splice

/-!
# Grafting words into Gauss codes

A chord diagram on two circles is grafted into the `i`-th circle of a chord diagram on `k` circles
by splicing its first circle into that circle and keeping its second circle as a new last one.
The arc spliced in is not closed, but together with the new circle it is, and a foot may be moved
across it: moved once round the new circle it comes back to the same diagram.

## Main results

* `ChordDiagram.Space.ofWords_insertAt_stretch_circle`: moving a foot across a stretch that is
  closed together with another circle.
* `ChordDiagram.Space.ofWords_graftWords_congr`: the class of a graft depends only on the
  diagrams.
* `ChordDiagram.Space.graftWords_fourTerm_left`, `ChordDiagram.Space.graftWords_fourTerm_right`:
  grafting respects the four-term relations.
-/

noncomputable section

namespace ChordDiagram

variable {k : ℕ} (R : Type*) [CommRing R]

/-- **A stretch closed with a circle.**  If every letter other than `b` of a stretch of a circle
and of a second circle occurs twice among the two, the foot of `b` may be moved from one end of
the stretch to the other. -/
theorem Space.ofWords_insertAt_stretch_circle {w : Fin k → List ℕ} {b : ℕ}
    (h : IsCodeMissing w b) {c d : Fin k} (hcd : c ≠ d) (l₁ s l₂ : List ℕ)
    (hwc : w c = l₁ ++ s ++ l₂) (hs : ∀ x ∈ s ++ w d, x ≠ b → (s ++ w d).count x = 2) :
    Space.ofWords R (insertAt w c (l₁.length + s.length) b)
      = Space.ofWords R (insertAt w c l₁.length b) := by
  set T := s ++ w d with hT
  let pos : ℕ → Fin k × ℕ := fun t =>
    if t < s.length then (c, l₁.length + t) else (d, t - s.length)
  let G : Fin k × ℕ → Space R k := fun q => Space.ofWords R (insertAt w q.1 q.2 b)
  let H : Fin k × ℕ → Space R k := fun q => G q - G (q.1, q.2 + 1)
  have hget : ∀ t : Fin T.length, (w (pos t).1)[(pos t).2]? = some T[t] := by
    intro t
    by_cases ht : (t : ℕ) < s.length
    · simp only [pos, ht, if_true, hwc]
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left ht, Fin.getElem_fin]
      simp [hT, List.getElem_append_left ht]
    · simp only [pos, ht, if_false]
      have htl : (t : ℕ) - s.length < (w d).length := by
        have := t.2
        simp only [hT, List.length_append] at this
        omega
      rw [List.getElem?_eq_getElem htl, Fin.getElem_fin]
      simp [hT, List.getElem_append_right (Nat.le_of_not_lt ht)]
  have hinj : ∀ x y : Fin T.length, pos x = pos y → x = y := by
    intro x y hxy
    apply Fin.ext
    simp only [pos] at hxy
    split_ifs at hxy with hx hy hy <;> rw [Prod.mk.injEq] at hxy
    · omega
    · exact absurd hxy.1 hcd
    · exact absurd hxy.1 hcd.symm
    · omega
  -- the steps across the feet of one chord cancel
  have key : ∑ t : Fin T.length, H (pos t) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin T.length => T[t]) (t := T.toFinset)
      (fun t _ => List.mem_toFinset.mpr (List.getElem_mem t.2))]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hab : a = b
    · refine Finset.sum_eq_zero fun t ht => ?_
      have h1 : (w (pos t).1)[(pos t).2]? = some b := by
        rw [hget t, (Finset.mem_filter.mp ht).2, hab]
      show G (pos t) - G ((pos t).1, (pos t).2 + 1) = 0
      simp only [G, insertAt_succ_of_getElem? w _ h1, sub_self]
    have hcard : (Finset.univ.filter fun t : Fin T.length => T[t] = a).card = 2 := by
      rw [card_filter_getElem_eq_count, hs a (List.mem_toFinset.mp ha) hab]
    obtain ⟨x, y, hxy, hfib⟩ := Finset.card_eq_two.mp hcard
    rw [hfib, Finset.sum_pair hxy]
    have hmem : ∀ t ∈ ({x, y} : Finset (Fin T.length)), T[t] = a := fun t ht => by
      rw [← hfib] at ht
      exact (Finset.mem_filter.mp ht).2
    have k1 : (w (pos x).1)[(pos x).2]? = some a := by rw [hget x, hmem x (by simp)]
    have k2 : (w (pos y).1)[(pos y).2]? = some a := by rw [hget y, hmem y (by simp)]
    have rel := Space.fourTerm_relation R h k1 k2 fun hcon => hxy (hinj x y hcon)
    show G (pos x) - G ((pos x).1, (pos x).2 + 1) + (G (pos y) - G ((pos y).1, (pos y).2 + 1)) = 0
    rw [← rel]
    abel
  -- the steps telescope, and once round the circle changes nothing
  rw [Fin.sum_univ_eq_sum_range (fun t => H (pos t)) T.length, hT, List.length_append,
    Finset.sum_range_add] at key
  have e₁ : ∑ t ∈ Finset.range s.length, H (pos t)
      = ∑ t ∈ Finset.range s.length, (G (c, l₁.length + t) - G (c, l₁.length + (t + 1))) :=
    Finset.sum_congr rfl fun t ht => by
      simp only [H, pos, Finset.mem_range.mp ht, if_true, Nat.add_assoc]
  have e₂ : ∑ t ∈ Finset.range (w d).length, H (pos (s.length + t))
      = ∑ t ∈ Finset.range (w d).length, (G (d, t) - G (d, t + 1)) :=
    Finset.sum_congr rfl fun t _ => by
      simp only [H, pos, Nat.not_lt.mpr (Nat.le_add_right _ t), if_false, Nat.add_sub_cancel_left]
  have hround : G (d, (w d).length) = G (d, 0) := by
    refine Space.ofWords_of_isRotated R fun e => ?_
    unfold insertAt
    by_cases he : e = d
    · subst he
      rw [Function.update_self, Function.update_self, List.insertIdx_zero,
        List.insertIdx_length_self]
      exact ⟨1, by simp⟩
    · rw [Function.update_of_ne he, Function.update_of_ne he]
  rw [e₁, e₂, Finset.sum_range_sub' (fun t => G (c, l₁.length + t)),
    Finset.sum_range_sub' (fun t => G (d, t)), hround, sub_self, add_zero, Nat.add_zero] at key
  exact (sub_eq_zero.mp key).symm

/-- Moving a foot from the front of a stretch closed with another circle to its end. -/
theorem Space.ofWords_update_slide_circle {W : Fin k → List ℕ} {x : ℕ} (hW : IsCodeMissing W x)
    {i j : Fin k} (hij : i ≠ j) (U t : List ℕ) (hWi : W i = U ++ t)
    (hU : ∀ z ∈ U ++ W j, z ≠ x → (U ++ W j).count z = 2) :
    Space.ofWords R (Function.update W i (U ++ x :: t))
      = Space.ofWords R (Function.update W i (x :: (U ++ t))) := by
  have h := Space.ofWords_insertAt_stretch_circle R hW hij [] U t (by simpa using hWi) hU
  have e1 : insertAt W i (([] : List ℕ).length + U.length) x
      = Function.update W i (U ++ x :: t) := by
    unfold insertAt
    rw [hWi, List.length_nil, zero_add, insertIdx_append_length]
  have e2 : insertAt W i ([] : List ℕ).length x = Function.update W i (x :: (U ++ t)) := by
    unfold insertAt
    rw [hWi, List.length_nil, List.insertIdx_zero]
  rw [e1, e2] at h
  exact h

/-- The class does not depend on where a word closed with another circle is cut open. -/
theorem Space.ofWords_prependAt_rotate_circle {W : Fin k → List ℕ} {i j : Fin k} (hij : i ≠ j)
    {U : List ℕ} (hc : IsCode (prependAt W i U)) (hU : ∀ z ∈ U ++ W j, (U ++ W j).count z = 2)
    (n : ℕ) : Space.ofWords R (prependAt W i (U.rotate n)) = Space.ofWords R (prependAt W i U) := by
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rw [← ih, ← List.rotate_rotate]
    have hc' : IsCode (prependAt W i (U.rotate n)) := by
      rw [isCode_iff_count] at hc ⊢
      intro a
      rw [count_flat_prependAt, (List.rotate_perm U n).count_eq, ← count_flat_prependAt]
      exact hc a
    have hU' : ∀ z ∈ U.rotate n ++ W j, (U.rotate n ++ W j).count z = 2 := fun z hz => by
      rw [List.count_append, (List.rotate_perm U n).count_eq, ← List.count_append]
      exact hU z (by simpa using hz)
    generalize U.rotate n = V at hc' hU'
    cases V with
    | nil => rw [List.rotate_nil]
    | cons y V' =>
      have e : (y :: V').rotate 1 = V' ++ [y] := by simp
      rw [e]
      have hfront : insertAt (prependAt W i V') i 0 y = prependAt W i (y :: V') := by
        unfold insertAt
        rw [List.insertIdx_zero, prependAt_self]
        unfold prependAt
        rw [Function.update_idem, List.cons_append]
      have hmiss : IsCodeMissing (prependAt W i V') y :=
        IsCodeMissing.of_isCode_insertAt (Nat.zero_le _) (hfront.symm ▸ hc')
      have h := Space.ofWords_update_slide_circle R hmiss hij V' (W i) (prependAt_self W i V')
        fun z hz hzy => by
          rw [prependAt_of_ne _ hij.symm] at hz ⊢
          have := hU' z (by simpa using Or.inr (List.mem_append.mp hz))
          rwa [List.cons_append, List.count_cons_of_ne (Ne.symm hzy)] at this
      have e1 : Function.update (prependAt W i V') i (V' ++ y :: W i)
          = prependAt W i (V' ++ [y]) := by
        unfold prependAt
        rw [Function.update_idem]
        simp
      have e2 : Function.update (prependAt W i V') i (y :: (V' ++ W i))
          = prependAt W i (y :: V') := by
        unfold prependAt
        rw [Function.update_idem]
        simp
      rw [e1, e2] at h
      exact h

/-- The class does not change when the first letter of the word grafted into is moved to its
end. -/
theorem Space.ofWords_prependAt_rotate_one_base_circle {W : Fin k → List ℕ} {i j : Fin k}
    (hij : i ≠ j) {U : List ℕ} (hc : IsCode (prependAt W i U))
    (hU : ∀ z ∈ U ++ W j, (U ++ W j).count z = 2) :
    Space.ofWords R (prependAt (Function.update W i ((W i).rotate 1)) i U)
      = Space.ofWords R (prependAt W i U) := by
  cases hwi : W i with
  | nil => rw [List.rotate_nil, ← hwi, Function.update_eq_self]
  | cons x t =>
    have e : (x :: t).rotate 1 = t ++ [x] := by simp
    rw [e]
    have hWi : prependAt (Function.update W i t) i U i = U ++ t := by
      rw [prependAt_self, Function.update_self]
    have hins : insertAt (prependAt (Function.update W i t) i U) i U.length x
        = prependAt W i U := by
      unfold insertAt
      rw [hWi, insertIdx_append_length]
      unfold prependAt
      rw [Function.update_idem, Function.update_idem, hwi]
    have hmiss : IsCodeMissing (prependAt (Function.update W i t) i U) x :=
      IsCodeMissing.of_isCode_insertAt (by rw [hWi]; simp) (hins.symm ▸ hc)
    have h := Space.ofWords_update_slide_circle R hmiss hij U t hWi fun z hz _ => by
      rw [prependAt_of_ne _ hij.symm, Function.update_of_ne hij.symm] at hz ⊢
      exact hU z hz
    have e1 : Function.update (prependAt (Function.update W i t) i U) i (U ++ x :: t)
        = prependAt W i U := by
      unfold prependAt
      rw [Function.update_idem, Function.update_idem, hwi]
    rw [e1] at h
    rw [h]
    apply Space.ofWords_of_isRotated
    intro c
    by_cases hc' : c = i
    · subst hc'
      rw [Function.update_self, prependAt_self, Function.update_self]
      refine ⟨1, ?_⟩
      have e3 : (x :: (U ++ t)).rotate 1 = U ++ t ++ [x] := by simp
      rw [e3, List.append_assoc]
    · rw [Function.update_of_ne hc', prependAt_of_ne _ hc', prependAt_of_ne _ hc',
        Function.update_of_ne hc', Function.update_of_ne hc']

/-- The class does not depend on the starting points of the words grafted into. -/
theorem Space.ofWords_prependAt_of_isRotated_circle {W W' : Fin k → List ℕ} {i j : Fin k}
    (hij : i ≠ j) {U : List ℕ} (hc : IsCode (prependAt W i U))
    (hU : ∀ z ∈ U ++ W j, (U ++ W j).count z = 2) (h : ∀ c, W c ~r W' c) :
    Space.ofWords R (prependAt W' i U) = Space.ofWords R (prependAt W i U) := by
  obtain ⟨n, hn⟩ := h i
  have key : Space.ofWords R (prependAt (Function.update W i ((W i).rotate n)) i U)
      = Space.ofWords R (prependAt W i U) := by
    clear hn
    induction n with
    | zero => rw [List.rotate_zero, Function.update_eq_self]
    | succ n ih =>
      rw [← ih]
      have hc₁ : IsCode (prependAt (Function.update W i ((W i).rotate n)) i U) := by
        rw [isCode_iff_count] at hc ⊢
        intro a
        have hperm : (flat (Function.update W i ((W i).rotate n))).count a = (flat W).count a := by
          rw [count_flat, count_flat]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hci : c = i
          · subst hci
            rw [Function.update_self, (List.rotate_perm _ n).count_eq]
          · rw [Function.update_of_ne hci]
        rw [count_flat_prependAt, hperm, ← count_flat_prependAt]
        exact hc a
      have := Space.ofWords_prependAt_rotate_one_base_circle R hij hc₁
        (by rw [Function.update_of_ne hij.symm]; exact hU)
      rw [Function.update_self, Function.update_idem, List.rotate_rotate] at this
      exact this
  rw [← key]
  apply Space.ofWords_of_isRotated
  intro c
  by_cases hci : c = i
  · subst hci
    rw [prependAt_self, prependAt_self, Function.update_self, hn]
  · rw [prependAt_of_ne _ hci, prependAt_of_ne _ hci, Function.update_of_ne hci]
    exact h c

/-- The family of words of a graft into the `i`-th circle: the first word of `u`, its letters
renamed by `f`, is put in front of the `i`-th word of `w`, whose letters are renamed by `g`, and
the second word of `u` is the word of a new last circle. -/
def graftWords (f g : ℕ → ℕ) (i : Fin k) (u : Fin 2 → List ℕ) (w : Fin k → List ℕ) :
    Fin (k + 1) → List ℕ :=
  prependAt (Fin.snoc (fun c => (w c).map g) ((u 1).map f)) i.castSucc ((u 0).map f)

/-- The word grafted into. -/
theorem graftWords_self (f g : ℕ → ℕ) (i : Fin k) (u : Fin 2 → List ℕ) (w : Fin k → List ℕ) :
    graftWords f g i u w i.castSucc = (u 0).map f ++ (w i).map g := by
  simp [graftWords, prependAt_self]

/-- The words of the other circles. -/
theorem graftWords_castSucc (f g : ℕ → ℕ) {i c : Fin k} (h : c ≠ i) (u : Fin 2 → List ℕ)
    (w : Fin k → List ℕ) : graftWords f g i u w c.castSucc = (w c).map g := by
  simp [graftWords, prependAt_of_ne _ ((Fin.castSucc_injective k).ne h)]

/-- The word of the new circle. -/
theorem graftWords_last (f g : ℕ → ℕ) (i : Fin k) (u : Fin 2 → List ℕ) (w : Fin k → List ℕ) :
    graftWords f g i u w (Fin.last k) = (u 1).map f := by
  simp [graftWords, prependAt_of_ne _ (Fin.castSucc_lt_last i).ne']

/-- A word at a circle of the family grafted into, or at the new one. -/
theorem graftWords_apply_castSucc (f g : ℕ → ℕ) (i c : Fin k) (u : Fin 2 → List ℕ)
    (w : Fin k → List ℕ) :
    graftWords f g i u w c.castSucc = (if c = i then (u 0).map f else []) ++ (w c).map g := by
  by_cases h : c = i
  · subst h
    rw [graftWords_self, if_pos rfl]
  · rw [graftWords_castSucc _ _ h, if_neg h, List.nil_append]

/-- The concatenation of a family of two words. -/
theorem flat_fin_two (u : Fin 2 → List ℕ) : flat u = u 0 ++ u 1 := by
  unfold flat
  simp [List.ofFn_succ]

/-- The numbers of occurrences of a letter in a graft. -/
theorem count_flat_graftWords (f g : ℕ → ℕ) (i : Fin k) (u : Fin 2 → List ℕ)
    (w : Fin k → List ℕ) (a : ℕ) :
    (flat (graftWords f g i u w)).count a
      = ((flat u).map f).count a + ((flat w).map g).count a := by
  unfold graftWords
  rw [count_flat_prependAt, count_flat, Fin.sum_univ_castSucc, flat_fin_two,
    List.map_append, List.count_append, ← flat_map, count_flat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  omega

/-- Renamed apart, a letter occurs in a graft as often as in its own family. -/
theorem count_flat_graftWords_left {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hfg : ∀ x y, f x ≠ g y) (i : Fin k) (u : Fin 2 → List ℕ) (w : Fin k → List ℕ) (a : ℕ) :
    (flat (graftWords f g i u w)).count (f a) = (flat u).count a := by
  rw [count_flat_graftWords, List.count_map_of_injective _ f hf,
    (List.count_eq_zero (a := f a) (l := (flat w).map g)).mpr fun h => ?_, Nat.add_zero]
  obtain ⟨y, -, hy⟩ := List.mem_map.mp h
  exact hfg a y hy.symm

/-- Renamed apart, a letter occurs in a graft as often as in its own family. -/
theorem count_flat_graftWords_right {f g : ℕ → ℕ} (hg : Function.Injective g)
    (hfg : ∀ x y, f x ≠ g y) (i : Fin k) (u : Fin 2 → List ℕ) (w : Fin k → List ℕ) (a : ℕ) :
    (flat (graftWords f g i u w)).count (g a) = (flat w).count a := by
  rw [count_flat_graftWords, List.count_map_of_injective _ g hg,
    (List.count_eq_zero (a := g a) (l := (flat u).map f)).mpr fun h => ?_, Nat.zero_add]
  obtain ⟨y, -, hy⟩ := List.mem_map.mp h
  exact hfg y a hy

/-- A letter of a graft is a renamed letter of one of the two families. -/
theorem mem_flat_graftWords {f g : ℕ → ℕ} {i : Fin k} {u : Fin 2 → List ℕ} {w : Fin k → List ℕ}
    {a : ℕ} (h : a ∈ flat (graftWords f g i u w)) :
    (∃ x ∈ flat u, f x = a) ∨ ∃ y ∈ flat w, g y = a := by
  have := List.count_pos_iff.mpr h
  rw [count_flat_graftWords] at this
  rcases Nat.eq_zero_or_pos (((flat u).map f).count a) with h0 | h0
  · exact Or.inr (List.mem_map.mp (List.count_pos_iff.mp (by omega)))
  · exact Or.inl (List.mem_map.mp (List.count_pos_iff.mp h0))

/-- A graft of Gauss codes renamed apart is a Gauss code. -/
theorem IsCode.graftWords {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 2 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) : IsCode (graftWords f g i u w) := by
  rw [isCode_iff_flat] at hu hw ⊢
  intro a ha
  rcases mem_flat_graftWords ha with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [count_flat_graftWords_left hf hfg, hu x hx]
  · rw [count_flat_graftWords_right hg hfg, hw y hy]

/-- Grafting a code with one foot of `b` missing into a code. -/
theorem IsCodeMissing.graftWords_left {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 2 → List ℕ}
    {w : Fin k → List ℕ} {b : ℕ} (hu : IsCodeMissing u b) (hw : IsCode w) :
    IsCodeMissing (graftWords f g i u w) (f b) := by
  rw [isCode_iff_flat] at hw
  unfold IsCodeMissing at hu ⊢
  refine ⟨by rw [count_flat_graftWords_left hf hfg, hu.1], fun a ha hab => ?_⟩
  rcases mem_flat_graftWords ha with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [count_flat_graftWords_left hf hfg, hu.2 x hx fun h => hab (by rw [h])]
  · rw [count_flat_graftWords_right hg hfg, hw y hy]

/-- Grafting a code into a code with one foot of `b` missing. -/
theorem IsCodeMissing.graftWords_right {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 2 → List ℕ}
    {w : Fin k → List ℕ} {b : ℕ} (hu : IsCode u) (hw : IsCodeMissing w b) :
    IsCodeMissing (graftWords f g i u w) (g b) := by
  rw [isCode_iff_flat] at hu
  unfold IsCodeMissing at hw ⊢
  refine ⟨by rw [count_flat_graftWords_right hg hfg, hw.1], fun a ha hab => ?_⟩
  rcases mem_flat_graftWords ha with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [count_flat_graftWords_left hf hfg, hu x hx]
  · rw [count_flat_graftWords_right hg hfg, hw.2 y hy fun h => hab (by rw [h])]

/-- The renamed words of a code on two circles are closed together. -/
theorem IsCode.closed_map_two {u : Fin 2 → List ℕ} (hu : IsCode u) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    ∀ z ∈ (u 0).map f ++ (u 1).map f, ((u 0).map f ++ (u 1).map f).count z = 2 := by
  intro z hz
  rw [← List.map_append, ← flat_fin_two] at hz ⊢
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  rw [List.count_map_of_injective _ f hf]
  exact isCode_iff_flat.mp hu x hx

/-- Renaming commutes with adding a last word. -/
theorem map_snoc {α β : Type*} (A : Fin k → List α) (B : List α) (φ : α → β) :
    (fun c => ((Fin.snoc A B : Fin (k + 1) → List α) c).map φ)
      = Fin.snoc (fun c => (A c).map φ) (B.map φ) := by
  funext c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp

/-- **The class of a graft depends only on the two diagrams.** -/
theorem Space.ofWords_graftWords_congr {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k)
    {u u' : Fin 2 → List ℕ} {w w' : Fin k → List ℕ} (hu : IsCode u) (hu' : IsCode u')
    (hw : IsCode w) (hw' : IsCode w') (hA : OnCircles.mk u' hu' = OnCircles.mk u hu)
    (hD : OnCircles.mk w' hw' = OnCircles.mk w hw) :
    Space.ofWords R (graftWords f g i u' w') = Space.ofWords R (graftWords f g i u w) := by
  obtain ⟨r, φ, hφ, hu'eq⟩ := (OnCircles.mk_eq_mk_iff hu hu').mp hA
  obtain ⟨r', ψ, hψ, hw'eq⟩ := (OnCircles.mk_eq_mk_iff hw hw').mp hD
  set u₁ : Fin 2 → List ℕ := fun c => (u c).rotate (r c)
  set w₁ : Fin k → List ℕ := fun c => (w c).rotate (r' c)
  have step1 : Space.ofWords R (graftWords f g i u' w')
      = Space.ofWords R (graftWords f g i u₁ w₁) := by
    have key := Space.ofWords_map_congr R
      (prependAt (Fin.snoc (fun c => (w₁ c).map Sum.inr) ((u₁ 1).map Sum.inl)) i.castSucc
        ((u₁ 0).map Sum.inl) : Fin (k + 1) → List (ℕ ⊕ ℕ))
      (Sum.elim f g) (Sum.elim (f ∘ φ) (g ∘ ψ)) ?_ ?_
    · rw [prependAt_map, prependAt_map, map_snoc, map_snoc] at key
      simp only [List.map_map, Sum.elim_comp_inl, Sum.elim_comp_inr] at key
      have hu'' : u' = fun c => (u₁ c).map φ := funext hu'eq
      have hw'' : w' = fun c => (w₁ c).map ψ := funext hw'eq
      rw [hu'', hw'']
      simp only [graftWords, List.map_map]
      exact key
    · intro s t _ _ h
      exact (hf.sumElim hg hfg) h
    · have hmem : ∀ s : ℕ ⊕ ℕ, (∃ c, s ∈ prependAt (Fin.snoc (fun c => (w₁ c).map Sum.inr)
          ((u₁ 1).map Sum.inl) : Fin (k + 1) → List (ℕ ⊕ ℕ)) i.castSucc ((u₁ 0).map Sum.inl) c) →
          Sum.elim (· ∈ flat u) (· ∈ flat w) s := by
        rintro s ⟨c, hs⟩
        rcases mem_prependAt hs with hs | hs
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
          exact mem_flat.mpr ⟨0, List.mem_rotate.mp hx⟩
        · revert hs
          refine Fin.lastCases (fun hs => ?_) (fun c hs => ?_) c
          · rw [Fin.snoc_last] at hs
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
            exact mem_flat.mpr ⟨1, List.mem_rotate.mp hx⟩
          · rw [Fin.snoc_castSucc] at hs
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
            exact mem_flat.mpr ⟨c, List.mem_rotate.mp hx⟩
      intro s t hs ht h
      have hs' := hmem s hs
      have ht' := hmem t ht
      rcases s with x | x <;> rcases t with y | y <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h hs' ht'
      · rw [hφ x hs' y ht' (hf h)]
      · exact absurd h (hfg _ _)
      · exact absurd h.symm (hfg _ _)
      · rw [hψ x hs' y ht' (hg h)]
  have hu₁ : IsCode u₁ := hu.rotate r
  have hw₁ : IsCode w₁ := hw.rotate r'
  have hne := (Fin.castSucc_lt_last i).ne
  -- cut the arc that is spliced in at its first place
  have step2 : Space.ofWords R (graftWords f g i u₁ w₁)
      = Space.ofWords R (graftWords f g i ![u 0, u₁ 1] w₁) := by
    have hu₂ : IsCode ![u 0, u₁ 1] :=
      hu₁.of_isRotated fun c => by
        fin_cases c
        exacts [(List.IsRotated.symm ⟨r 0, rfl⟩), List.IsRotated.refl _]
    have key := Space.ofWords_prependAt_rotate_circle R hne
      (W := Fin.snoc (fun c => (w₁ c).map g) ((u₁ 1).map f)) (U := (u 0).map f)
      (hu₂.graftWords hf hg hfg i hw₁)
      (by rw [Fin.snoc_last]; exact hu₂.closed_map_two hf) (r 0)
    rw [← List.map_rotate] at key
    exact key
  -- move the starting points
  have hu₃ : IsCode ![u 0, u 1] :=
    hu.of_isRotated fun c => by fin_cases c <;> exact List.IsRotated.refl _
  have step3 : Space.ofWords R (graftWords f g i ![u 0, u₁ 1] w₁)
      = Space.ofWords R (graftWords f g i ![u 0, u 1] w) := by
    refine Space.ofWords_prependAt_of_isRotated_circle R hne
      (hu₃.graftWords hf hg hfg i hw)
      (by rw [Fin.snoc_last]; exact hu₃.closed_map_two hf) fun c => ?_
    refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact List.IsRotated.map ⟨r 1, rfl⟩ f
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact List.IsRotated.map ⟨r' c, rfl⟩ g
  rw [step1, step2, step3]
  rfl

/-- Inserting a letter into the first code commutes with grafting. -/
theorem exists_graftWords_insertAt_left (f g : ℕ → ℕ) (i : Fin k) (u : Fin 2 → List ℕ)
    (w : Fin k → List ℕ) (c : Fin 2) :
    ∃ c' : Fin (k + 1), (∀ p b, p ≤ (u c).length →
        graftWords f g i (insertAt u c p b) w = insertAt (graftWords f g i u w) c' p (f b)) ∧
      (∀ (p a : ℕ), (u c)[p]? = some a → (graftWords f g i u w c')[p]? = some (f a)) ∧
      (c' = i.castSucc ↔ c = 0) := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · refine ⟨i.castSucc, fun p b hp => ?_, fun p a h => ?_, iff_of_true rfl rfl⟩
    · unfold graftWords insertAt
      rw [prependAt_self]
      unfold prependAt
      rw [Function.update_idem, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Function.update_self, List.map_insertIdx,
        insertIdx_append_left _ _ (by simpa using hp)]
    · rw [graftWords_self, List.getElem?_append_left (by
        simpa using (List.getElem?_eq_some_iff.mp h).1), List.getElem?_map]
      exact congrArg _ h
  · refine ⟨Fin.last k, fun p b _ => ?_, fun p a h => ?_,
      iff_of_false (Fin.castSucc_lt_last i).ne' (by decide)⟩
    · funext c
      refine Fin.lastCases ?_ (fun c => ?_) c
      · simp [graftWords_last, insertAt, List.map_insertIdx]
      · simp [graftWords_apply_castSucc, insertAt, (Fin.castSucc_lt_last c).ne]
    · rw [graftWords_last, List.getElem?_map]
      exact congrArg _ h

/-- Inserting a letter into the second code commutes with grafting. -/
theorem graftWords_insertAt_right (f g : ℕ → ℕ) (i : Fin k) (u : Fin 2 → List ℕ)
    (w : Fin k → List ℕ) (c : Fin k) (p b : ℕ) :
    graftWords f g i u (insertAt w c p b)
      = insertAt (graftWords f g i u w) c.castSucc
          ((if c = i then (u 0).length else 0) + p) (g b) := by
  funext c'
  refine Fin.lastCases ?_ (fun c' => ?_) c'
  · simp [graftWords_last, insertAt, (Fin.castSucc_lt_last c).ne']
  · unfold insertAt
    by_cases hc : c' = c
    · subst hc
      rw [Function.update_self, graftWords_apply_castSucc, Function.update_self,
        graftWords_apply_castSucc, List.map_insertIdx, ← insertIdx_append_right]
      split_ifs <;> simp
    · rw [Function.update_of_ne ((Fin.castSucc_injective k).ne hc), graftWords_apply_castSucc,
        Function.update_of_ne hc, graftWords_apply_castSucc]

/-- Grafting the four codes of a four-term relation on two circles gives a four-term relation. -/
theorem Space.graftWords_fourTerm_left {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {w : Fin k → List ℕ}
    (hw : IsCode w) {u : Fin 2 → List ℕ} {a b : ℕ} {c₁ c₂ : Fin 2} {i₁ i₂ : ℕ}
    (hmiss : IsCodeMissing u b) (h₁ : (u c₁)[i₁]? = some a) (h₂ : (u c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    Space.ofWords R (graftWords f g i (insertAt u c₁ i₁ b) w)
      - Space.ofWords R (graftWords f g i (insertAt u c₁ (i₁ + 1) b) w)
      + Space.ofWords R (graftWords f g i (insertAt u c₂ i₂ b) w)
      - Space.ofWords R (graftWords f g i (insertAt u c₂ (i₂ + 1) b) w) = 0 := by
  obtain ⟨d₁, e₁, g₁, z₁⟩ := exists_graftWords_insertAt_left f g i u w c₁
  obtain ⟨d₂, e₂, g₂, z₂⟩ := exists_graftWords_insertAt_left f g i u w c₂
  have hi₁ : i₁ < (u c₁).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (u c₂).length := (List.getElem?_eq_some_iff.mp h₂).1
  rw [e₁ _ _ hi₁.le, e₁ _ _ hi₁, e₂ _ _ hi₂.le, e₂ _ _ hi₂]
  refine Space.fourTerm_relation R (hmiss.graftWords_left hf hg hfg i hw) (g₁ _ _ h₁) (g₂ _ _ h₂)
    fun h => ?_
  rw [Prod.mk.injEq] at h
  refine hne (Prod.ext ?_ h.2)
  have hz : c₁ = 0 ↔ c₂ = 0 := by rw [← z₁, ← z₂, h.1]
  revert hz
  fin_cases c₁ <;> fin_cases c₂ <;> simp

/-- Grafting into the four codes of a four-term relation gives a four-term relation. -/
theorem Space.graftWords_fourTerm_right {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 2 → List ℕ}
    (hu : IsCode u) {w : Fin k → List ℕ} {a b : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ}
    (hmiss : IsCodeMissing w b) (h₁ : (w c₁)[i₁]? = some a) (h₂ : (w c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    Space.ofWords R (graftWords f g i u (insertAt w c₁ i₁ b))
      - Space.ofWords R (graftWords f g i u (insertAt w c₁ (i₁ + 1) b))
      + Space.ofWords R (graftWords f g i u (insertAt w c₂ i₂ b))
      - Space.ofWords R (graftWords f g i u (insertAt w c₂ (i₂ + 1) b)) = 0 := by
  have hget : ∀ {c : Fin k} {p : ℕ}, (w c)[p]? = some a →
      (graftWords f g i u w c.castSucc)[(if c = i then (u 0).length else 0) + p]? = some (g a) := by
    intro c p h
    rw [graftWords_apply_castSucc]
    split_ifs <;> simp [List.getElem?_append_right, h]
  rw [graftWords_insertAt_right, graftWords_insertAt_right, graftWords_insertAt_right,
    graftWords_insertAt_right, ← add_assoc, ← add_assoc]
  refine Space.fourTerm_relation R (hmiss.graftWords_right hf hg hfg i hu) (hget h₁) (hget h₂)
    fun h => ?_
  rw [Prod.mk.injEq] at h
  obtain rfl : c₁ = c₂ := Fin.castSucc_injective k h.1
  exact hne (by rw [Nat.add_left_cancel h.2])

end ChordDiagram

end
