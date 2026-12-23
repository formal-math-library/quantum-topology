/-
One degeneration of a component into which blocks have been inserted.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Classes

/-!
# One degeneration of a component with inserted blocks

Inserting blocks opened at the two cuts into a split component gives the split of the component
with the blocks inserted, the new disc turned so that its new slot is last.

* `ChainFactorization.normalValue_plain`: a block away from the first slot leaves.
* `ChainFactorization.normalValue_wrap`: a block around the first slot of an annulus leaves.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {F : List (CellItem L W CI OI OO) → M} {s : ℕ} {first : ℕ × Option L}
  {bl bl₂ : List (ℕ × List (ℕ × Option L))}

/-- Insertions act item by item. -/
theorem insertCircle_append (A B : List (CellItem L W CI OI OO)) :
    insertCircle s first bl (A ++ B) = insertCircle s first bl A ++ insertCircle s first bl B :=
  List.map_append

/-- The slots of a split list are those before and the two new ones. -/
theorem nodup_itemSlots_split {A Z : List (CellItem L W CI OI OO)}
    {y stay : CellItem L W CI OI OO} {D : List (ℕ × Option L)}
    (hn : (itemSlots (A ++ y :: Z)).Nodup) (h2 : ∀ a ∈ itemSlots (A ++ y :: Z), 2 ≤ a)
    (hw : (stay.word.map Prod.fst ++ D.map Prod.fst).Perm (0 :: 1 :: y.word.map Prod.fst)) :
    (itemSlots (A ++ stay :: Z ++ [.disc D, .edge 0 1])).Nodup := by
  have hp : (itemSlots (A ++ stay :: Z ++ [.disc D, .edge 0 1])).Perm
      (0 :: 1 :: itemSlots (A ++ y :: Z)) := by
    rw [List.perm_iff_count]
    intro a
    have := hw.count_eq a
    simp [itemSlots, CellItem.word, List.count_append, List.count_cons] at this ⊢
    omega
  rw [hp.nodup_iff, List.nodup_cons, List.nodup_cons]
  refine ⟨?_, fun h => absurd (h2 1 h) (by omega), hn⟩
  simp only [List.mem_cons, Nat.zero_ne_one, false_or]
  exact fun h => absurd (h2 0 h) (by omega)

/-- The items away from a component keep clear of its slots and the new ones. -/
theorem insertCircle_eq_of_opened {a b : ℕ} {P B R : List (ℕ × Option L)}
    (h : OpenedTwice bl bl₂ a b s P B R) {A : List (CellItem L W CI OI OO)}
    (hA : ∀ x ∈ itemSlots A, x ∉ (P ++ B ++ R).map Prod.fst ∧ x ≠ a ∧ x ≠ b) :
    insertCircle s first bl₂ A = insertCircle s first bl A := by
  refine List.map_congr_left fun x hx => ?_
  have e : x.word.flatMap (expandSlot s first bl₂) = x.word.flatMap (expandSlot s first bl) :=
    h.flatMap_eq fun z hz => hA z (mem_itemSlots.2 ⟨x, hx, hz⟩)
  cases x <;> simp_all [CellItem.word, CellItem.modifyWord]

/-- The items in front of and behind a component are clear of it. -/
theorem clear_of_split {pre post : List (CellItem L W CI OI OO)} {y : CellItem L W CI OI OO}
    (hn : (itemSlots (pre ++ y :: post)).Nodup) (h2 : ∀ a ∈ itemSlots (pre ++ y :: post), 2 ≤ a)
    {x : ℕ} (hx : x ∈ itemSlots pre ∨ x ∈ itemSlots post) :
    x ∉ y.word.map Prod.fst ∧ 2 ≤ x := by
  have hp : (itemSlots (pre ++ y :: post)).Perm
      (y.word.map Prod.fst ++ (itemSlots pre ++ itemSlots post)) := by
    rw [List.perm_iff_count]
    intro a
    simp [itemSlots, List.count_append]
    omega
  have hm := List.mem_append.2 hx
  exact ⟨fun hy => (List.nodup_append.1 (hp.nodup_iff.1 hn)).2.2 x hy x hm rfl,
    h2 x (hp.mem_iff.2 (List.mem_append_right _ hm))⟩

section Component

variable {pre post : List (CellItem L W CI OI OO)} {y : CellItem L W CI OI OO}
  (hF : IsLocalInvariant (K := K) d F) (hn : (itemSlots (pre ++ y :: post)).Nodup)
  (h2 : ∀ a ∈ itemSlots (pre ++ y :: post), 2 ≤ a)
  (hn' : (itemSlots (insertCircle s first bl (pre ++ y :: post))).Nodup)
  (h2' : ∀ a ∈ itemSlots (insertCircle s first bl (pre ++ y :: post)), 2 ≤ a)

include hn h2 in
/-- The items around the component do not see the openings. -/
theorem insertCircle_around {a b : ℕ} (hab : a < 2 ∧ b < 2) {P B R : List (ℕ × Option L)}
    (h : OpenedTwice bl bl₂ a b s P B R) (hy : y.word = P ++ B ++ R) :
    insertCircle s first bl₂ pre = insertCircle s first bl pre ∧
      insertCircle s first bl₂ post = insertCircle s first bl post := by
  constructor <;> refine insertCircle_eq_of_opened h fun x hx => ?_
  all_goals
    obtain ⟨hxy, hx2⟩ := clear_of_split hn h2 (x := x) (by first | exact .inl hx | exact .inr hx)
    exact ⟨hy ▸ hxy, by omega, by omega⟩

include hF hn h2 hn' h2' in
/-- **A block away from the first slot leaves**, the blocks at the cuts opened. -/
theorem normalValue_plain {mk : List (ℕ × Option L) → CellItem L W CI OI OO}
    (hmod : ∀ f u, (mk u).modifyWord f = mk (f u)) (hword : ∀ u, (mk u).word = u)
    {P B R : List (ℕ × Option L)} (hy : y = mk (P ++ B ++ R))
    (h : OpenedTwice bl bl₂ 1 0 s P B R) (hB : B ≠ [] ∨ 0 ∈ bl₂.map Prod.fst)
    (hD : 2 ≤ (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail.length) :
    normalValue K d F (insertCircle s first bl₂ (splitAtEnd pre post (cutItems mk 0 1 P B R))) =
      normalValue K d F (splitAtEnd (insertCircle s first bl pre) (insertCircle s first bl post)
        (cutItems mk 0 1 (P.flatMap (expandSlot s first bl₂))
          (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
          (((0, lastBrane ((1, lastBrane P) :: B)) :: R).flatMap
            (expandSlot s first bl₂)).tail)) := by
  subst hy
  have hmid := h.lastBrane_mid (first := first) (List.ne_nil_of_length_pos (by omega))
  have hw := h.flatMap_word (first := first)
  obtain ⟨h₁, h₀⟩ := h.heads (first := first)
  have h0 : expandSlot s first bl₂ (0, lastBrane B) =
      (0, lastBrane (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail) ::
        blockAt bl₂ 0 := by
    rw [← hmid, ← h₀]
    rcases eq_or_ne B [] with rfl | hne
    · exact expandSlot_congr_key (hB.resolve_left (not_ne_iff.2 rfl)) _ _
    · rw [lastBrane, lastBrane, List.getLast?_cons, List.getLast?_eq_some_getLast hne]
      rfl
  obtain ⟨e₁, e₂⟩ := insertCircle_around (first := first) hn h2 (by omega) h (hword _)
  have hlist : insertCircle s first bl₂ (splitAtEnd pre post (cutItems mk 0 1 P B R)) =
      (insertCircle s first bl pre ++ mk (P.flatMap (expandSlot s first bl₂) ++
        (0, lastBrane (((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail) ::
          (((0, lastBrane ((1, lastBrane P) :: B)) :: R).flatMap
            (expandSlot s first bl₂)).tail) :: insertCircle s first bl post) ++
        .disc (B.flatMap (expandSlot s first bl₂) ++
          (1, lastBrane (P.flatMap (expandSlot s first bl₂))) :: blockAt bl₂ 1) ::
            [.edge 0 1] := by
    simp only [splitAtEnd, cutItems, insertCircle_append, ← e₁, ← e₂]
    simp only [insertCircle, List.map_cons, List.map_nil, hmod]
    simp only [CellItem.modifyWord,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, h₁, h0, h₀,
      List.cons_append, List.tail_cons]
  have e : ((1, lastBrane P) :: B).flatMap (expandSlot s first bl₂) = _ := List.flatMap_cons
  rw [h₁, List.cons_append] at e
  rw [hlist]
  simp only [e, List.tail_cons, List.length_append] at hD hw ⊢
  rw [show B.flatMap (expandSlot s first bl₂) ++ (1, lastBrane (P.flatMap (expandSlot s first
      bl₂))) :: blockAt bl₂ 1 = (B.flatMap (expandSlot s first bl₂) ++
        [(1, lastBrane (P.flatMap (expandSlot s first bl₂)))]) ++ blockAt bl₂ 1 by simp,
    normalValue_rotate hF _ _ _ _ ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
  · simp [splitAtEnd, cutItems, List.append_assoc]
  · have hins : insertCircle s first bl (pre ++ mk (P ++ B ++ R) :: post) =
        insertCircle s first bl pre ++ mk ((P ++ B ++ R).flatMap (expandSlot s first bl)) ::
          insertCircle s first bl post := by
      simp [insertCircle, hmod]
    rw [hins] at hn' h2'
    refine nodup_itemSlots_split hn' h2' ?_
    rw [hword, hword, hw, List.perm_iff_count]
    intro a
    simp [List.count_append, List.count_cons]
    omega

include hF hn h2 hn' h2' in
/-- **A block around the first slot of an annulus leaves**, the blocks at the cuts opened. -/
theorem normalValue_wrap {c : W} {P B R : List (ℕ × Option L)}
    (hy : y = .annulus c (P ++ B ++ R)) (h : OpenedTwice bl bl₂ 0 1 s P B R)
    (hD : 2 ≤ (P.flatMap (expandSlot s first bl₂)).length +
      (((1, lastBrane ((0, lastBrane P) :: B)) :: R).flatMap
        (expandSlot s first bl₂)).tail.length) :
    normalValue K d F (insertCircle s first bl₂ (splitAtEnd pre post (wrapItems c 0 1 P B R))) =
      normalValue K d F (splitAtEnd (insertCircle s first bl pre) (insertCircle s first bl post)
        (wrapItems c 0 1 (P.flatMap (expandSlot s first bl₂))
          (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
          (((1, lastBrane ((0, lastBrane P) :: B)) :: R).flatMap
            (expandSlot s first bl₂)).tail)) := by
  subst hy
  have hw := h.flatMap_word (first := first)
  obtain ⟨h₀, h₁⟩ := h.heads (first := first)
  have hPB : lastBrane ((0, lastBrane P) :: B) = lastBrane (P ++ B) := by
    rcases eq_or_ne B [] with rfl | hne
    · simp [lastBrane]
    · simp [lastBrane, List.getLast?_cons, List.getLast?_append,
        List.getLast?_eq_some_getLast hne]
  have hX : lastBrane (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)) =
      lastBrane (P.flatMap (expandSlot s first bl₂) ++
        (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail) := by
    rw [List.flatMap_cons, h₀, List.cons_append, List.tail_cons]
    rcases eq_or_ne (blockAt bl₂ 0 ++ B.flatMap (expandSlot s first bl₂)) [] with hne | hne
    · simp [hne, lastBrane]
    · simp [lastBrane, List.getLast?_cons, List.getLast?_append,
        List.getLast?_eq_some_getLast hne]
  obtain ⟨e₁, e₂⟩ := insertCircle_around (first := first) hn h2 (by omega) h rfl
  have hlist : insertCircle s first bl₂ (splitAtEnd pre post (wrapItems c 0 1 P B R)) =
      (insertCircle s first bl pre ++ .annulus c ((0, lastBrane (P.flatMap (expandSlot s first
          bl₂))) :: (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail) ::
            insertCircle s first bl post) ++
        .disc (R.flatMap (expandSlot s first bl₂) ++ P.flatMap (expandSlot s first bl₂) ++
          (1, lastBrane (P.flatMap (expandSlot s first bl₂) ++
            (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail)) :: blockAt bl₂ 1) ::
              [.edge 0 1] := by
    rw [← hX]
    simp only [splitAtEnd, wrapItems, insertCircle_append, ← e₁, ← e₂, ← hPB]
    simp only [insertCircle, List.map_cons, List.map_nil, CellItem.modifyWord,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, h₀, h₁,
      List.cons_append, List.tail_cons]
  have e : ((1, lastBrane ((0, lastBrane P) :: B)) :: R).flatMap (expandSlot s first bl₂) = _ :=
    List.flatMap_cons
  rw [h₁, List.cons_append] at e
  rw [hlist]
  simp only [e, List.tail_cons, List.length_append] at hD hw ⊢
  set Q := (((0, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail with hQ
  set z₁ : ℕ × Option L := (1, lastBrane (P.flatMap (expandSlot s first bl₂) ++ Q)) with hz₁
  rw [show R.flatMap (expandSlot s first bl₂) ++ P.flatMap (expandSlot s first bl₂) ++
      z₁ :: blockAt bl₂ 1 = (R.flatMap (expandSlot s first bl₂) ++
        P.flatMap (expandSlot s first bl₂) ++ [z₁]) ++ blockAt bl₂ 1 by simp,
    normalValue_rotate hF _ _ _ _ ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
  · simp [splitAtEnd, wrapItems, List.append_assoc, hz₁]
  · have hins : insertCircle s first bl (pre ++ .annulus c (P ++ B ++ R) :: post) =
        insertCircle s first bl pre ++ .annulus c ((P ++ B ++ R).flatMap (expandSlot s first bl)) ::
          insertCircle s first bl post := by
      simp [insertCircle, CellItem.modifyWord]
    rw [hins] at hn' h2'
    refine nodup_itemSlots_split hn' h2' ?_
    simp only [CellItem.word]
    rw [hw, List.perm_iff_count]
    intro a
    simp [List.count_append, List.count_cons, hz₁]
    omega

end Component

end ChainFactorization
