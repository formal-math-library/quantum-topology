/-
The cuts of a word with inserted blocks, by the cuts of the old word.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.Wrap
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.SplitStep

/-!
# Cuts of a word with inserted blocks

A cut of a word with inserted blocks comes from a cut `P`, `B`, `R` of the old word and two opened
blocks, at the last slot before each of the two cuts, the new slots `a` and `b` heading what
follows.

* `ChainFactorization.OpenedTwice`: the two openings.
* `ChainFactorization.cutSum_flatMap_expand`: the sum over the cuts.
-/

universe u w

namespace ChainFactorization

open CellItem

variable {L : Type u} {s : ℕ} {first : ℕ × Option L}

/-- A corner is not seen to have a brane. -/
theorem expandSlot_congr_key {bl : List (ℕ × List (ℕ × Option L))} {x : ℕ}
    (hx : x ∈ bl.map Prod.fst) (l l' : Option L) :
    expandSlot s first bl (x, l) = expandSlot s first bl (x, l') := by
  have h : (cornerLabels first.2 bl).lookup x ≠ none := fun e => by
    rw [← map_fst_cornerLabels bl first.2] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact absurd (List.lookup_eq_none_iff.1 e p hp) (by simp)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  simp [expandSlot, cornerRelabel, hv]

/-- A word with inserted blocks in two parts, the block at the last slot of the first opened. -/
theorem flatMap_openBlocks_word {bl : List (ℕ × List (ℕ × Option L))} {a : ℕ}
    (hd : (bl.map Prod.fst).Nodup) {P Q u v : List (ℕ × Option L)} (hP : P ≠ [])
    (huv : u ++ v = blockAt bl (lastSlot P)) (ha : a ∉ bl.map Prod.fst) (has : a ≠ s)
    (hn : ((P ++ Q).map Prod.fst).Nodup) (haw : a ∉ (P ++ Q).map Prod.fst) :
    (P ++ Q).flatMap (expandSlot s first bl) =
      P.flatMap (expandSlot s first (openBlocks (lastSlot P) a u v bl)) ++
        (((a, lastBrane P) :: Q).flatMap
          (expandSlot s first (openBlocks (lastSlot P) a u v bl))).tail := by
  obtain ⟨P', z, rfl⟩ : ∃ P' z, P = P' ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast hP).symm⟩
  rw [lastSlot_append_singleton] at huv ⊢
  simp only [List.map_append, List.map_cons, List.append_assoc,
    List.singleton_append, List.nodup_append, List.nodup_cons] at hn
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
    not_or] at haw
  have hP' : z.1 ∉ P'.map Prod.fst := fun hm => hn.2.2 z.1 hm z.1 (by simp) rfl
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    show lastBrane (P' ++ [z]) = z.2 by simp [lastBrane]]
  rw [expandSlot_openBlocks_new hd huv.symm ha has rfl (Ne.symm haw.1.2),
    flatMap_openBlocks_of_notMem hd huv.symm hP' haw.1.1,
    flatMap_openBlocks_of_notMem hd huv.symm hn.2.1.1 haw.2,
    expandSlot_openBlocks_self hd huv.symm rfl, List.cons_append, List.tail_cons, expandSlot,
    ← huv]
  simp

/-- Blocks `bl` opened at the last slot of `P` for `a` and then at the last slot of `a :: B`
for `b`, giving `bl₂`. -/
structure OpenedTwice (bl bl₂ : List (ℕ × List (ℕ × Option L))) (a b s : ℕ)
    (P B R : List (ℕ × Option L)) : Prop where
  nodup_keys : (bl.map Prod.fst).Nodup
  notMem_keys : a ∉ bl.map Prod.fst ∧ b ∉ bl.map Prod.fst
  ne_mark : a ≠ s ∧ b ≠ s
  ne : a ≠ b
  nodup_word : ((P ++ B ++ R).map Prod.fst).Nodup
  notMem_word : a ∉ (P ++ B ++ R).map Prod.fst ∧ b ∉ (P ++ B ++ R).map Prod.fst
  ne_nil : P ≠ []
  exists_eq : ∃ u v u' v', u ++ v = blockAt bl (lastSlot P) ∧
    u' ++ v' = blockAt (openBlocks (lastSlot P) a u v bl) (lastSlot ((a, lastBrane P) :: B)) ∧
    bl₂ = openBlocks (lastSlot ((a, lastBrane P) :: B)) b u' v' (openBlocks (lastSlot P) a u v bl)

namespace OpenedTwice

variable {bl bl₂ : List (ℕ × List (ℕ × Option L))} {a b : ℕ} {P B R : List (ℕ × Option L)}

/-- The new places. -/
theorem map_fst_eq (h : OpenedTwice bl bl₂ a b s P B R) : bl₂.map Prod.fst =
    refineAfter (lastSlot ((a, lastBrane P) :: B)) b
      (refineAfter (lastSlot P) a (bl.map Prod.fst)) := by
  obtain ⟨u, v, u', v', -, -, rfl⟩ := h.exists_eq
  rw [map_fst_openBlocks, map_fst_openBlocks]

/-- The slot before the second cut. -/
theorem lastSlot_mid (h : OpenedTwice bl bl₂ a b s P B R) :
    lastSlot ((a, lastBrane P) :: B) ∈ a :: B.map Prod.fst ∧
      lastSlot P ∈ P.map Prod.fst := by
  refine ⟨?_, ?_⟩
  · rcases List.eq_nil_or_concat B with rfl | ⟨B', z, rfl⟩
    · simp [lastSlot]
    · rw [List.concat_eq_append, ← List.cons_append, lastSlot_append_singleton]
      simp
  · rcases List.eq_nil_or_concat P with rfl | ⟨P', z, rfl⟩
    · exact absurd rfl h.ne_nil
    · rw [List.concat_eq_append, lastSlot_append_singleton]
      simp

/-- Words off the cuts are not changed. -/
theorem flatMap_eq (h : OpenedTwice bl bl₂ a b s P B R) {v : List (ℕ × Option L)}
    (hv : ∀ x ∈ v.map Prod.fst, x ∉ (P ++ B ++ R).map Prod.fst ∧ x ≠ a ∧ x ≠ b) :
    v.flatMap (expandSlot s first bl₂) = v.flatMap (expandSlot s first bl) := by
  obtain ⟨hm, hp⟩ := h.lastSlot_mid
  obtain ⟨u, v₁, u', v', huv, huv', rfl⟩ := h.exists_eq
  have hd₁ := (map_fst_openBlocks (lastSlot P) a u v₁ bl).symm ▸
    nodup_refineAfter h.nodup_keys h.notMem_keys.1
  rw [flatMap_openBlocks_of_notMem hd₁ huv'.symm (fun hx => ?_) (fun hx => (hv _ hx).2.2 rfl),
    flatMap_openBlocks_of_notMem h.nodup_keys huv.symm
      (fun hx => (hv _ hx).1 (by simp only [List.map_append, List.mem_append]; tauto))
      (fun hx => (hv _ hx).2.1 rfl)]
  rcases List.mem_cons.1 hm with e | e
  · exact (hv _ hx).2.1 e
  · exact (hv _ hx).1 (by simp only [List.map_append, List.mem_append]; tauto)

/-- The expansions of what follows the two cuts begin with the new slots and the branes of what
precedes them. -/
theorem heads (h : OpenedTwice bl bl₂ a b s P B R) :
    expandSlot s first bl₂ (a, lastBrane P) =
        (a, lastBrane (P.flatMap (expandSlot s first bl₂))) :: blockAt bl₂ a ∧
      expandSlot s first bl₂ (b, lastBrane ((a, lastBrane P) :: B)) =
        (b, lastBrane (((a, lastBrane P) :: B).flatMap (expandSlot s first bl₂))) ::
          blockAt bl₂ b := by
  obtain ⟨hm, hp⟩ := h.lastSlot_mid
  obtain ⟨u, v, u', v', huv, huv', rfl⟩ := h.exists_eq
  obtain ⟨hna, hnb⟩ := h.notMem_keys
  obtain ⟨hwa, hwb⟩ := h.notMem_word
  obtain ⟨P', z, hP⟩ : ∃ P' z, P = P' ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast h.ne_nil).symm⟩
  subst hP
  rw [lastSlot_append_singleton] at huv huv' hp ⊢
  have hlab : lastBrane (P' ++ [z]) = z.2 := by simp [lastBrane]
  rw [hlab] at huv' hm ⊢
  have hza : z.1 ≠ a := fun e => hwa (e ▸ by simp)
  have hd₁ : ((openBlocks z.1 a u v bl).map Prod.fst).Nodup :=
    (map_fst_openBlocks z.1 a u v bl).symm ▸ nodup_refineAfter h.nodup_keys hna
  have hnb₁ : b ∉ (openBlocks z.1 a u v bl).map Prod.fst := by
    rw [map_fst_openBlocks, mem_refineAfter]
    rintro (hb | ⟨hb, -⟩)
    exacts [hnb hb, h.ne hb.symm]
  have hnew := expandSlot_openBlocks_new (first := first) h.nodup_keys huv.symm hna h.ne_mark.1
    (z := z) rfl hza
  set k := lastSlot ((a, z.2) :: B) with hk
  have hkz : z.1 ≠ k := fun e => by
    rcases List.mem_cons.1 hm with e' | e'
    · exact hza (e.trans e')
    · have := h.nodup_word
      rw [List.map_append, List.map_append, List.append_assoc, List.nodup_append] at this
      exact this.2.2 z.1 (by simp) k (List.mem_append_left _ e') e
  -- it is enough to know the new slot and its brane
  have hfin : ∀ {bl' : List (ℕ × List (ℕ × Option L))} {x y : ℕ × Option L}
      {B' : List (ℕ × Option L)}, expandSlot s first bl' x = y :: B' →
        cornerRelabel s first bl' x = y := fun he => (List.cons_eq_cons.1 he).1
  rw [expandSlot, expandSlot, List.cons_eq_cons, List.cons_eq_cons]
  refine ⟨⟨?_, rfl⟩, ?_, rfl⟩
  · rw [lastBrane_flatMap_append,
      expandSlot_openBlocks_of_ne hd₁ huv'.symm hkz (fun e : z.1 = b => hwb (e ▸ by simp))]
    by_cases hka : a = k
    · rw [hfin (expandSlot_openBlocks_self (s := s) (first := first) hd₁ huv'.symm
        (z := (a, z.2)) hka)]
      exact hfin hnew
    · refine hfin (B' := v) ?_
      rw [expandSlot_openBlocks_of_ne hd₁ huv'.symm (z := (a, z.2)) hka h.ne, hnew]
  · obtain ⟨X, q, hX⟩ : ∃ X q, (a, z.2) :: B = X ++ [q] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
    have hq : q.1 = k := by rw [hk, hX, lastSlot_append_singleton]
    have hqb : k ≠ b := fun e => by
      rcases List.mem_cons.1 hm with e' | e'
      · exact h.ne (e'.symm.trans e)
      · exact hwb (e ▸ by simp only [List.map_append, List.mem_append]; tauto)
    rw [hX, lastBrane_flatMap_append, show lastBrane (X ++ [q]) = q.2 by simp [lastBrane]]
    exact hfin (expandSlot_openBlocks_new (first := first) hd₁ huv'.symm hnb₁ h.ne_mark.2
      (z := q) hq hqb)

/-- A word with inserted blocks in three parts. -/
theorem flatMap_word (h : OpenedTwice bl bl₂ a b s P B R) :
    (P ++ B ++ R).flatMap (expandSlot s first bl) =
      P.flatMap (expandSlot s first bl₂) ++
        (((a, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail ++
          (((b, lastBrane ((a, lastBrane P) :: B)) :: R).flatMap
            (expandSlot s first bl₂)).tail := by
  obtain ⟨hm, hp⟩ := h.lastSlot_mid
  obtain ⟨u, v, u', v', huv, huv', rfl⟩ := h.exists_eq
  have hn := h.nodup_word
  have hwa := h.notMem_word
  rw [List.append_assoc] at hn hwa ⊢
  have hd₁ : ((openBlocks (lastSlot P) a u v bl).map Prod.fst).Nodup :=
    (map_fst_openBlocks _ a u v bl).symm ▸ nodup_refineAfter h.nodup_keys h.notMem_keys.1
  have hnb₁ : b ∉ (openBlocks (lastSlot P) a u v bl).map Prod.fst := by
    rw [map_fst_openBlocks, mem_refineAfter]
    rintro (hb | ⟨hb, -⟩)
    exacts [h.notMem_keys.2 hb, h.ne hb.symm]
  rw [flatMap_openBlocks_word h.nodup_keys h.ne_nil huv h.notMem_keys.1 h.ne_mark.1 hn hwa.1]
  rw [List.map_append, List.nodup_append] at hn
  simp only [List.map_append, List.mem_append, not_or] at hwa
  have e := flatMap_openBlocks_word (first := first) (Q := R) hd₁ (List.cons_ne_nil _ B) huv' hnb₁
    h.ne_mark.2 (by
      rw [List.cons_append, List.map_cons, List.nodup_cons]
      exact ⟨by simpa using hwa.1.2, by simpa using hn.2.1⟩)
    (by simp [h.ne.symm]; simpa using hwa.2.2)
  have hne : ∀ bl' : List (ℕ × List (ℕ × Option L)),
      ((a, lastBrane P) :: B).flatMap (expandSlot s first bl') ≠ [] := fun bl' => by
    simp [expandSlot]
  rw [← List.cons_append, e, List.tail_append_of_ne_nil (hne _), List.append_assoc]
  congr 1
  refine (flatMap_openBlocks_of_notMem hd₁ huv'.symm (fun hx => ?_) fun hx => hwa.2.1 hx).symm
  rcases List.mem_cons.1 hm with e' | e'
  · exact hwa.1.1 (e' ▸ hx)
  · exact hn.2.2 _ hx _ (by rw [List.map_append]; exact List.mem_append_left _ e') rfl

/-- The brane before the second cut, when the middle piece is not empty. -/
theorem lastBrane_mid (h : OpenedTwice bl bl₂ a b s P B R)
    (hB : (((a, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail ≠ []) :
    lastBrane (((a, lastBrane P) :: B).flatMap (expandSlot s first bl₂)) =
      lastBrane (((a, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail := by
  rw [List.flatMap_cons, h.heads.1, List.cons_append, List.tail_cons] at hB ⊢
  rw [lastBrane, List.getLast?_cons, List.getLast?_eq_some_getLast hB]
  simp [lastBrane, List.getLast?_eq_some_getLast hB]

end OpenedTwice

/-- **The sum over the cuts of a word with inserted blocks**, first piece not empty. -/
theorem cutSum_flatMap_expand {M : Type w} [AddCommMonoid M]
    {bl : List (ℕ × List (ℕ × Option L))} (hd : (bl.map Prod.fst).Nodup) {a b : ℕ}
    (ha : a ∉ bl.map Prod.fst) (hb : b ∉ bl.map Prod.fst) (has : a ≠ s) (hbs : b ≠ s)
    (hab : a ≠ b) (w : List (ℕ × Option L)) (hw : (w.map Prod.fst).Nodup)
    (hwa : a ∉ w.map Prod.fst) (hwb : b ∉ w.map Prod.fst)
    (F : List (ℕ × Option L) → List (ℕ × Option L) → List (ℕ × Option L) → M) :
    cutSum (fun P B R => if P = [] then 0 else F P B R) (w.flatMap (expandSlot s first bl)) =
      cutSum (fun P B R => if P = [] then 0 else
        openSum (lastSlot P) a (openSum (lastSlot ((a, lastBrane P) :: B)) b fun bl₂ =>
          F (P.flatMap (expandSlot s first bl₂))
            (((a, lastBrane P) :: B).flatMap (expandSlot s first bl₂)).tail
            (((b, lastBrane ((a, lastBrane P) :: B)) :: R).flatMap
              (expandSlot s first bl₂)).tail) bl) w := by
  have push : ∀ (G : List (ℕ × Option L) → List (ℕ × Option L) → M) (P : List (ℕ × Option L))
      (x : List (ℕ × Option L)), wordSum (fun B R => if P = [] then 0 else G B R) x =
        if P = [] then 0 else wordSum G x := fun G P x => by
    split_ifs <;> simp [wordSum_zero]
  simp only [cutSum, push]
  rw [wordSum_flatMap_expand hd ha has w hw hwa]
  refine wordSum_congr fun P Q hPQ => ?_
  by_cases hP : P = []
  · rw [if_pos hP, if_pos hP]
  rw [if_neg hP, if_neg hP]
  obtain ⟨P', z, rfl⟩ : ∃ P' z, P = P' ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast hP).symm⟩
  rw [lastSlot_append_singleton]
  have hza : z.1 ≠ a := fun e => hwa (e ▸ by rw [← hPQ]; simp)
  have hblk := openSum_congr (k := z.1) (n := a) (P := bl)
    (G := fun bl' => wordSum (fun B R => F ((P' ++ [z]).flatMap (expandSlot s first bl')) B R)
      (((a, lastBrane (P' ++ [z])) :: Q).flatMap (expandSlot s first bl')).tail)
    (H := fun bl' => wordSum (fun B R => openSum (lastSlot ((a, lastBrane (P' ++ [z])) :: B)) b
      (fun bl₂ => F ((P' ++ [z]).flatMap (expandSlot s first bl₂))
        (((a, lastBrane (P' ++ [z])) :: B).flatMap (expandSlot s first bl₂)).tail
        (((b, lastBrane ((a, lastBrane (P' ++ [z])) :: B)) :: R).flatMap
          (expandSlot s first bl₂)).tail) bl') Q) fun u v huv => ?_
  · refine hblk.trans ?_
    simp only [openSum]
    exact (wordSum_comm (fun u v B R => wordSum (fun u' v' => _) _) _ _).trans
      (wordSum_congr fun B R _ => rfl)
  set bl' := openBlocks z.1 a u v bl with hbl'
  have hd' : (bl'.map Prod.fst).Nodup :=
    (map_fst_openBlocks z.1 a u v bl).symm ▸ nodup_refineAfter hd ha
  have hb' : b ∉ bl'.map Prod.fst := by
    rw [map_fst_openBlocks, mem_refineAfter]
    rintro (h | ⟨h, -⟩)
    exacts [hb h, hab h.symm]
  have hw' : (((a, lastBrane (P' ++ [z])) :: Q).map Prod.fst).Nodup := by
    rw [← hPQ, List.map_append, List.nodup_append] at hw
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun h => hwa (by rw [← hPQ, List.map_append]; exact List.mem_append_right _ h), hw.2.1⟩
  have hwb' : b ∉ ((a, lastBrane (P' ++ [z])) :: Q).map Prod.fst := by
    rw [List.map_cons, List.mem_cons, not_or]
    exact ⟨hab.symm, fun h => hwb (by rw [← hPQ, List.map_append]; exact List.mem_append_right _ h)⟩
  have e := wordSum_flatMap_expand (first := first) hd' hb' hbs _ hw' hwb'
    (fun B R => F ((P' ++ [z]).flatMap (expandSlot s first bl')) B.tail R)
  rw [List.flatMap_cons, expandSlot, List.cons_append, wordSum, if_pos rfl, zero_add] at e
  rw [wordSum_congr fun B R _ => if_neg (List.cons_ne_nil _ B)] at e
  rw [List.flatMap_cons, expandSlot, List.cons_append, List.tail_cons]
  refine e.trans ?_
  rw [wordSum, if_pos rfl, zero_add]
  refine wordSum_congr fun B R hBR => ?_
  rw [if_neg (List.cons_ne_nil _ B)]
  refine openSum_congr fun u' v' huv' => ?_
  congr 1
  refine (flatMap_openBlocks_of_notMem hd' (by rw [blockAt_eq_blockOf, huv']) ?_ ?_).symm
  · rcases List.eq_nil_or_concat B with rfl | ⟨B', q, rfl⟩
    · simp only [lastSlot, List.getLast?_singleton, Option.map_some, Option.getD_some]
      exact fun h => hwa (by rw [← hPQ, List.map_append]; exact List.mem_append_left _ h)
    · rw [List.concat_eq_append, ← List.cons_append, lastSlot_append_singleton]
      intro h
      rw [← hPQ, List.map_append, List.nodup_append] at hw
      exact hw.2.2 q.1 h q.1 (by rw [← hBR]; simp) rfl
  · exact fun h => hwb (by rw [← hPQ, List.map_append]; exact List.mem_append_left _ h)

end ChainFactorization
