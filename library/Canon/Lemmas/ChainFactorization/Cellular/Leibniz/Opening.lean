/-
Cutting a word into which blocks have been inserted.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleWords
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.FillSum

/-!
# Cutting a word with inserted blocks

A cut of a word that has blocks inserted after its slots falls after one of the old slots `k` or
into the block there.  It is the same as an insertion into the old word with a new slot after `k`,
the block at `k` being cut in two.

* `ChainFactorization.expandSlot_openBlocks_of_ne`, `expandSlot_openBlocks_self`,
  `expandSlot_openBlocks_new`: the insertion after opening a block.
* `ChainFactorization.wordSum_flatMap_expand`: the cuts of a word with inserted blocks.
-/

universe u w

namespace ChainFactorization

open CellItem

/-- The ways to cut a word of heads and tails after a head. -/
theorem wordSum_flatMap {A B : Type*} {M : Type w} [AddCommMonoid M] (h : A → B)
    (t : A → List B) (w : List A) (F : List B → List B → M) :
    wordSum (fun P Q => if P = [] then 0 else F P Q) (w.flatMap fun z => h z :: t z) =
      wordSum (fun P Q => P.getLast?.elim 0 fun z =>
        wordSum (fun a b => F (P.dropLast.flatMap (fun z => h z :: t z) ++ h z :: a)
          (b ++ Q.flatMap fun z => h z :: t z)) (t z)) w := by
  induction w generalizing F with
  | nil => simp [wordSum]
  | cons x w ih =>
    rw [List.flatMap_cons, List.cons_append, wordSum, if_pos rfl, zero_add, wordSum,
      show ([] : List A).getLast?.elim 0 _ = (0 : M) from rfl, zero_add,
      wordSum_congr fun a b _ => if_neg (List.cons_ne_nil (h x) a), wordSum_append,
      wordSum_congr fun a b _ => ite_congr rfl (fun _ => rfl) fun _ => rfl,
      ih fun P Q => F (h x :: (t x ++ P)) Q]
    classical
    rw [wordSum_congr (F := fun P Q => (x :: P).getLast?.elim 0 _)
      (G := fun P Q => (if P = [] then
          wordSum (fun a b => F (h x :: a) (b ++ Q.flatMap fun z => h z :: t z)) (t x) else 0) +
        P.getLast?.elim 0 fun z => wordSum (fun a b => F (h x :: (t x ++
          (P.dropLast.flatMap (fun z => h z :: t z) ++ h z :: a)))
            (b ++ Q.flatMap fun z => h z :: t z)) (t z)) fun P Q _ => by
      rcases List.eq_nil_or_concat P with rfl | ⟨P', z, rfl⟩
      · simp
      · simp [List.concat_eq_append, List.getLast?_cons, List.dropLast_cons_of_ne_nil,
          List.getLast?_append], wordSum_add, wordSum_ite_nil]

variable {L : Type u} {s : ℕ} {first : ℕ × Option L}

/-- The last slot of a word. -/
def lastSlot (P : List (ℕ × Option L)) : ℕ := (P.getLast?.map Prod.fst).getD 0

theorem lastSlot_append_singleton (P : List (ℕ × Option L)) (z : ℕ × Option L) :
    lastSlot (P ++ [z]) = z.1 := by
  simp [lastSlot]

variable {bl : List (ℕ × List (ℕ × Option L))} {k n : ℕ} {a b : List (ℕ × Option L)}

theorem blockAt_eq_blockOf (x : ℕ) : blockAt bl x = blockOf bl x := rfl

/-- Away from the opened block and the new slot nothing changes. -/
theorem expandSlot_openBlocks_of_ne (hd : (bl.map Prod.fst).Nodup) (hab : blockAt bl k = a ++ b)
    {z : ℕ × Option L} (hk : z.1 ≠ k) (hn : z.1 ≠ n) :
    expandSlot s first (openBlocks k n a b bl) z = expandSlot s first bl z := by
  by_cases hkB : k ∈ bl.map Prod.fst
  swap
  · rw [openBlocks_of_notMem hkB]
  obtain ⟨X, B, Y, rfl⟩ := IsCircleInsertion.exists_split_corner hkB
  rw [List.map_append, List.map_cons] at hd
  obtain ⟨hd₁, hd₂, hd₃⟩ := List.nodup_append.1 hd
  have hX : k ∉ X.map Prod.fst := fun hm => hd₃ k hm k List.mem_cons_self rfl
  have hY := (List.nodup_cons.1 hd₂).1
  rw [blockAt_eq_blockOf, show blockOf (X ++ (k, B) :: Y) k = B from
    blockOf_eq (by simpa using hd) (b := (k, B)) (by simp)] at hab
  subst hab
  rw [openBlocks_split hX hY]
  by_cases hz : z.1 ∈ (X ++ (k, a ++ b) :: Y).map Prod.fst
  swap
  · rw [IsCircleInsertion.expandSlot_of_notMem hz, IsCircleInsertion.expandSlot_of_notMem]
    simp at hz ⊢
    tauto
  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hz
  rcases hz with hz | rfl | hz
  · obtain ⟨P, C, Q, rfl⟩ := IsCircleInsertion.exists_split_corner hz
    have hP : z.1 ∉ P.map Prod.fst := fun hm => by
      rw [List.map_append, List.map_cons] at hd₁
      exact (List.nodup_append.1 hd₁).2.2 z.1 hm z.1 List.mem_cons_self rfl
    rw [expandSlot, expandSlot, cornerRelabel_split (A := P)
        (C := Q ++ (k, a) :: (n, b) :: Y) (B := C) (by simp) hP,
      cornerRelabel_split (A := P) (C := Q ++ (k, a ++ b) :: Y) (B := C) (by simp) hP]
    simp [blockAt, List.lookup_append, List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
      fun e : z.1 = p.1 => hP (e ▸ List.mem_map_of_mem hp)]
  · exact absurd rfl hk
  · obtain ⟨P, C, Q, rfl⟩ := IsCircleInsertion.exists_split_corner hz
    have hP : z.1 ∉ P.map Prod.fst := fun hm => by
      have := (List.nodup_cons.1 hd₂).2
      rw [List.map_append, List.map_cons] at this
      exact (List.nodup_append.1 this).2.2 z.1 hm z.1 List.mem_cons_self rfl
    have hzX : z.1 ∉ X.map Prod.fst := fun hm => hd₃ z.1 hm z.1 (by simp) rfl
    rw [expandSlot, expandSlot, cornerRelabel_split (A := X ++ (k, a) :: (n, b) :: P) (C := Q)
        (B := C) (by simp) (by
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
          exact ⟨hzX, hk, hn, hP⟩),
      cornerRelabel_split (A := X ++ (k, a ++ b) :: P) (C := Q) (B := C) (by simp)
        (by
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
          exact ⟨hzX, hk, hP⟩),
      lastPlaced_congr (A := X ++ (k, a) :: (n, b) :: P) (A' := X ++ (k, a ++ b) :: P) (by simp)]
    simp [blockAt, List.lookup_append, List.lookup_cons, beq_eq_false_iff_ne.2 hk,
      beq_eq_false_iff_ne.2 hn, List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
        fun e : z.1 = p.1 => hzX (e ▸ List.mem_map_of_mem hp)]

/-- The slot whose block is opened keeps the first part. -/
theorem expandSlot_openBlocks_self (hd : (bl.map Prod.fst).Nodup) (hab : blockAt bl k = a ++ b)
    {z : ℕ × Option L} (hk : z.1 = k) :
    expandSlot s first (openBlocks k n a b bl) z = cornerRelabel s first bl z :: a := by
  subst hk
  by_cases hkB : z.1 ∈ bl.map Prod.fst
  swap
  · rw [openBlocks_of_notMem hkB, IsCircleInsertion.expandSlot_of_notMem hkB,
      cornerRelabel_of_notMem hkB]
    rw [IsCircleInsertion.blockAt_of_notMem hkB] at hab
    simp [(List.append_eq_nil_iff.1 hab.symm).1]
  obtain ⟨X, B, Y, rfl⟩ := IsCircleInsertion.exists_split_corner hkB
  rw [List.map_append, List.map_cons] at hd
  obtain ⟨-, hd₂, hd₃⟩ := List.nodup_append.1 hd
  have hX : z.1 ∉ X.map Prod.fst := fun hm => hd₃ z.1 hm z.1 List.mem_cons_self rfl
  rw [openBlocks_split hX (List.nodup_cons.1 hd₂).1, expandSlot,
    cornerRelabel_split (A := X) (C := (n, b) :: Y) (B := a) rfl hX,
    cornerRelabel_split (A := X) (C := Y) (B := B) rfl hX]
  simp [blockAt, List.lookup_append, List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
    fun e : z.1 = p.1 => hX (e ▸ List.mem_map_of_mem hp)]

/-- The new slot gets the second part and the brane of what stands before it. -/
theorem expandSlot_openBlocks_new (hd : (bl.map Prod.fst).Nodup) (hab : blockAt bl k = a ++ b)
    (hn : n ∉ bl.map Prod.fst) (hns : n ≠ s) {z : ℕ × Option L} (hk : z.1 = k) (hkn : k ≠ n) :
    expandSlot s first (openBlocks k n a b bl) (n, z.2) =
      (n, lastBrane (expandSlot s first (openBlocks k n a b bl) z)) :: b := by
  rw [expandSlot_openBlocks_self hd hab hk]
  subst hk
  by_cases hkB : z.1 ∈ bl.map Prod.fst
  swap
  · rw [openBlocks_of_notMem hkB, IsCircleInsertion.expandSlot_of_notMem (z := (n, z.2)) hn,
      cornerRelabel_of_notMem hkB]
    rw [IsCircleInsertion.blockAt_of_notMem hkB] at hab
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hab.symm
    simp [lastBrane]
  obtain ⟨X, B, Y, rfl⟩ := IsCircleInsertion.exists_split_corner hkB
  rw [List.map_append, List.map_cons] at hd
  obtain ⟨-, hd₂, hd₃⟩ := List.nodup_append.1 hd
  have hX : z.1 ∉ X.map Prod.fst := fun hm => hd₃ z.1 hm z.1 List.mem_cons_self rfl
  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or] at hn
  rw [openBlocks_split hX (List.nodup_cons.1 hd₂).1, expandSlot,
    cornerRelabel_split (A := X ++ [(z.1, a)]) (C := Y) (B := b) (z := (n, z.2)) (by simp)
      (by simp [Ne.symm hkn]; simpa using hn.1),
    cornerRelabel_split (A := X) (C := Y) (B := B) rfl hX]
  refine congrArg₂ List.cons (Prod.ext (if_neg hns) ?_) ?_
  · rcases List.eq_nil_or_concat a with rfl | ⟨a', q, rfl⟩
    · simp [lastBrane, lastPlaced]
    · simp [lastPlaced, List.concat_eq_append, lastBrane, List.getLast?_cons,
        List.getLast?_append]
  · simp [blockAt, List.lookup_append, List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm hkn),
      List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
        fun e : n = p.1 => hn.1 (e ▸ List.mem_map_of_mem hp)]

/-- The brane after the last of several words. -/
theorem lastBrane_flatMap_append (P : List (ℕ × Option L)) (z : ℕ × Option L) :
    lastBrane ((P ++ [z]).flatMap (expandSlot s first bl)) =
      lastBrane (expandSlot s first bl z) := by
  rw [List.flatMap_append, List.flatMap_singleton, lastBrane,
    List.getLast?_append_of_ne_nil _ (by simp [expandSlot]), lastBrane]

/-- Words off the opened block and the new slot do not change. -/
theorem flatMap_openBlocks_of_notMem (hd : (bl.map Prod.fst).Nodup)
    (hab : blockAt bl k = a ++ b) {v : List (ℕ × Option L)} (hk : k ∉ v.map Prod.fst)
    (hn : n ∉ v.map Prod.fst) :
    v.flatMap (expandSlot s first (openBlocks k n a b bl)) =
      v.flatMap (expandSlot s first bl) := by
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun z hz =>
    expandSlot_openBlocks_of_ne hd hab (fun e => hk (e ▸ List.mem_map_of_mem hz))
      fun e => hn (e ▸ List.mem_map_of_mem hz))

/-- **The cuts of a word with inserted blocks**: a block is opened at the slot before the cut, a
new slot standing for what follows the cut. -/
theorem wordSum_flatMap_expand {M : Type w} [AddCommMonoid M]
    (hd : (bl.map Prod.fst).Nodup) (hn : n ∉ bl.map Prod.fst) (hns : n ≠ s)
    (w : List (ℕ × Option L)) (hw : (w.map Prod.fst).Nodup) (hnw : n ∉ w.map Prod.fst)
    (F : List (ℕ × Option L) → List (ℕ × Option L) → M) :
    wordSum (fun P Q => if P = [] then 0 else F P Q) (w.flatMap (expandSlot s first bl)) =
      wordSum (fun P Q => if P = [] then 0 else openSum (lastSlot P) n (fun bl' =>
        F (P.flatMap (expandSlot s first bl'))
          (((n, lastBrane P) :: Q).flatMap (expandSlot s first bl')).tail) bl) w := by
  rw [show expandSlot s first bl = fun z => cornerRelabel s first bl z :: blockAt bl z.1 from rfl,
    wordSum_flatMap]
  refine wordSum_congr fun P Q hPQ => ?_
  rcases List.eq_nil_or_concat P with rfl | ⟨P', z, rfl⟩
  · simp
  rw [List.concat_eq_append] at hPQ ⊢
  have hw' := hw
  rw [← hPQ, List.append_assoc, List.map_append, List.nodup_append, List.map_append,
    List.map_cons, List.map_nil, List.singleton_append, List.nodup_cons] at hw'
  rw [← hPQ] at hnw
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
    not_or] at hnw
  rw [if_neg (by simp), lastSlot_append_singleton, openSum, ← blockAt_eq_blockOf,
    List.getLast?_append_of_ne_nil _ (by simp)]
  refine wordSum_congr fun a b hab => ?_
  have hP' : z.1 ∉ P'.map Prod.fst := fun hm => hw'.2.2 z.1 hm z.1 (by simp) rfl
  have eP : P'.flatMap (expandSlot s first (openBlocks z.1 n a b bl)) = _ :=
    flatMap_openBlocks_of_notMem hd hab.symm hP' hnw.1.1
  have eQ : Q.flatMap (expandSlot s first (openBlocks z.1 n a b bl)) = _ :=
    flatMap_openBlocks_of_notMem hd hab.symm hw'.2.1.1 hnw.2
  simp only [List.getLast_singleton] at hab ⊢
  rw [List.dropLast_concat, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, show lastBrane (P' ++ [z]) = z.2 by simp [lastBrane],
    expandSlot_openBlocks_new hd hab.symm hn hns rfl (Ne.symm hnw.1.2), eP, eQ,
    expandSlot_openBlocks_self hd hab.symm rfl]
  rfl

end ChainFactorization
