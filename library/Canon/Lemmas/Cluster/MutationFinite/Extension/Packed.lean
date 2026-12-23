import Canon.Lemmas.Cluster.MutationFinite.BlockMutation
import Canon.Lemmas.Cluster.MutationFinite.KernelRows

/-!
# Small tables packed into natural numbers

The kernel works fastest with natural numbers, so the certificates of the search pack tables of
small numbers and sets of pairs into single numbers.  This file gives the readers of such numbers
and their meaning, and the packed form of the arrows and of the uses of a block.
-/

namespace Cluster.Quiv

open ClusterAlgebra (BlockType)

/-- The test of a strict inequality. -/
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

/-- The test of an inequality. -/
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-- The test of an equality. -/
theorem natBeq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

/-- The conjunction over the numbers below a bound.  This and the following iterations are given by
recursors, which the kernel unfolds several times faster than compiled structural recursion. -/
noncomputable def allBelow (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i r => f i && r) n

/-- The conjunction over the numbers below a bound holds when every term does. -/
theorem allBelow_iff {f : ℕ → Bool} {n : ℕ} : allBelow n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change (f n && allBelow n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    refine ⟨fun h i hi => ?_, fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [h.2 i hi, h.1]

/-- The sum over the numbers below a bound. -/
noncomputable def sumBelow (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i r => Nat.add r (f i)) n

/-- The sum over the numbers below a bound is the sum over the range. -/
theorem sumBelow_eq (f : ℕ → ℕ) : ∀ n, sumBelow n f = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← sumBelow_eq f n]; rfl

/-- The numbers below a bound that pass a test, in increasing order. -/
noncomputable def filterBelow (n : ℕ) (f : ℕ → Bool) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l)
    (fun i r l => r (cond (f i) (i :: l) l)) n []

/-- The numbers below a bound that pass a test are those of the range. -/
theorem filterBelow_eq (n : ℕ) (f : ℕ → Bool) : filterBelow n f = (List.range n).filter f := by
  suffices h : ∀ (n : ℕ) (l : List ℕ), (Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l)
      (fun i r l => r (cond (f i) (i :: l) l)) n l) = (List.range n).filter f ++ l by
    exact (h n []).trans (List.append_nil _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro l
    simp only [ih, List.range_succ, List.filter_append, List.append_assoc]
    cases h : f n <;> simp [h]

/-- The conjunction over a list. -/
noncomputable def allIn {α : Type*} (l : List α) (f : α → Bool) : Bool :=
  List.rec true (fun a _ r => f a && r) l

/-- The conjunction over a list is `List.all`. -/
theorem allIn_eq {α : Type*} (l : List α) (f : α → Bool) : allIn l f = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, ← ih]; rfl

/-- The concatenation of two lists. -/
noncomputable def concatLists {α : Type*} (l m : List α) : List α :=
  List.rec m (fun a _ r => a :: r) l

/-- The concatenation of two lists is `++`. -/
theorem concatLists_eq {α : Type*} (l m : List α) : concatLists l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, ← ih]; rfl

/-- The images of the members of a list. -/
noncomputable def imageList {α β : Type*} (l : List α) (f : α → β) : List β :=
  List.rec [] (fun a _ r => f a :: r) l

/-- The images of the members of a list are those of `List.map`. -/
theorem imageList_eq {α β : Type*} (l : List α) (f : α → β) : imageList l f = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ← ih]; rfl

/-- The lists attached to the members of a list, one after another. -/
noncomputable def bindList {α β : Type*} (l : List α) (f : α → List β) : List β :=
  List.rec [] (fun a _ r => concatLists (f a) r) l

/-- The lists attached to the members of a list are those of `List.flatMap`. -/
theorem bindList_eq {α β : Type*} (l : List α) (f : α → List β) : bindList l f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ← ih, ← concatLists_eq]; rfl

/-- The entry of a list at a place, zero beyond its end. -/
noncomputable def itemAt (l : List ℕ) (k : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r k => cond (Nat.beq k 0) a (r (Nat.sub k 1))) l k

/-- The entry of a list at a place is that of `List.getD`. -/
theorem itemAt_eq (l : List ℕ) : ∀ k, itemAt l k = l.getD k 0 := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    rintro (_ | k)
    · rfl
    · rw [List.getD_cons_succ, ← ih]; rfl

/-- The `k`-th digit of a number in base sixteen. -/
def nibble (P k : ℕ) : ℕ := Nat.land (Nat.shiftRight P (Nat.mul 4 k)) 15

/-- The digit at a place of a table with sixteen columns. -/
def nibbleAt (P i j : ℕ) : ℕ := nibble P (Nat.add (Nat.mul 16 i) j)

/-- A pair lies in a packed set of pairs of numbers below thirty-two. -/
def pairIn (B i j : ℕ) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight B (Nat.add (Nat.mul 32 i) j))) 1

/-- A number lies in a packed set of numbers. -/
def numIn (B i : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight B i)) 1

/-- The packed set of the listed pairs. -/
def packPairs (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun e B => Nat.lor B (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 e.1) e.2))) 0

/-- The packed set of the listed numbers. -/
def packNums (L : List ℕ) : ℕ := L.foldr (fun e B => Nat.lor B (Nat.shiftLeft 1 e)) 0

/-- Membership in a packed set is the test of a bit. -/
theorem numIn_eq_testBit (B i : ℕ) : numIn B i = B.testBit i := by
  rw [numIn, Nat.testBit]
  change Nat.beq (1 &&& B >>> i) 1 = ((1 &&& B >>> i) != 0)
  have h : 1 &&& B >>> i = (B >>> i) % 2 := Nat.one_and_eq_mod_two _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (B >>> i) with h' | h' <;> rw [h'] <;> rfl

/-- The packed set of numbers has the listed members. -/
theorem numIn_packNums (L : List ℕ) (i : ℕ) : numIn (packNums L) i = true ↔ i ∈ L := by
  rw [numIn_eq_testBit]
  induction L with
  | nil => simp [packNums]
  | cons a L ih =>
    change (packNums L ||| 1 <<< a).testBit i = true ↔ _
    rw [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      decide_eq_true_eq, List.mem_cons]
    constructor <;> rintro (h | h)
    exacts [Or.inr h, Or.inl h.symm, Or.inr h.symm, Or.inl h]

/-- The packed set of pairs below thirty-two has the listed members. -/
theorem pairIn_packPairs {L : List (ℕ × ℕ)} (hL : ∀ e ∈ L, e.2 < 32) {i j : ℕ} (hj : j < 32) :
    pairIn (packPairs L) i j = true ↔ (i, j) ∈ L := by
  change numIn (packPairs L) (32 * i + j) = true ↔ _
  rw [numIn_eq_testBit]
  induction L with
  | nil => simp [packPairs]
  | cons a L ih =>
    change (packPairs L ||| 1 <<< (32 * a.1 + a.2)).testBit (32 * i + j) = true ↔ _
    rw [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      ih fun e he => hL e (List.mem_cons_of_mem _ he), decide_eq_true_eq, List.mem_cons]
    obtain ⟨a1, a2⟩ := a
    have := hL (a1, a2) (List.mem_cons_self ..)
    simp only [Prod.mk.injEq] at this ⊢
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl ⟨by omega, by omega⟩
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inr rfl
      · exact Or.inl h

/-- The packed arrows of a block on numbers. -/
noncomputable def blockPairs (t : BlockType) (l : List ℕ) : ℕ :=
  List.rec 0 (fun e _ B => Nat.lor B
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (itemAt l e.1)) (itemAt l e.2)))) t.edges

/-- The packed arrows of a block are the packed set of its arrows. -/
theorem blockPairs_eq (t : BlockType) (l : List ℕ) :
    blockPairs t l = packPairs (t.edges.map fun e => (l.getD e.1 0, l.getD e.2 0)) := by
  unfold blockPairs
  induction t.edges with
  | nil => rfl
  | cons e es ih =>
    change Nat.lor (List.rec 0 _ es)
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (itemAt l e.1)) (itemAt l e.2))) = _
    rw [ih, itemAt_eq, itemAt_eq]
    rfl

/-- The packed set of the first `k` listed numbers. -/
noncomputable def packTake (k : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r k => cond (Nat.beq k 0) 0 (Nat.lor (r (Nat.sub k 1)) (Nat.shiftLeft 1 a))) l k

/-- The packed set of the listed numbers after the first `k`. -/
noncomputable def packDrop (k : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r k => cond (Nat.beq k 0) (Nat.lor (r 0) (Nat.shiftLeft 1 a)) (r (Nat.sub k 1))) l k

/-- The first numbers of a list, packed. -/
theorem packTake_eq (l : List ℕ) : ∀ k, packTake k l = packNums (l.take k) := by
  induction l with
  | nil => rintro (_ | k) <;> rfl
  | cons a l ih =>
    rintro (_ | k)
    · rfl
    · change Nat.lor (packTake k l) (Nat.shiftLeft 1 a) = _
      rw [ih]; rfl

/-- The numbers of a list after the first ones, packed. -/
theorem packDrop_eq (l : List ℕ) : ∀ k, packDrop k l = packNums (l.drop k) := by
  induction l with
  | nil => rintro (_ | k) <;> rfl
  | cons a l ih =>
    rintro (_ | k)
    · change Nat.lor (packDrop 0 l) (Nat.shiftLeft 1 a) = _
      rw [ih]; rfl
    · change packDrop k l = _
      rw [ih]; rfl

/-- The packed outlets of a block on numbers. -/
noncomputable def blockOutlets (t : BlockType) (l : List ℕ) : ℕ := packTake t.numOutlets l

/-- The packed dead ends of a block on numbers. -/
noncomputable def blockDeads (t : BlockType) (l : List ℕ) : ℕ := packDrop t.numOutlets l

/-- The labels of the edges of a kind are below its size, each edge occurring once. -/
theorem edges_spec (t : BlockType) :
    (∀ e ∈ t.edges, e.1 < t.card ∧ e.2 < t.card) ∧ t.edges.Nodup := by
  cases t <;> decide +kernel

/-- The arrows of a valid block on numbers below thirty-two are its packed pairs. -/
theorem arrows_eq_pairIn {t : BlockType} {l : List ℕ} (hv : (⟨t, l⟩ : Block ℕ).Valid)
    (hl : ∀ x ∈ l, x < 32) (i : ℕ) {j : ℕ} (hj : j < 32) :
    (⟨t, l⟩ : Block ℕ).arrows i j = cond (pairIn (blockPairs t l) i j) 1 0 := by
  obtain ⟨hlt, hnd⟩ := edges_spec t
  obtain ⟨hlen, hn⟩ := hv
  simp only at hlen hn
  have hmem : pairIn (blockPairs t l) i j = true ↔
      ∃ e ∈ t.edges, l.getD e.1 0 = i ∧ l.getD e.2 0 = j := by
    rw [blockPairs_eq, pairIn_packPairs ?_ hj]
    · simp [Prod.ext_iff]
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      dsimp only
      rw [List.getD_eq_getElem _ _ (hlen ▸ (hlt e' he').2)]
      exact hl _ (List.getElem_mem _)
  have hp : ∀ e ∈ t.edges,
      (l[e.1]? = some i ∧ l[e.2]? = some j) ↔ (l.getD e.1 0 = i ∧ l.getD e.2 0 = j) := by
    intro e he
    obtain ⟨h1, h2⟩ := hlt e he
    rw [List.getElem?_eq_getElem (hlen ▸ h1), List.getElem?_eq_getElem (hlen ▸ h2),
      List.getD_eq_getElem _ _ (hlen ▸ h1), List.getD_eq_getElem _ _ (hlen ▸ h2)]
    simp
  by_cases h : ∃ e ∈ t.edges, l.getD e.1 0 = i ∧ l.getD e.2 0 = j
  · rw [hmem.2 h]
    obtain ⟨e₀, he₀, h₀⟩ := h
    rw [cond_true, Block.arrows, List.countP_congr (q := fun e => e == e₀) fun e he => ?_]
    · exact List.count_eq_one_of_mem hnd he₀
    · simp only [decide_eq_true_eq, hp e he, beq_iff_eq]
      refine ⟨fun hh => ?_, fun hh => hh ▸ h₀⟩
      obtain ⟨a1, a2⟩ := hlt e he
      obtain ⟨b1, b2⟩ := hlt e₀ he₀
      have r1 := hh.1.trans h₀.1.symm
      have r2 := hh.2.trans h₀.2.symm
      rw [List.getD_eq_getElem _ _ (hlen ▸ a1), List.getD_eq_getElem _ _ (hlen ▸ b1)] at r1
      rw [List.getD_eq_getElem _ _ (hlen ▸ a2), List.getD_eq_getElem _ _ (hlen ▸ b2)] at r2
      exact Prod.ext (hn.getElem_inj_iff.1 r1) (hn.getElem_inj_iff.1 r2)
  · rw [Bool.eq_false_iff.2 fun hh => h (hmem.1 hh), cond_false, Block.arrows,
      List.countP_eq_zero]
    intro e he
    simp only [decide_eq_true_eq, hp e he]
    exact fun hh => h ⟨e, he, hh⟩

/-- The use of a vertex by a block on numbers is read from its packed outlets and dead ends. -/
theorem slots_eq_numIn (t : BlockType) (l : List ℕ) (i : ℕ) :
    (⟨t, l⟩ : Block ℕ).slots i =
      cond (numIn (blockOutlets t l) i) 1 (cond (numIn (blockDeads t l) i) 2 0) := by
  have hsplit : i ∈ l ↔ i ∈ l.take t.numOutlets ∨ i ∈ l.drop t.numOutlets := by
    conv_lhs => rw [← List.take_append_drop t.numOutlets l]
    exact List.mem_append
  simp only [Block.slots, blockOutlets, blockDeads, packTake_eq, packDrop_eq]
  by_cases h1 : i ∈ l.take t.numOutlets
  · rw [if_pos h1, (numIn_packNums _ i).2 h1, cond_true]
  · rw [if_neg h1, Bool.eq_false_iff.2 fun hh => h1 ((numIn_packNums _ i).1 hh), cond_false]
    by_cases h2 : i ∈ l.drop t.numOutlets
    · rw [if_pos (hsplit.2 (Or.inr h2)), (numIn_packNums _ i).2 h2, cond_true]
    · rw [if_neg fun h => (hsplit.1 h).elim h1 h2,
        Bool.eq_false_iff.2 fun hh => h2 ((numIn_packNums _ i).1 hh), cond_false]

end Cluster.Quiv
