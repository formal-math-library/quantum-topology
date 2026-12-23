/-
Sums over items and over the cuts with a small piece.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Classes

/-!
# Sums over items and small cuts

Bookkeeping for the classes of degenerations: sums over the items of a list with their
surroundings, sums over opened blocks, and the cuts with a piece of no or one slot.

* `ChainFactorization.itemSum_map`, `itemSum_congr`, `itemSum_add`.
* `ChainFactorization.cutSum_middle_nil`, `cutSum_middle_singleton`, `cutSum_head`.
-/

universe u w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} {M : Type w} [AddCommMonoid M]

section Items

variable {N : Type w} [AddCommGroup N]
  {f g : List (CellItem L W CI OI OO) → CellItem L W CI OI OO →
    List (CellItem L W CI OI OO) → N}

theorem itemSum_map (φ : CellItem L W CI OI OO → CellItem L W CI OI OO)
    (pre R : List (CellItem L W CI OI OO)) :
    itemSum f (pre.map φ) (R.map φ) =
      itemSum (fun p y q => f (p.map φ) (φ y) (q.map φ)) pre R := by
  induction R generalizing pre with
  | nil => rfl
  | cons y R ih =>
    rw [List.map_cons, itemSum, itemSum, ← ih (pre ++ [y]), List.map_append, List.map_singleton]

theorem itemSum_congr {pre R : List (CellItem L W CI OI OO)}
    (h : ∀ A y B, pre ++ R = A ++ y :: B → f A y B = g A y B) :
    itemSum f pre R = itemSum g pre R := by
  induction R generalizing pre with
  | nil => rfl
  | cons y R ih =>
    rw [itemSum, itemSum, h pre y R rfl, ih fun A z B e => h A z B (by simpa using e)]

theorem itemSum_add (pre R : List (CellItem L W CI OI OO)) :
    itemSum (fun p y q => f p y q + g p y q) pre R = itemSum f pre R + itemSum g pre R := by
  induction R generalizing pre with
  | nil => simp [itemSum]
  | cons y R ih => rw [itemSum, itemSum, itemSum, ih]; abel

/-- A sum over the slots with room, item by item. -/
theorem sum_stableSlots (G : ℕ → N) (pre R : List (CellItem L W CI OI OO)) :
    itemSum (fun _ y _ => if y.isStable then ((y.word.map Prod.fst).map G).sum else 0) pre R =
      ((stableSlots R).map G).sum := by
  induction R generalizing pre with
  | nil => rfl
  | cons y R ih =>
    rw [itemSum, ih]
    cases h : y.isStable <;> simp [stableSlots, h]

end Items

section Openings

variable {A E : Type*} [DecidableEq A]

/-- A new place after a new place is the second new place after the old one. -/
theorem openSum_openSum_new {k n m : A} (hkn : k ≠ n) (hkm : k ≠ m)
    {P : List (A × List E)} (hd : (P.map Prod.fst).Nodup) (hn : n ∉ P.map Prod.fst)
    (G : List (A × List E) → M) :
    openSum k n (openSum n m G) P = openSum k m (openSum k n G) P := by
  by_cases hk : k ∈ P.map Prod.fst
  · obtain ⟨⟨k', B⟩, hB, rfl⟩ := List.mem_map.1 hk
    obtain ⟨X, Y, rfl⟩ := List.append_of_mem hB
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or] at hn hd ⊢
    obtain ⟨-, hd₂, hd₃⟩ := List.nodup_append.1 hd
    have hX : k' ∉ X.map Prod.fst := fun h => hd₃ k' h k' List.mem_cons_self rfl
    have hY := (List.nodup_cons.1 hd₂).1
    have hb : blockOf (X ++ (k', B) :: Y) k' = B := by
      rw [blockOf, List.lookup_append, List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
        fun e => hX (by rw [e]; exact List.mem_map_of_mem hp)]
      simp
    have hl : ∀ {x : A}, x ∉ X.map Prod.fst → X.lookup x = none := fun {x} hx =>
      List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
        fun e => hx (by rw [e]; exact List.mem_map_of_mem hp)
    simp only [openSum, hb]
    rw [wordSum_congr (G := fun a b => wordSum (fun b₁ b₂ =>
        G (X ++ (k', a) :: (n, b₁) :: (m, b₂) :: Y)) b) fun a b _ => ?_,
      wordSum_congr (F := fun a b => wordSum _ (blockOf (openBlocks k' m a b _) k'))
        (G := fun a b => wordSum (fun a₁ a₂ =>
          G (X ++ (k', a₁) :: (n, a₂) :: (m, b) :: Y)) a) fun a b _ => ?_]
    · exact (wordSum_assoc (fun a₁ a₂ b => G (X ++ (k', a₁) :: (n, a₂) :: (m, b) :: Y)) B).symm
    · rw [openBlocks_split hX hY]
      simp only [blockOf, List.lookup_append, hl hX, Option.none_or, List.lookup_cons_self,
        Option.getD_some]
      exact wordSum_congr fun a₁ a₂ _ => congrArg G (openBlocks_split hX
        (by simp [hY, hkm]))
    · rw [openBlocks_split hX hY]
      simp only [blockOf, List.lookup_append, hl hn.1, List.lookup_cons, beq_false_of_ne hn.2.1,
        Option.none_or, beq_self_eq_true, Option.getD_some]
      refine wordSum_congr fun b₁ b₂ _ => congrArg G ?_
      rw [show X ++ (k', a) :: (n, b) :: Y = (X ++ [(k', a)]) ++ (n, b) :: Y by simp,
        openBlocks_split (by simp [hn.1, Ne.symm hkn]) hn.2.2]
      simp
  · rw [openSum, openSum, blockOf_eq_nil hk]
    simp [wordSum, openSum, openBlocks_of_notMem hk, openBlocks_of_notMem hn, blockOf_eq_nil hk,
      blockOf_eq_nil hn]

end Openings

section Cuts

variable {E : Type*}

private theorem wordSum_ite_right_nil (F : List E → M) : ∀ w : List E,
    wordSum (fun a b => if b = [] then F a else 0) w = F w
  | [] => by simp [wordSum]
  | x :: w => by
    rw [wordSum, if_neg (List.cons_ne_nil _ _), zero_add,
      wordSum_ite_right_nil (fun a => F (x :: a)) w]

private theorem wordSum_lastSlot (G : ℕ → M) : ∀ (x : ℕ × Option L) (w : List (ℕ × Option L)),
    wordSum (fun a _ => G (lastSlot (x :: a))) w = ((x :: w).map fun z => G z.1).sum
  | x, [] => by simp [wordSum, lastSlot]
  | x, y :: w => by
    rw [wordSum, show (fun a (_ : List (ℕ × Option L)) => G (lastSlot (x :: y :: a))) =
      fun a _ => G (lastSlot (y :: a)) from funext fun a => funext fun _ => by
        simp [lastSlot, List.getLast?_cons_cons], wordSum_lastSlot G y w]
    simp [lastSlot]

private theorem wordSum_head (G : E → M) : ∀ w : List E,
    wordSum (fun _ b => b.head?.elim 0 G) w = (w.map G).sum
  | [] => by simp [wordSum]
  | y :: w => by rw [wordSum, wordSum_head G w]; simp

/-- The cuts with nothing between. -/
theorem cutSum_middle_nil (G : ℕ → M) (w : List (ℕ × Option L)) :
    cutSum (fun P B _ => if P ≠ [] ∧ B = [] then G (lastSlot P) else 0) w =
      (w.map fun z => G z.1).sum := by
  classical
  have e : ∀ P Q : List (ℕ × Option L),
      wordSum (fun B _ => if P ≠ [] ∧ B = [] then G (lastSlot P) else 0) Q =
        if P = [] then 0 else G (lastSlot P) := fun P Q => by
    by_cases hP : P = []
    · simp [hP, wordSum_zero]
    · simpa [hP] using wordSum_ite_nil (fun _ => G (lastSlot P)) Q
  simp only [cutSum, e]
  cases w with
  | nil => simp [wordSum]
  | cons x w =>
    rw [wordSum, if_pos rfl, zero_add, wordSum_congr fun a b _ => if_neg (List.cons_ne_nil x a),
      wordSum_lastSlot]

/-- The cuts with one slot between, not at the start. -/
theorem cutSum_middle_singleton (G : ℕ → M) (w : List (ℕ × Option L)) :
    cutSum (fun P B _ => if P ≠ [] ∧ B.length = 1 then G (lastSlot B) else 0) w =
      (w.tail.map fun z => G z.1).sum := by
  classical
  have e : ∀ P Q : List (ℕ × Option L),
      wordSum (fun B _ => if P ≠ [] ∧ B.length = 1 then G (lastSlot B) else 0) Q =
        if P = [] then 0 else Q.head?.elim 0 fun z => G z.1 := fun P Q => by
    by_cases hP : P = []
    · simp [hP, wordSum_zero]
    · cases Q with
      | nil => simp [wordSum, hP]
      | cons y Q =>
        rw [wordSum, if_neg (by simp), zero_add, wordSum_congr (G := fun a _ =>
          if a = [] then G y.1 else 0) fun a b _ => by
            cases a <;> simp [hP, lastSlot]]
        simpa [hP] using wordSum_ite_nil (fun _ => G y.1) Q
  simp only [cutSum, e]
  cases w with
  | nil => simp [wordSum]
  | cons x w =>
    rw [wordSum, if_pos rfl, zero_add, wordSum_congr fun a b _ => if_neg (List.cons_ne_nil x a),
      wordSum_head]
    rfl

/-- The cut with the first letter in front and nothing behind. -/
theorem cutSum_head (G : List E → List E → M) (h : E) (T : List E) :
    cutSum (fun P B R => if P.length = 1 ∧ R = [] then G P B else 0) (h :: T) = G [h] T := by
  classical
  have e : ∀ P Q : List E, wordSum (fun B R => if P.length = 1 ∧ R = [] then G P B else 0) Q =
      if P.length = 1 then G P Q else 0 := fun P Q => by
    by_cases hP : P.length = 1
    · simpa [hP] using wordSum_ite_right_nil (G P) Q
    · simp [hP, wordSum_zero]
  simp only [cutSum, e]
  rw [wordSum, if_neg (by simp), zero_add,
    wordSum_congr (G := fun a b => if a = [] then G [h] b else 0) fun a b _ => by
      cases a <;> simp, wordSum_ite_nil]

end Cuts

end ChainFactorization
