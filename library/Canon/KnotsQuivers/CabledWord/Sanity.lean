/-
Tests for cables of braid words.
-/
import Canon.Braid.BlockCrossing
import Canon.Braid.Perm
import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.FoamCategories.KRSS.CableBraid
import Canon.Lemmas.FoamCategories.KRSS.CablePermutation

/-!
# Tests for the cable of a braid word

* values on small words, the order of the inverse letters, the place of a later crossing;
* the cable of width one is the word, of width zero is empty, and it has `r²` letters per letter;
* the cable of a crossing of width two is `X_{2,2}`, an inverse letter gives the inverse braid;
* the exponent sum is multiplied by `r²`;
* words of the same braid have cables of the same braid, in particular across the Artin relations;
* the cable carries blocks as the word carries strands, and for a knot all labels are equal;
* with labels: values, constant labels give `cableWord`, the inverse of a crossing cancels it,
  blocks follow their strands, and the braid relation holds between cables of different widths.
-/

namespace KnotsQuivers.CabledWordSanity

open Braid

/-- A positive crossing of two cables of two strands. -/
theorem cable_crossing :
    ((cableWord 2 ([(0, true)] : List (Fin (2 - 1) × Bool))).map fun x => (x.1.val, x.2)) =
      [(1, true), (0, true), (2, true), (1, true)] := by
  decide

/-- A negative crossing gives the inverse letters in the opposite order. -/
theorem cable_inverse_crossing :
    ((cableWord 2 ([(0, false)] : List (Fin (2 - 1) × Bool))).map fun x => (x.1.val, x.2)) =
      [(1, false), (2, false), (0, false), (1, false)] := by
  decide

/-- The second crossing on three strands lies on the second and the third cable; the order of the
letters of the word is kept. -/
theorem cable_shifted :
    ((cableWord 2 ([(1, true), (0, false)] : List (Fin (3 - 1) × Bool))).map
        fun x => (x.1.val, x.2)) =
      [(3, true), (2, true), (4, true), (3, true),
        (1, false), (2, false), (0, false), (1, false)] := by
  decide

/-- Three parallel strands cross three. -/
theorem cable_three :
    ((cableWord 3 ([(0, true)] : List (Fin (2 - 1) × Bool))).map fun x => x.1.val) =
      [2, 1, 0, 3, 2, 1, 4, 3, 2] := by
  decide

/-- The cable of width one is the word itself. -/
theorem cable_one {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ((cableWord 1 w).map fun x => (x.1.val, x.2)) = w.map fun x => (x.1.val, x.2) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [cableWord, List.flatMap_cons, List.map_append] at *
    rw [ih]
    obtain ⟨i, b⟩ := x
    cases b <;> simp [cableLetter, List.finRange_succ]

/-- The cable of width zero is empty. -/
theorem cable_zero {n : ℕ} (w : List (Fin (n - 1) × Bool)) : cableWord 0 w = [] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    simp only [cableWord, List.flatMap_cons] at *
    rw [ih]
    cases b <;> simp [cableLetter]

theorem length_cableLetter (r n : ℕ) (i : Fin (n - 1)) :
    (cableLetter r n i).length = r * r := by
  simp [cableLetter, List.length_flatMap]

/-- A cable has `r²` times as many letters. -/
theorem length_cable {n : ℕ} (r : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (cableWord r w).length = r * r * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [cableWord, List.flatMap_cons, List.length_append, List.length_cons] at *
    rw [ih]
    obtain ⟨i, b⟩ := x
    cases b <;> simp [length_cableLetter, Nat.mul_add, Nat.add_comm]

/-- The cable of the inverse of a crossing is the inverse of its cable. -/
theorem cable_cancel {n : ℕ} (r : ℕ) (i : Fin (n - 1)) :
    BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r [(i, true), (i, false)])) = 1 := by
  have h : ((cableLetter r n i).reverse.map fun y => (y.1, false)) =
      FreeGroup.invRev (cableLetter r n i) := by
    rw [FreeGroup.invRev, List.map_reverse]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    simp only [cableLetter, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨a, -, b, -, rfl⟩ := hy
    rfl
  have hw : cableWord r [(i, true), (i, false)] =
      cableLetter r n i ++ FreeGroup.invRev (cableLetter r n i) := by
    rw [← h]
    simp [cableWord]
  rw [hw, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel, map_one]

/-- The exponent sum of the cable of a negative crossing is minus the square of the width. -/
theorem exponentSum_cable_crossing :
    Multiplicative.toAdd (BraidGroup.exponentSum (2 * 3) (BraidGroup.mk (2 * 3) (FreeGroup.mk
      (cableWord 3 ([(0, false)] : List (Fin (2 - 1) × Bool)))))) = -9 := by
  decide

/-- A positive crossing of two cables of two strands is the braid `X_{2,2}`. -/
theorem cable_eq_blockCrossing :
    BraidGroup.mk (2 * 2) (FreeGroup.mk (cableWord 2 ([(0, true)] : List (Fin (2 - 1) × Bool)))) =
      blockCrossing 2 2 := by
  have hl : (cableWord 2 ([(0, true)] : List (Fin (2 - 1) × Bool))) =
      [(1, true), (0, true), (2, true), (1, true)] := by decide
  rw [hl]
  change BraidGroup.σ (n := 4) 1 * (BraidGroup.σ 0 * (BraidGroup.σ 2 * BraidGroup.σ 1)) = _
  simp [blockCrossing, List.finRange_succ, mul_assoc]

/-- The blocks are carried to each other: the cable of a crossing moves the strands of one block
to the other, keeping their order. -/
theorem cable_toPerm :
    BraidGroup.toPerm (2 * 2)
        (BraidGroup.mk (2 * 2) (FreeGroup.mk (cableWord 2 ([(0, true)] : List (Fin (2 - 1) × Bool))))) =
      Equiv.swap 0 2 * Equiv.swap 1 3 := by
  decide

/-- The cable respects the braid relations: words of the same braid have cables of the same
braid. -/
theorem cable_respects_braids {n : ℕ} (r : ℕ) {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w)) =
      BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w')) :=
  FoamCat.mk_cableWord_eq_of_mk_eq h

/-- The braid relation of three strands holds between their cables. -/
theorem cable_braid_relation (r : ℕ) :
    BraidGroup.mk (3 * r) (FreeGroup.mk
        (cableWord r ([(0, true), (1, true), (0, true)] : List (Fin (3 - 1) × Bool)))) =
      BraidGroup.mk (3 * r) (FreeGroup.mk
        (cableWord r ([(1, true), (0, true), (1, true)] : List (Fin (3 - 1) × Bool)))) :=
  cable_respects_braids r (by
    change BraidGroup.σ (n := 3) 0 * (BraidGroup.σ 1 * BraidGroup.σ 0) =
      BraidGroup.σ 1 * (BraidGroup.σ 0 * BraidGroup.σ 1)
    rw [← mul_assoc, BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl, mul_assoc])

/-- The cable of a word carries each block to the block to which the word carries its strand. -/
theorem cable_blocks {n : ℕ} (r : ℕ) (w : List (Fin (n - 1) × Bool)) (b : Fin n)
    (i : Fin (n * r)) (hb : (i : ℕ) / r = b) :
    (strandPerm (cableWord r w) i : ℕ) / r = strandPerm w b :=
  FoamCat.val_strandPerm_cableWord_div r w b i hb

/-- When the closure of a word is a knot, labels of the strands that agree along the components
are all equal, so one width serves every strand. -/
theorem labels_eq_of_knot {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ i j : Fin n, (strandPerm w).SameCycle i j) (l : Fin n → ℕ)
    (hl : ∀ i, l (strandPerm w i) = l i) (i j : Fin n) : l i = l j := by
  obtain ⟨t, rfl⟩ := (hw i j).exists_nat_pow_eq
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, hl, ih]

/-- With constant labels the labelled cable is the cable. -/
theorem labelledCableWord_const {n : ℕ} (r : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (labelledCableWord (fun _ => r) w).map (fun x => (x.1.val, x.2)) =
      (cableWord r w).map fun x => (x.1.val, x.2) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hl : ∀ i : Fin (n - 1), (labelledLetter (fun _ => r) i).map (fun y => (y.1.val, y.2)) =
        (cableLetter r n i).map fun y => (y.1.val, y.2) := fun i => by
      simp [labelledLetter, cableLetter, List.map_flatMap, Function.comp_def]
    rw [labelledCableWord, cableWord, List.flatMap_cons, List.map_append, List.map_append,
      List.map_map]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b
    · have h := congrArg (fun L => L.reverse.map fun p : ℕ × Bool => (p.1, false)) (hl i)
      simpa [List.map_reverse, List.map_map, Function.comp_def] using h
    · simpa using hl i

/-- A strand with one parallel crosses a strand with two, and the two crossed back. -/
theorem labelledCableWord_values :
    ((labelledCableWord ![1, 2] ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).map
        fun x => (x.1.val, x.2)) = [(0, true), (1, true), (1, true), (0, true)] ∧
      ((labelledCableWord ![1, 2] ([(0, false)] : List (Fin (2 - 1) × Bool))).map
        fun x => (x.1.val, x.2)) = [(0, false), (1, false)] := by
  decide

/-- A later crossing meets the labels carried there by the earlier ones, and a strand labelled
zero disappears. -/
theorem labelledCableWord_moved :
    ((labelledCableWord ![1, 0, 2] ([(1, true), (0, true)] : List (Fin (3 - 1) × Bool))).map
        fun x => (x.1.val, x.2)) = [(0, true), (1, true)] ∧
      ((labelledCableWord ![2, 0, 1] ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).map
        fun x => (x.1.val, x.2)) = [(1, false), (0, false)] := by
  decide

/-- The blocks follow their strands: under the crossing of a double and a single strand the
strand of the single one ends at the left. -/
theorem labelledCableWord_toPerm :
    (strandPerm (labelledCableWord ![2, 1] ([(0, true)] : List (Fin (2 - 1) × Bool)))
        ⟨2, by decide⟩).val = 0 ∧
      (strandPerm (labelledCableWord ![2, 1] ([(0, true)] : List (Fin (2 - 1) × Bool)))
        ⟨0, by decide⟩).val = 1 := by
  decide

/-- A crossing followed by its inverse gives the trivial braid, whatever the labels. -/
theorem labelledCableWord_cancel {n : ℕ} (l : Fin n → ℕ) (i : Fin (n - 1)) :
    BraidGroup.mk (∑ k, l k) (FreeGroup.mk (labelledCableWord l [(i, true), (i, false)])) = 1 := by
  have hl : (l ∘ BraidGroup.adjSwap n i) ∘ BraidGroup.adjSwap n i = l := by
    funext k
    simp [BraidGroup.adjSwap]
  have hv : ∀ (l' : Fin n → ℕ) (h : l' = l)
      (hc : (∑ k, l' k) - 1 = (∑ k, l k) - 1),
      (labelledLetter l' i).reverse.map (fun y => (Fin.cast hc y.1, false)) =
        FreeGroup.invRev (labelledLetter l i) := by
    intro l' h hc
    subst h
    rw [FreeGroup.invRev, List.map_reverse]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    simp only [labelledLetter, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨a, -, b, -, rfl⟩ := hy
    rfl
  have h : labelledCableWord l [(i, true), (i, false)] =
      labelledLetter l i ++ FreeGroup.invRev (labelledLetter l i) := by
    simp only [labelledCableWord, if_true, Bool.false_eq_true, if_false, List.map_nil,
      List.append_nil, List.map_map]
    congr 1
    exact hv _ hl (by rw [hl])
  rw [h, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel, map_one]

/-- The braid relation holds between cables of different widths. -/
theorem labelledCableWord_braid_relation :
    BraidGroup.mk (∑ k, (![2, 1, 1] : Fin 3 → ℕ) k) (FreeGroup.mk (labelledCableWord ![2, 1, 1]
        ([(0, true), (1, true), (0, true)] : List (Fin (3 - 1) × Bool)))) =
      BraidGroup.mk (∑ k, (![2, 1, 1] : Fin 3 → ℕ) k) (FreeGroup.mk (labelledCableWord ![2, 1, 1]
        ([(1, true), (0, true), (1, true)] : List (Fin (3 - 1) × Bool)))) := by
  let s := fun i : Fin 3 => (BraidGroup.σ i : BraidGroup 4)
  change s 1 * (s 0 * (s 2 * (s 1 * s 0))) = s 2 * (s 1 * (s 0 * (s 2 * s 1)))
  have c : s 0 * s 2 = s 2 * s 0 := BraidGroup.σ_comm (n := 4) (i := 0) (j := 2) le_rfl
  have b₁ : s 0 * s 1 * s 0 = s 1 * s 0 * s 1 := BraidGroup.σ_braid (n := 4) (i := 0) (j := 1) rfl
  have b₂ : s 1 * s 2 * s 1 = s 2 * s 1 * s 2 := BraidGroup.σ_braid (n := 4) (i := 1) (j := 2) rfl
  calc s 1 * (s 0 * (s 2 * (s 1 * s 0)))
      = s 1 * s 2 * (s 0 * s 1 * s 0) := by
        rw [← mul_assoc (s 0), c]; simp only [mul_assoc]
    _ = s 1 * s 2 * (s 1 * s 0 * s 1) := by rw [b₁]
    _ = s 1 * s 2 * s 1 * (s 0 * s 1) := by simp only [mul_assoc]
    _ = s 2 * s 1 * s 2 * (s 0 * s 1) := by rw [b₂]
    _ = s 2 * (s 1 * ((s 2 * s 0) * s 1)) := by simp only [mul_assoc]
    _ = s 2 * (s 1 * (s 0 * (s 2 * s 1))) := by rw [← c]; simp only [mul_assoc]

end KnotsQuivers.CabledWordSanity
