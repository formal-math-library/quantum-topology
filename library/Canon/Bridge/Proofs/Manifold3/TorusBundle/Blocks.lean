import Canon.Bridge.Proofs.Manifold3.TorusBundle.Necklace
import Canon.Other.Proofs.Lemmas.Braid.Word.Level
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.FrontOrdered

/-!
# The blocks of the braid of a necklace in a row

In a turn the odd rings of the row pass twice in front of their right neighbours, the ring at the
left end winds once round the axis, travels to the other end, and the same crossings are passed
back the other way: eight words, whose product is the braid of the necklace.

## Main definitions

* `Canon.TorusNecklace.blocks`: the words;
* `Canon.TorusNecklace.blockRank`: the orders in depth;
* `Canon.TorusNecklace.blockPerm`: the positions between the words.

## Main results

* `Canon.TorusNecklace.frontOrdered_blocks`, `Canon.TorusNecklace.blockPerm_succ`;
* `Canon.TorusNecklace.ofWord_blocks`: the product.
-/

noncomputable section

open Canon.BraidGroup

namespace Canon.TorusNecklace

variable (m : ℕ) [NeZero m]

/-- The word of the crossings of the rings `2 * j + 1` with their right neighbours. -/
def pairsWord (b : Bool) : BraidWord (2 * m + 1) :=
  List.ofFn fun j : Fin m => (⟨2 * j + 1, by omega⟩, b)

/-- The crossings in a run upwards from the axis to the last ring. -/
def tripWord (b : Bool) : BraidWord (2 * m + 1) :=
  List.ofFn fun i : Fin (2 * m) => (⟨i, by omega⟩, b)

/-- The eight words. -/
def blocks : Fin 8 → BraidWord (2 * m + 1) :=
  ![pairsWord m false, pairsWord m false, [(⟨0, by have := NeZero.pos m; omega⟩, false)],
    tripWord m false, pairsWord m true, pairsWord m true, (tripWord m true).reverse,
    [(⟨0, by have := NeZero.pos m; omega⟩, true)]]

/-- The orders in depth in the words. -/
def blockRank : Fin 8 → Fin (2 * m + 1) → ℤ :=
  ![fun p => (p : ℕ), fun p => (p : ℕ), fun p => (p : ℕ), fun p => (p : ℕ),
    fun p => -((p : ℕ) : ℤ), fun p => -((p : ℕ) : ℤ), fun p => -((p : ℕ) : ℤ),
    fun p => -((p : ℕ) : ℤ)]

/-- The exchange of each odd position with the next one. -/
def pairSwap : Equiv.Perm (Fin (2 * m + 1)) where
  toFun p := ⟨if p.val = 0 then 0 else if p.val % 2 = 1 then p.val + 1 else p.val - 1,
    by have := p.isLt; split_ifs <;> omega⟩
  invFun p := ⟨if p.val = 0 then 0 else if p.val % 2 = 1 then p.val + 1 else p.val - 1,
    by have := p.isLt; split_ifs <;> omega⟩
  left_inv p := Fin.ext (by have := p.isLt; simp only; grind)
  right_inv p := Fin.ext (by have := p.isLt; simp only; grind)

/-- The first ring sent to the end of the row and the others one place down. -/
def cycleDown : Equiv.Perm (Fin (2 * m + 1)) where
  toFun p := ⟨if p.val = 0 then 0 else if p.val = 1 then 2 * m else p.val - 1,
    by have := p.isLt; split_ifs <;> omega⟩
  invFun p := ⟨if p.val = 0 then 0 else if p.val = 2 * m then 1 else p.val + 1,
    by have := p.isLt; have := NeZero.pos m; split_ifs <;> omega⟩
  left_inv p := Fin.ext (by have := p.isLt; have := NeZero.pos m; simp only; grind)
  right_inv p := Fin.ext (by have := p.isLt; have := NeZero.pos m; simp only; grind)

omit [NeZero m] in
theorem pairSwap_val (p : Fin (2 * m + 1)) : (pairSwap m p).val =
    if p.val = 0 then 0 else if p.val % 2 = 1 then p.val + 1 else p.val - 1 := rfl

theorem cycleDown_val (p : Fin (2 * m + 1)) : (cycleDown m p).val =
    if p.val = 0 then 0 else if p.val = 1 then 2 * m else p.val - 1 := rfl

/-- The positions between the words. -/
def blockPerm : Fin 9 → Equiv.Perm (Fin (2 * m + 1)) :=
  ![1, pairSwap m, 1, Equiv.swap ⟨0, by omega⟩ ⟨1, by have := NeZero.pos m; omega⟩, cycleDown m,
    pairSwap m * cycleDown m, cycleDown m,
    Equiv.swap ⟨0, by omega⟩ ⟨1, by have := NeZero.pos m; omega⟩, 1]

theorem blocks_ne_nil (k : Fin 8) : blocks m k ≠ [] := by
  have := NeZero.pos m
  fin_cases k <;> simp [blocks, pairsWord, tripWord] <;> omega

omit [NeZero m] in
theorem injective_blockRank (k : Fin 8) : Function.Injective (blockRank m k) := by
  intro p q h
  fin_cases k <;> simp [blockRank] at h <;> exact Fin.ext (by omega)

theorem blockPerm_zero : blockPerm m 0 = 1 := rfl

/-! ### Orders in depth and positions of runs and of rows of crossings -/

section Runs

variable {n : ℕ}

theorem toPerm_ofWord_cons (l : Fin (n - 1) × Bool) (w : BraidWord n) (p : Fin n) :
    toPerm (ofWord (l :: w)) p = Equiv.swap (left l.1) (right l.1) (toPerm (ofWord w) p) := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp

theorem toPerm_ofWord_reverse (w : BraidWord n) :
    toPerm (ofWord w.reverse) = (toPerm (ofWord w))⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [List.reverse_cons, ofWord_append, map_mul, ih]
    cases b <;> simp

/-- A run of negative crossings upwards is ordered when its first strand is in front. -/
theorem frontOrdered_run : ∀ {k : ℕ} (s : ℕ) (f : Fin k → Fin (n - 1))
    (_ : ∀ i, (f i : ℕ) = s + i) (r : Fin n → ℤ)
    (_ : ∀ p q : Fin n, (p : ℕ) = s → s < (q : ℕ) → (q : ℕ) ≤ s + k → r p < r q),
    BraidWord.FrontOrdered (List.ofFn fun i => (f i, false)) r
  | 0, _, _, _, r, _ => by simp [BraidWord.FrontOrdered]
  | k + 1, s, f, hf, r, hr => by
    rw [List.ofFn_succ]
    have h0 : (f 0 : ℕ) = s := by simpa using hf 0
    refine ⟨?_, frontOrdered_run (s + 1) _ (fun i => by rw [hf, Fin.val_succ]; omega) _
      fun p q hp hq hq' => ?_⟩
    · simp only [Bool.false_eq_true, if_false]
      exact hr _ _ (by simpa [left] using h0) (by simp [right, h0]) (by simp [right, h0])
    · simp only [Function.comp_apply]
      rw [show p = right (f 0) from Fin.ext (by simp [right, h0, hp]), Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff, h0]; omega)
          (by simp [right, Fin.ext_iff, h0]; omega)]
      exact hr _ _ (by simpa [left] using h0) (by omega) (by omega)

/-- A run of positive crossings downwards is ordered when its first strand is behind. -/
theorem frontOrdered_run_down : ∀ {k : ℕ} (s : ℕ) (f : Fin k → Fin (n - 1))
    (_ : ∀ i, (f i : ℕ) + i + 1 = s + k) (r : Fin n → ℤ)
    (_ : ∀ p q : Fin n, (p : ℕ) = s + k → s ≤ (q : ℕ) → (q : ℕ) < s + k → r p < r q),
    BraidWord.FrontOrdered (List.ofFn fun i => (f i, true)) r
  | 0, _, _, _, r, _ => by simp [BraidWord.FrontOrdered]
  | k + 1, s, f, hf, r, hr => by
    rw [List.ofFn_succ]
    have h0 : (f 0 : ℕ) = s + k := by have := hf 0; simp at this; omega
    refine ⟨?_, frontOrdered_run_down s _
      (fun i => by have := hf i.succ; rw [Fin.val_succ] at this; omega) _
      fun p q hp hq hq' => ?_⟩
    · simp only [if_true]
      exact hr _ _ (by simp [right, h0, add_assoc]) (by simp [left, h0]) (by simp [left, h0])
    · simp only [Function.comp_apply]
      rw [show p = left (f 0) from Fin.ext (by simp [left, h0, hp]), Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff, h0]; omega)
          (by simp [right, Fin.ext_iff, h0]; omega)]
      exact hr _ _ (by simp [right, h0, add_assoc]) (by omega) (by omega)

/-- The permutation of a run upwards. -/
theorem toPerm_run_val (b : Bool) : ∀ {k : ℕ} (s : ℕ) (f : Fin k → Fin (n - 1))
    (_ : ∀ i, (f i : ℕ) = s + i) (p : Fin n),
    (toPerm (ofWord (List.ofFn fun i => (f i, b))) p : ℕ) =
      if (p : ℕ) = s + k then s else if s ≤ (p : ℕ) ∧ (p : ℕ) < s + k then (p : ℕ) + 1 else (p : ℕ)
  | 0, s, _, _, p => by simp only [List.ofFn_zero, ofWord_nil, map_one, Equiv.Perm.one_apply]; grind
  | k + 1, s, f, hf, p => by
    have h0 : (f 0 : ℕ) = s := by simpa using hf 0
    have ih := toPerm_run_val b (s + 1) (fun i => f i.succ)
      (fun i => by rw [hf, Fin.val_succ]; omega) p
    rw [List.ofFn_succ, toPerm_ofWord_cons, Equiv.swap_apply_def]
    simp only [left, right, Fin.ext_iff, h0, apply_ite Fin.val]
    grind

/-- Rows of crossings of disjoint pairs are ordered when each of the pairs is. -/
theorem frontOrdered_pairs (b : Bool) : ∀ (l : List (Fin (n - 1))),
    l.Pairwise (fun i j : Fin (n - 1) => (i : ℕ) + 2 ≤ j) → ∀ (r : Fin n → ℤ),
    (∀ i ∈ l, if b then r (right i) < r (left i) else r (left i) < r (right i)) →
      BraidWord.FrontOrdered (l.map fun i => (i, b)) r
  | [], _, r, _ => by simp [BraidWord.FrontOrdered]
  | i :: l, hl, r, hr => by
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hl
    refine ⟨hr i (List.mem_cons_self ..), frontOrdered_pairs b l hl _ fun j hj => ?_⟩
    have := hi j hj
    simp only [Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [left, right, Fin.ext_iff]; omega)
        (by simp [right, Fin.ext_iff]; omega),
      Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff]; omega)
        (by simp [left, right, Fin.ext_iff]; omega)]
    exact hr j (List.mem_cons_of_mem _ hj)

/-- The permutation of a row of crossings of every other pair. -/
theorem toPerm_pairs_val (b : Bool) : ∀ {k : ℕ} (s : ℕ) (f : Fin k → Fin (n - 1))
    (_ : ∀ i, (f i : ℕ) = s + 2 * i) (p : Fin n),
    (toPerm (ofWord (List.ofFn fun i => (f i, b))) p : ℕ) =
      if s ≤ (p : ℕ) ∧ (p : ℕ) < s + 2 * k then
        (if ((p : ℕ) - s) % 2 = 0 then (p : ℕ) + 1 else (p : ℕ) - 1) else (p : ℕ)
  | 0, s, _, _, p => by simp only [List.ofFn_zero, ofWord_nil, map_one, Equiv.Perm.one_apply]; grind
  | k + 1, s, f, hf, p => by
    have h0 : (f 0 : ℕ) = s := by simpa using hf 0
    have ih := toPerm_pairs_val b (s + 2) (fun i => f i.succ)
      (fun i => by rw [hf, Fin.val_succ]; omega) p
    rw [List.ofFn_succ, toPerm_ofWord_cons, Equiv.swap_apply_def]
    simp only [left, right, Fin.ext_iff, h0, apply_ite Fin.val]
    grind

end Runs

omit [NeZero m] in
theorem toPerm_pairsWord (b : Bool) : toPerm (ofWord (pairsWord m b)) = pairSwap m := by
  ext p
  have hp := p.isLt
  rw [pairsWord, toPerm_pairs_val b 1 _ (fun i => by simp only; omega), pairSwap_val]
  grind

omit [NeZero m] in
theorem toPerm_tripWord_val (b : Bool) (p : Fin (2 * m + 1)) :
    (toPerm (ofWord (tripWord m b)) p : ℕ) = if (p : ℕ) = 2 * m then 0 else (p : ℕ) + 1 := by
  have hp := p.isLt
  rw [tripWord, toPerm_run_val b 0 (fun i : Fin (2 * m) => (⟨i, by omega⟩ : Fin (2 * m + 1 - 1)))
    (fun i => (Nat.zero_add _).symm)]
  grind

omit [NeZero m] in
theorem tripWord_reverse (b : Bool) : (tripWord m b).reverse =
    List.ofFn fun i : Fin (2 * m) => (⟨2 * m - 1 - i, by omega⟩, b) := by
  refine List.ext_getElem (by simp [tripWord]) fun i h h' => ?_
  simp [tripWord, List.getElem_reverse]

/-- **The words are ordered in depth.** -/
theorem frontOrdered_blocks (k : Fin 8) :
    BraidWord.FrontOrdered (blocks m k) (blockRank m k) := by
  have hm := NeZero.pos m
  have hl : ((List.finRange m).map fun j : Fin m =>
      (⟨2 * j + 1, by omega⟩ : Fin (2 * m + 1 - 1))).Pairwise
        (fun i j : Fin (2 * m + 1 - 1) => (i : ℕ) + 2 ≤ j) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange m).imp fun {i j} hij => ?_
    simp only
    omega
  have hpair : ∀ (b : Bool) (r : Fin (2 * m + 1) → ℤ),
      (∀ i : Fin (2 * m + 1 - 1),
        if b then r (right i) < r (left i) else r (left i) < r (right i)) →
      BraidWord.FrontOrdered (pairsWord m b) r := fun b r hr => by
    have h := frontOrdered_pairs b _ hl r fun i _ => hr i
    rwa [List.map_map, ← List.ofFn_eq_map] at h
  fin_cases k <;> simp only [blocks, blockRank, Fin.reduceFinMk, Matrix.cons_val]
  · exact hpair _ _ fun i => by simp [left, right]
  · exact hpair _ _ fun i => by simp [left, right]
  · exact ⟨by simp [left, right], trivial⟩
  · exact frontOrdered_run 0 _ (fun i => (Nat.zero_add _).symm) _
      fun p q hp hq _ => by simp; omega
  · exact hpair _ _ fun i => by simp [left, right]
  · exact hpair _ _ fun i => by simp [left, right]
  · rw [tripWord_reverse]
    exact frontOrdered_run_down 0 _ (fun i => by simp only; omega) _
      fun p q hp _ hq => by simp; omega
  · exact ⟨by simp [left, right], trivial⟩

/-- **The words carry the positions along.** -/
theorem blockPerm_succ (k : Fin 8) : blockPerm m k.succ =
    (toPerm (ofWord (blocks m k)))⁻¹ * blockPerm m k.castSucc := by
  have hm := NeZero.pos m
  rw [eq_inv_mul_iff_mul_eq]
  ext p
  have hp := p.isLt
  fin_cases k <;>
    simp only [blocks, blockPerm, Fin.reduceFinMk, Fin.reduceSucc, Fin.reduceCastSucc,
      Matrix.cons_val, Equiv.Perm.mul_apply, toPerm_pairsWord, toPerm_ofWord_reverse,
      Equiv.Perm.one_apply, mul_one]
  all_goals try
    simp only [toPerm_ofWord_cons, ofWord_nil, map_one, Equiv.Perm.one_apply, left, right,
      Equiv.swap_apply_def, toPerm_tripWord_val, pairSwap_val, cycleDown_val, Fin.ext_iff,
      apply_ite Fin.val]
  all_goals try grind
  rw [← cycleDown_val, Fin.val_inj, Equiv.Perm.inv_eq_iff_eq, Fin.ext_iff, toPerm_tripWord_val,
    cycleDown_val]
  simp only [apply_ite Fin.val]
  grind

/-! ### The product -/

theorem ofWord_ofFn {n k : ℕ} (f : Fin k → Fin (n - 1)) (b : Bool) :
    ofWord (List.ofFn fun i => (f i, b)) =
      levelProd n (List.ofFn fun i => ((f i : ℕ), b)) := by
  simp only [ofWord, levelProd, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  cases b <;> simp [natGen_val]

theorem prod_sq_of_commute {G ι : Type*} [Group G] (f : ι → G) : ∀ l : List ι,
    (∀ i ∈ l, ∀ j ∈ l, Commute (f i) (f j)) →
      (l.map f).prod * (l.map f).prod = (l.map fun i => f i * f i).prod
  | [], _ => by simp
  | i :: l, h => by
    have hc : Commute (f i) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact h i (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.prod_cons]
    rw [← prod_sq_of_commute f l fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)]
    rw [mul_assoc, ← mul_assoc (l.map f).prod, ← hc.eq]
    simp [mul_assoc]

/-- A run of inverse generators carries each generator inside it to the next one. -/
theorem upRun_conj_natGen {n s : ℕ} : ∀ {k i : ℕ}, s + k < n → s ≤ i → i + 1 < s + k →
    levelProd n (upRun s k false) * natGen n i * (levelProd n (upRun s k false))⁻¹ =
      natGen n (i + 1)
  | 0, i, _, h1, h2 => by omega
  | k + 1, i, hn, h1, h2 => by
    have he : levelProd n (upRun s (k + 1) false) =
        levelProd n (upRun s k false) * (natGen n (s + k))⁻¹ := by
      simp [upRun, List.range_succ]
    set U := levelProd n (upRun s k false) with hU
    rw [he]
    rcases Nat.lt_or_ge (i + 1) (s + k) with h | h
    · have hc : Commute (natGen n (s + k)) (natGen n i) := commute_natGen (by omega)
      calc U * (natGen n (s + k))⁻¹ * natGen n i * (U * (natGen n (s + k))⁻¹)⁻¹
          = U * ((natGen n (s + k))⁻¹ * natGen n i * natGen n (s + k)) * U⁻¹ := by group
        _ = U * natGen n i * U⁻¹ := by rw [mul_assoc _ (natGen n i), ← hc.eq, inv_mul_cancel_left]
        _ = _ := upRun_conj_natGen (by omega) h1 h
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain rfl : i = s + k := by omega
      have he' : U = levelProd n (upRun s k false) * (natGen n (s + k))⁻¹ := by
        simp [hU, upRun, List.range_succ]
      set V := levelProd n (upRun s k false) with hV
      have hcV : Commute (natGen n (s + k + 1)) V := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        simp only [upRun, List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        simpa using (commute_natGen (i := s + k + 1) (j := s + j) (by omega)).inv_right
      have hb := natGen_braid (n := n) (i := s + k) (by omega)
      set a := natGen n (s + k)
      set c := natGen n (s + k + 1)
      rw [he', ← add_assoc]
      calc V * a⁻¹ * c⁻¹ * a * (V * a⁻¹ * c⁻¹)⁻¹ = V * a⁻¹ * c⁻¹ * (a * c * a) * V⁻¹ := by group
        _ = V * c * V⁻¹ := by rw [hb]; group
        _ = c := by rw [← hcV.eq, mul_inv_cancel_right]

/-- **The product of the words is the braid of the necklace.** -/
theorem ofWord_blocks :
    ofWord (List.ofFn (blocks m)).flatten = necklaceBraid m (-1) (-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  set n := 2 * (k + 1) + 1
  let P : List ℕ := (List.range (k + 1)).map fun j => 2 * j + 1
  have hP : ∀ b, ofWord (pairsWord (k + 1) b) =
      levelProd n (P.map fun i => (i, b)) := fun b => by
    rw [pairsWord, ofWord_ofFn]
    congr 1
    refine List.ext_getElem (by simp [P]) fun i h h' => ?_
    simp only [P, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hcomm : ∀ i ∈ P, ∀ j ∈ P, Commute (natGen n i) (natGen n j) := fun i hi j hj => by
    simp only [P, List.mem_map] at hi hj
    obtain ⟨a, -, rfl⟩ := hi
    obtain ⟨b, -, rfl⟩ := hj
    rcases eq_or_ne a b with rfl | h
    · exact Commute.refl _
    · exact commute_natGen (by omega)
  have hcomm' : ∀ i ∈ P, ∀ j ∈ P, Commute (natGen n i)⁻¹ (natGen n j)⁻¹ :=
    fun i hi j hj => (hcomm i hi j hj).inv_inv
  set U := levelProd n (upRun 1 (2 * k + 1) false) with hU
  set g := natGen n 0 with hg
  have htrip : ofWord (tripWord (k + 1) false) = g⁻¹ * U := by
    rw [tripWord, ofWord_ofFn, hU,
      show g⁻¹ = levelProd n [(0, false)] by simp [hg], ← levelProd_append]
    congr 1
    refine List.ext_getElem (by simp only [List.length_append, List.length_cons, List.length_nil,
      upRun, List.length_map, List.length_range, List.length_ofFn]; omega) fun i h h' => ?_
    rcases i with _ | i <;>
      simp only [List.getElem_ofFn, List.singleton_append, List.getElem_cons_zero,
        List.getElem_cons_succ, upRun, List.getElem_map, List.getElem_range, Prod.mk.injEq,
        and_true]
    omega
  have htrip' : ofWord (tripWord (k + 1) true).reverse = U⁻¹ * g := by
    rw [tripWord_reverse, ofWord_ofFn, hU, levelProd_upRun, inv_inv, Bool.not_false,
      show g = levelProd n [(0, true)] by simp [hg], ← levelProd_append]
    congr 1
    refine List.ext_getElem (by simp only [List.length_append, List.length_cons, List.length_nil,
      downRun, List.length_map, List.length_range, List.length_ofFn]; omega) fun i h h' => ?_
    simp only [List.getElem_append, downRun, List.length_map, List.length_range,
      List.getElem_ofFn, List.getElem_map, List.getElem_range, List.getElem_singleton]
    simp only [List.length_ofFn] at h
    split_ifs <;> simp <;> omega
  have h0 : ∀ b, ofWord ([(⟨0, by omega⟩, b)] : BraidWord n) = cond b g g⁻¹ := fun b => by
    cases b <;> simp [hg, natGen_of_lt (n := n) (i := 0) (by omega)]
  have hband : U * (natGen n (2 * k + 1)) * U⁻¹ = natBand n 1 (2 * (k + 1)) := by
    have he : upRun 1 (2 * k + 1) false = upRun 1 (2 * k) false ++ [(1 + 2 * k, false)] := by
      simp [upRun, List.range_succ]
    rw [show 2 * (k + 1) = 1 + 1 + 2 * k by omega,
      natBand_eq_levelProd' (n := n) (s := 1) (k := 2 * k) (by omega), hU, he,
      levelProd_append, levelProd_upRun _ 1 (2 * k) false, Bool.not_false, add_comm (2 * k) 1]
    simp [mul_assoc]
  have hA : ∀ j < k, U * (natGen n (2 * j + 1)) * U⁻¹ = natGen n (2 * j + 2) := fun j hj =>
    upRun_conj_natGen (by omega) (by omega) (by omega)
  have hsq : U * (P.map fun i => natGen n i * natGen n i).prod * U⁻¹ =
      ((List.range k).map fun j => natGen n (2 * j + 2) * natGen n (2 * j + 2)).prod *
        (natBand n 1 (2 * (k + 1)) * natBand n 1 (2 * (k + 1))) := by
    rw [← MulAut.conj_apply, map_list_prod]
    simp only [P, List.range_succ, List.map_append, List.prod_append, List.map_map,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Function.comp_def,
      map_mul, MulAut.conj_apply, hband]
    congr 2
    exact List.map_congr_left fun j hj => by rw [hA j (List.mem_range.1 hj)]
  have hgA : Commute (g * g)
      ((List.range k).map fun j => natGen n (2 * j + 2) * natGen n (2 * j + 2)).prod := by
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have h := commute_natGen (n := n) (i := 0) (j := 2 * j + 2) (by omega)
    exact (h.mul_right h).mul_left (h.mul_right h)
  simp only [List.ofFn_succ, List.ofFn_zero, blocks, List.flatten_cons, List.flatten_nil,
    List.append_nil, ofWord_append, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    Matrix.cons_val, hP, htrip, htrip', h0, cond_true, cond_false]
  simp only [levelProd, List.map_map, Function.comp_def, if_true, Bool.false_eq_true, if_false]
  rw [← mul_assoc, prod_sq_of_commute _ _ hcomm']
  set A := ((List.range k).map fun j => natGen n (2 * j + 2) * natGen n (2 * j + 2)).prod
  set B := natBand n 1 (2 * (k + 1))
  set S := (P.map fun i => natGen n i).prod
  have hS : S * S = (P.map fun i => natGen n i * natGen n i).prod := prod_sq_of_commute _ _ hcomm
  calc _ = (P.map fun i => (natGen n i)⁻¹ * (natGen n i)⁻¹).prod *
        ((g * g)⁻¹ * (U * (S * S) * U⁻¹) * (g * g)) := by group
    _ = (P.map fun i => (natGen n i)⁻¹ * (natGen n i)⁻¹).prod *
        (A * ((g * g)⁻¹ * (B * B) * (g * g))) := by
      rw [hS, hsq, ← mul_assoc (g * g)⁻¹, (hgA.inv_left).eq]
      group
    _ = _ := by
      have hneg : ∀ x : BraidGroup n, x ^ (2 * (-1 : ℤ)) = x⁻¹ * x⁻¹ ∧
          x ^ (-(2 * (-1 : ℤ))) = x * x := fun x =>
        ⟨by rw [show (2 * (-1 : ℤ)) = -1 + -1 by norm_num, zpow_add, zpow_neg_one],
        by rw [show (-(2 * (-1 : ℤ))) = 1 + 1 by norm_num, zpow_add, zpow_one]⟩
      simp only [necklaceBraid, (hneg _).1, (hneg _).2, Nat.add_sub_cancel, natBand_succ_self,
        P, List.map_map, Function.comp_def, hg, A, B, n]
      group

end Canon.TorusNecklace

end
