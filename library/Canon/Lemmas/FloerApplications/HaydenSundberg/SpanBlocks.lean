/-
Cells compared by boxes of natural numbers.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.EdgeBlocks

/-!
# Boxes of cells in natural numbers

The corners of a cell are moved up by a large number and cut off at zero; this keeps the order, so
disjoint boxes of the moved corners still separate cells.  The boxes are worked out once, four
consecutive cells make a block, and in one list the two cells of a pair are taken in the order of
the list.

## Main results

* `FarFloer.HaydenSundberg.withSpanBlocks_eq`.
* `FarFloer.HaydenSundberg.hullsApartB_of_crossSpansB`.
* `FarFloer.HaydenSundberg.cyclicApartB_of_cyclicSpansB`.
-/

open Knot.PolygonChain (Point NatPoint dot andCase orCase)

noncomputable section

namespace FarFloer.HaydenSundberg

/-- A coordinate moved up and cut off at zero. -/
def raisedNat (x : ℤ) : ℕ :=
  Int.rec (fun n => Nat.add n 1152921504606846976)
    (fun n => Nat.sub 1152921504606846976 (Nat.succ n)) x

/-- A point moved up. -/
def raisedPoint (P : Point) : NatPoint :=
  (raisedNat P.1, raisedNat P.2.1, raisedNat P.2.2)

/-- The box that grows to hold the raised points of a list. -/
def grownSpan : List Point → NatPoint × NatPoint → NatPoint × NatPoint
  | [], b => b
  | P :: L, b => grownSpan L (lowerPoint b.1 (raisedPoint P), upperPoint b.2 (raisedPoint P))

/-- The box of the raised points of a cell. -/
def raisedSpan (C : List Point) : NatPoint × NatPoint :=
  grownSpan C (raisedPoint (C.headD (0, 0, 0)), raisedPoint (C.headD (0, 0, 0)))

/-- `k` of `grownSpan L ((a, b, c), (a', b', c'))`, every coordinate being worked out before. -/
def withGrownSpan (L : List Point) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (NatPoint × NatPoint → Bool) → Bool :=
  List.rec (fun a b c a' b' c' k => k ((a, b, c), (a', b', c')))
    (fun P _ r a b c a' b' c' k =>
      withNat (raisedNat P.1) fun x => withNat (raisedNat P.2.1) fun y =>
      withNat (raisedNat P.2.2) fun z =>
      withNat (lowerNat a x) fun a => withNat (lowerNat b y) fun b =>
      withNat (lowerNat c z) fun c =>
      withNat (upperNat a' x) fun a' => withNat (upperNat b' y) fun b' =>
      withNat (upperNat c' z) fun c' => r a b c a' b' c' k) L

/-- A cell with its number and its box. -/
abbrev SpanCell : Type := ℕ × (NatPoint × NatPoint) × List Point

/-- The cells with their numbers from `j` on and their boxes. -/
def spanCells : ℕ → List (List Point) → List SpanCell
  | _, [] => []
  | j, C :: l => (j, raisedSpan C, C) :: spanCells (j + 1) l

/-- The box round some cells. -/
def cellsSpan : List SpanCell → NatPoint × NatPoint
  | [] => ((0, 0, 0), (0, 0, 0))
  | [x] => x.2.1
  | x :: l => (lowerPoint x.2.1.1 (cellsSpan l).1, upperPoint x.2.1.2 (cellsSpan l).2)

/-- The cells in blocks of four with their boxes; `fuel` bounds the number of blocks. -/
def spanBlocksFrom : ℕ → List SpanCell → List ((NatPoint × NatPoint) × List SpanCell)
  | 0, l => [(cellsSpan l, l)]
  | fuel + 1, l =>
    bif Nat.ble l.length 4 then [(cellsSpan l, l)]
    else (cellsSpan (l.take 4), l.take 4) :: spanBlocksFrom fuel (l.drop 4)

/-- The cells with their boxes, in blocks. -/
def spanBlocks (a : List (List Point)) : List ((NatPoint × NatPoint) × List SpanCell) :=
  spanBlocksFrom a.length (spanCells 0 a)

/-- `k` of the box, which is worked out before. -/
def withSpan (b : NatPoint × NatPoint) (k : NatPoint × NatPoint → Bool) : Bool :=
  withNat b.1.1 fun x => withNat b.1.2.1 fun y => withNat b.1.2.2 fun z =>
  withNat b.2.1 fun x' => withNat b.2.2.1 fun y' => withNat b.2.2.2 fun z' =>
    k ((x, y, z), (x', y', z'))

/-- `k` of the cells with their numbers from `j` on and their boxes, worked out before. -/
def withSpanCells (a : List (List Point)) : ℕ → (List SpanCell → Bool) → Bool :=
  List.rec (fun _ k => k []) (fun C _ r j k =>
    withNat (raisedNat (C.headD (0, 0, 0)).1) fun x =>
    withNat (raisedNat (C.headD (0, 0, 0)).2.1) fun y =>
    withNat (raisedNat (C.headD (0, 0, 0)).2.2) fun z =>
    withGrownSpan C x y z x y z fun b => r (j + 1) fun m => k ((j, b, C) :: m)) a

/-- `k` of the blocks, their boxes being worked out before. -/
def withSpanBlocks (a : List (List Point))
    (k : List ((NatPoint × NatPoint) × List SpanCell) → Bool) : Bool :=
  withSpanCells a 0 fun x =>
    withList (fun B k => withSpan B.1 fun b => k (b, B.2)) (spanBlocksFrom a.length x) k

/-- The cells are apart by their boxes or by one of the functionals. -/
def spanPairB (ws : List Point) (x y : SpanCell) : Bool :=
  orCase (spansApartB x.2.1 y.2.1) (hullsApartB ws x.2.2 y.2.2)

/-- The test holds for the pairs of cells of two blocks, unless their boxes are disjoint. -/
def spanBlockPairB (r : SpanCell → SpanCell → Bool)
    (A B : (NatPoint × NatPoint) × List SpanCell) : Bool :=
  orCase (spansApartB A.1 B.1) (A.2.all fun x =>
    orCase (spansApartB x.2.1 B.1) (B.2.all fun y => r x y))

/-- Two cells of a cyclic list of length `n` are neighbours or apart. -/
def cyclicPairB (ws : List Point) (n : ℕ) (x y : SpanCell) : Bool :=
  orCase (skipInCycle n x.1 y.1) (spanPairB ws x y)

/-- Cells of a cyclic list of length `n` that are no neighbours are apart. -/
def cyclicSpansB (ws : List Point) (n : ℕ) (A : List ((NatPoint × NatPoint) × List SpanCell)) :
    Bool :=
  andCase (A.all fun B => pairsB (cyclicPairB ws n) B.2)
    (pairsB (spanBlockPairB (cyclicPairB ws n)) A)

/-- The cells of two lists are apart. -/
def crossSpansB (ws : List Point) (A B : List ((NatPoint × NatPoint) × List SpanCell)) : Bool :=
  A.all fun X => B.all fun Y => spanBlockPairB (spanPairB ws) X Y

theorem withGrownSpan_eq : ∀ (L : List Point) (a b c a' b' c' : ℕ)
    (k : NatPoint × NatPoint → Bool),
    withGrownSpan L a b c a' b' c' k = k (grownSpan L ((a, b, c), (a', b', c')))
  | [], _, _, _, _, _, _, _ => rfl
  | P :: L, a, b, c, a', b', c', k => by
    have h := withGrownSpan_eq L (lowerNat a (raisedNat P.1)) (lowerNat b (raisedNat P.2.1))
      (lowerNat c (raisedNat P.2.2)) (upperNat a' (raisedNat P.1)) (upperNat b' (raisedNat P.2.1))
      (upperNat c' (raisedNat P.2.2)) k
    simp only [withGrownSpan, withNat_eq] at h ⊢
    exact h

theorem withSpan_eq (b : NatPoint × NatPoint) (k : NatPoint × NatPoint → Bool) :
    withSpan b k = k b := by
  simp [withSpan, withNat_eq]

theorem withSpanCells_eq : ∀ (a : List (List Point)) (j : ℕ) (k : List SpanCell → Bool),
    withSpanCells a j k = k (spanCells j a)
  | [], _, _ => rfl
  | C :: a, j, k => by
    have h := withSpanCells_eq a (j + 1) fun m => k ((j, raisedSpan C, C) :: m)
    simp only [withSpanCells, withNat_eq, withGrownSpan_eq] at h ⊢
    exact h

/-- **Working out the boxes changes nothing.** -/
theorem withSpanBlocks_eq (a : List (List Point))
    (k : List ((NatPoint × NatPoint) × List SpanCell) → Bool) :
    withSpanBlocks a k = k (spanBlocks a) := by
  rw [withSpanBlocks, withSpanCells_eq]
  exact withList_eq (f := fun (B : (NatPoint × NatPoint) × List SpanCell) k =>
    withSpan B.1 fun b => k (b, B.2)) (fun B k => withSpan_eq _ _) _ _

theorem spanHolds_grownSpan : ∀ (L : List Point) (b : NatPoint × NatPoint) (R : NatPoint),
    SpanHolds b R ∨ (∃ P ∈ L, R = raisedPoint P) → SpanHolds (grownSpan L b) R
  | [], _, _, h => by simpa [grownSpan] using h
  | P :: L, b, R, h => by
    refine spanHolds_grownSpan L _ R ?_
    rcases h with h | ⟨Q, hQ, rfl⟩
    · left
      simp only [SpanHolds, lowerPoint, upperPoint, lowerNat_eq_min, upperNat_eq_max] at h ⊢
      omega
    · rcases List.mem_cons.1 hQ with rfl | hQ
      · left
        simp only [SpanHolds, lowerPoint, upperPoint, lowerNat_eq_min, upperNat_eq_max]
        omega
      · exact Or.inr ⟨Q, hQ, rfl⟩

/-- The box round some cells holds their points. -/
theorem spanHolds_cellsSpan : ∀ {l : List SpanCell}, ∀ x ∈ l, ∀ {R : NatPoint},
    SpanHolds x.2.1 R → SpanHolds (cellsSpan l) R
  | [], x, hx, _, _ => by simp at hx
  | [y], x, hx, R, h => by
    obtain rfl := List.mem_singleton.1 hx
    simpa [cellsSpan] using h
  | y :: z :: l, x, hx, R, h => by
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [cellsSpan, SpanHolds, lowerPoint, upperPoint, lowerNat_eq_min, upperNat_eq_max]
        at h ⊢
      omega
    · have h := spanHolds_cellsSpan (l := z :: l) x hx h
      simp only [SpanHolds] at h
      simp only [cellsSpan, SpanHolds, lowerPoint, upperPoint, lowerNat_eq_min, upperNat_eq_max]
      omega

/-- The blocks are the list cut up, each with its box. -/
theorem spanBlocksFrom_spec : ∀ (fuel : ℕ) (l : List SpanCell),
    (spanBlocksFrom fuel l).flatMap Prod.snd = l ∧
      ∀ B ∈ spanBlocksFrom fuel l, B.1 = cellsSpan B.2
  | 0, l => by simp [spanBlocksFrom]
  | fuel + 1, l => by
    simp only [spanBlocksFrom]
    cases Nat.ble l.length 4
    · obtain ⟨h₁, h₂⟩ := spanBlocksFrom_spec fuel (l.drop 4)
      simp only [cond_false, List.flatMap_cons, h₁, List.take_append_drop, List.mem_cons,
        forall_eq_or_imp, true_and]
      exact h₂
    · simp

/-- Cells whose raised points lie in disjoint boxes are apart by a coordinate. -/
theorem hullsApartB_of_spansApartB {ws : List Point} (hx : (1, 0, 0) ∈ ws)
    (hy : (0, 1, 0) ∈ ws) (hz : (0, 0, 1) ∈ ws) {b c : NatPoint × NatPoint} {C D : List Point}
    (hb : ∀ P ∈ C, SpanHolds b (raisedPoint P)) (hc : ∀ P ∈ D, SpanHolds c (raisedPoint P))
    (hC : C ≠ []) (hD : D ≠ []) (h : spansApartB b c = true) : hullsApartB ws C D = true := by
  have hmono : ∀ {x y : ℤ}, raisedNat x < raisedNat y → x < y := fun {x y} h => by
    rcases x with m | m <;> rcases y with n | n <;>
      simp only [raisedNat, Nat.add_eq, Nat.sub_eq, Nat.succ_eq_add_one] at h <;>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega
  simp only [spansApartB_eq, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with h | h | h | h | h | h
  on_goal 1 => refine hullsApartB_of_dot_lt hx hC hD (Or.inl fun R hR S hS => ?_)
  on_goal 2 => refine hullsApartB_of_dot_lt hx hC hD (Or.inr fun R hR S hS => ?_)
  on_goal 3 => refine hullsApartB_of_dot_lt hy hC hD (Or.inl fun R hR S hS => ?_)
  on_goal 4 => refine hullsApartB_of_dot_lt hy hC hD (Or.inr fun R hR S hS => ?_)
  on_goal 5 => refine hullsApartB_of_dot_lt hz hC hD (Or.inl fun R hR S hS => ?_)
  on_goal 6 => refine hullsApartB_of_dot_lt hz hC hD (Or.inr fun R hR S hS => ?_)
  all_goals
    have h₁ := hb R hR
    have h₂ := hc S hS
    simp only [SpanHolds, raisedPoint] at h₁ h₂
    simp only [dot, one_mul, zero_mul, add_zero, zero_add]
    exact hmono (by omega)

/-- The box of a cell holds it and the cells are numbered in order. -/
theorem spanCells_spec : ∀ (j : ℕ) (a : List (List Point)),
    (∀ x ∈ spanCells j a, j ≤ x.1 ∧ (∀ P ∈ x.2.2, SpanHolds x.2.1 (raisedPoint P)) ∧
      x.2.2 ∈ a) ∧
    (∀ i (hi : i < a.length), (j + i, raisedSpan a[i], a[i]) ∈ spanCells j a) ∧
    (spanCells j a).Pairwise fun x y => x.1 < y.1
  | _, [] => by simp [spanCells]
  | j, C :: a => by
    obtain ⟨h₁, h₂, h₃⟩ := spanCells_spec (j + 1) a
    refine ⟨fun x hx => ?_, fun i hi => ?_, List.pairwise_cons.2 ⟨fun y hy => (h₁ y hy).1, h₃⟩⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨le_rfl, fun P hP => spanHolds_grownSpan _ _ _ (Or.inr ⟨P, hP, rfl⟩),
          List.mem_cons_self⟩
      · exact ⟨(j.le_succ).trans (h₁ x hx).1, (h₁ x hx).2.1, List.mem_cons_of_mem _ (h₁ x hx).2.2⟩
    · rcases i with - | i
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h₂ i (by simpa using hi)

/-- `S` lists the cells `a` by their numbers, each with a box that holds its raised points. -/
def SpansCells (S : List SpanCell) (a : List (List Point)) : Prop :=
  (∀ x ∈ S, (∀ P ∈ x.2.2, SpanHolds x.2.1 (raisedPoint P)) ∧ x.2.2 ∈ a) ∧
    (∀ i (hi : i < a.length), ∃ b, (i, b, a[i]) ∈ S) ∧ S.Pairwise fun x y => x.1 < y.1

theorem spansCells_spanCells (a : List (List Point)) : SpansCells (spanCells 0 a) a := by
  obtain ⟨h₁, h₂, h₃⟩ := spanCells_spec 0 a
  exact ⟨fun x hx => (h₁ x hx).2, fun i hi => ⟨_, by simpa using h₂ i hi⟩, h₃⟩

/-- What `pairsB` shows of a list, as a relation between every entry and each later one. -/
theorem pairwise_of_pairsB {α : Type*} {r : α → α → Bool} : ∀ {l : List α}, pairsB r l = true →
    l.Pairwise fun x y => r x y = true
  | [], _ => List.Pairwise.nil
  | c :: l, h => by
    simp only [pairsB, Knot.PolygonChain.andCase_eq, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, pairwise_of_pairsB h.2⟩

section

variable {ws : List Point} {a b : List (List Point)} {S T : List SpanCell} {n m : ℕ}

/-- What a pair of blocks that passes says of two of their cells. -/
theorem apart_or_of_spanBlockPairB (hx : (1, 0, 0) ∈ ws) (hy : (0, 1, 0) ∈ ws)
    (hz : (0, 0, 1) ∈ ws) (hS : SpansCells S a) (hT : SpansCells T b) (ha : ∀ C ∈ a, C ≠ [])
    (hb : ∀ C ∈ b, C ≠ [])
    {r : SpanCell → SpanCell → Bool} {X Y : (NatPoint × NatPoint) × List SpanCell}
    (hX : X ∈ spanBlocksFrom n S) (hY : Y ∈ spanBlocksFrom m T) (h : spanBlockPairB r X Y = true)
    {x y : SpanCell}
    (hxX : x ∈ X.2) (hyY : y ∈ Y.2) : hullsApartB ws x.2.2 y.2.2 = true ∨ r x y = true := by
  obtain ⟨eA, bA⟩ := spanBlocksFrom_spec n S
  obtain ⟨eB, bB⟩ := spanBlocksFrom_spec m T
  have hxc := hS.1 x (eA ▸ List.mem_flatMap.2 ⟨X, hX, hxX⟩)
  have hyc := hT.1 y (eB ▸ List.mem_flatMap.2 ⟨Y, hY, hyY⟩)
  have hY' : ∀ P ∈ y.2.2, SpanHolds Y.1 (raisedPoint P) := fun P hP =>
    bB Y hY ▸ spanHolds_cellsSpan y hyY (hyc.1 P hP)
  simp only [spanBlockPairB, Knot.PolygonChain.orCase_eq, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · exact Or.inl (hullsApartB_of_spansApartB hx hy hz
      (fun P hP => bA X hX ▸ spanHolds_cellsSpan x hxX (hxc.1 P hP)) hY'
      (ha _ hxc.2) (hb _ hyc.2) h)
  · rcases h x hxX with h | h
    · exact Or.inl (hullsApartB_of_spansApartB hx hy hz hxc.1 hY' (ha _ hxc.2)
        (hb _ hyc.2) h)
    · exact Or.inr (h y hyY)

/-- **Cells of two numbered lists that pass are apart.** -/
theorem hullsApartB_of_crossSpansB_of_spans (hx : (1, 0, 0) ∈ ws) (hy : (0, 1, 0) ∈ ws)
    (hz : (0, 0, 1) ∈ ws) (hS : SpansCells S a) (hT : SpansCells T b) (ha : ∀ C ∈ a, C ≠ [])
    (hb : ∀ C ∈ b, C ≠ [])
    (h : crossSpansB ws (spanBlocksFrom n S) (spanBlocksFrom m T) = true) :
    ∀ C ∈ a, ∀ D ∈ b, hullsApartB ws C D = true := by
  intro C hC D hD
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hD
  obtain ⟨c, hc⟩ := hS.2.1 i hi
  obtain ⟨d, hd⟩ := hT.2.1 j hj
  have hxm := hc
  have hym := hd
  rw [← (spanBlocksFrom_spec n S).1, List.mem_flatMap] at hxm
  rw [← (spanBlocksFrom_spec m T).1, List.mem_flatMap] at hym
  obtain ⟨X, hX, hxX⟩ := hxm
  obtain ⟨Y, hY, hyY⟩ := hym
  simp only [crossSpansB, List.all_eq_true] at h
  rcases apart_or_of_spanBlockPairB hx hy hz hS hT ha hb hX hY (h X hX Y hY) hxX hyY with h | h
  · exact h
  · simp only [spanPairB, Knot.PolygonChain.orCase_eq, Bool.or_eq_true] at h
    exact h.elim (hullsApartB_of_spansApartB hx hy hz (hS.1 _ hc).1 (hT.1 _ hd).1 (ha _ hC)
      (hb _ hD)) id

/-- **A numbered cyclic list that passes is apart.** -/
theorem cyclicApartB_of_cyclicSpansB_of_spans (hx : (1, 0, 0) ∈ ws) (hy : (0, 1, 0) ∈ ws)
    (hz : (0, 0, 1) ∈ ws) (hS : SpansCells S a) (ha : ∀ C ∈ a, C ≠ [])
    (h : cyclicSpansB ws a.length (spanBlocksFrom n S) = true) : cyclicApartB ws a = true := by
  simp only [cyclicSpansB, Knot.PolygonChain.andCase_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨flat, -⟩ := spanBlocksFrom_spec n S
  obtain ⟨held, getElem, ordered⟩ := id hS
  have order : (spanBlocksFrom n S).Pairwise fun X Y => ∀ x ∈ X.2, ∀ y ∈ Y.2, x.1 < y.1 :=
    (List.pairwise_flatMap.1 (flat.symm ▸ ordered :
      ((spanBlocksFrom n S).flatMap Prod.snd).Pairwise fun x y => x.1 < y.1)).2
  have inner : ∀ X ∈ spanBlocksFrom n S, X.2.Pairwise fun x y => x.1 < y.1 :=
    (List.pairwise_flatMap.1 (flat.symm ▸ ordered :
      ((spanBlocksFrom n S).flatMap Prod.snd).Pairwise fun x y => x.1 < y.1)).1
  have key : ∀ x ∈ S, ∀ y ∈ S, x.1 < y.1 →
      hullsApartB ws x.2.2 y.2.2 = true ∨ cyclicPairB ws a.length x y = true := by
    intro x hxm y hym hlt
    have hxm' := hxm
    have hym' := hym
    rw [← flat, List.mem_flatMap] at hxm' hym'
    obtain ⟨X, hX, hxX⟩ := hxm'
    obtain ⟨Y, hY, hyY⟩ := hym'
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hX
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hY
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have := List.pairwise_iff_getElem.1 (pairwise_of_pairsB h.2) p q hp hq hpq
      exact apart_or_of_spanBlockPairB hx hy hz hS hS ha ha hX hY this hxX hyY
    · obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hxX
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hyY
      have huv : u < v := by
        rcases lt_trichotomy u v with e | rfl | e
        · exact e
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (Nat.lt_asymm (List.pairwise_iff_getElem.1 (inner _ hX) v u hv hu e))
      exact Or.inr (List.pairwise_iff_getElem.1 (pairwise_of_pairsB (h.1 _ hX)) u v hu hv huv)
    · exact absurd hlt (Nat.lt_asymm
        (List.pairwise_iff_getElem.1 order q p hq hp hqp y hyY x hxX))
  refine cyclicApartB_of_getElem fun i j hij hj hne => ?_
  have hi : i < a.length := by omega
  obtain ⟨c, hc⟩ := getElem i hi
  obtain ⟨d, hd⟩ := getElem j hj
  rcases key _ hc _ hd (show i < j by omega) with e | e
  · exact e
  · simp only [cyclicPairB, spanPairB, Knot.PolygonChain.orCase_eq, Bool.or_eq_true] at e
    rcases e with e | e | e
    · simp only [skipInCycle, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at e
      omega
    · exact hullsApartB_of_spansApartB hx hy hz (held _ hc).1 (held _ hd).1
        (ha _ (List.getElem_mem _)) (ha _ (List.getElem_mem _)) e
    · exact e

/-- **Cells of two lists that pass are apart.** -/
theorem hullsApartB_of_crossSpansB (hx : (1, 0, 0) ∈ ws) (hy : (0, 1, 0) ∈ ws)
    (hz : (0, 0, 1) ∈ ws) (ha : ∀ C ∈ a, C ≠ []) (hb : ∀ C ∈ b, C ≠ [])
    (h : crossSpansB ws (spanBlocks a) (spanBlocks b) = true) :
    ∀ C ∈ a, ∀ D ∈ b, hullsApartB ws C D = true :=
  hullsApartB_of_crossSpansB_of_spans hx hy hz (spansCells_spanCells a) (spansCells_spanCells b)
    ha hb h

/-- **A cyclic list that passes is apart.** -/
theorem cyclicApartB_of_cyclicSpansB (hx : (1, 0, 0) ∈ ws) (hy : (0, 1, 0) ∈ ws)
    (hz : (0, 0, 1) ∈ ws) (ha : ∀ C ∈ a, C ≠ [])
    (h : cyclicSpansB ws a.length (spanBlocks a) = true) : cyclicApartB ws a = true :=
  cyclicApartB_of_cyclicSpansB_of_spans hx hy hz (spansCells_spanCells a) ha h

end

end FarFloer.HaydenSundberg

end
