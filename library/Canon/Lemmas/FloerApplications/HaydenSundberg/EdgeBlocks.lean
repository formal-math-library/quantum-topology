/-
A faster check that the polygons of a state are embedded.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.HullBlocks
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Edges compared in blocks

Four consecutive edges of a state make a block with the least box that holds them.  Two blocks
with disjoint boxes need no look at their edges, nor does an edge outside the box of a block.
An edge and its successor that does not turn back by more than a right angle are separated by the
direction of the successor, so few pairs are left for the general test.  Two edges are compared in
one order only, and no edge with itself: that the edges meet in common ends alone is symmetric.

## Main results

* `FarFloer.HaydenSundberg.validBlocksB`: a state is checked to be embedded, in blocks.
* `FarFloer.HaydenSundberg.embedded_of_validBlocksB`.
-/

open Knot.PolygonChain (Point NatPoint dot diff vecProd beside ltB Apart SeparatedBy allEdges
  candidates fromNat fromNatState toNatPoint natEdges apartB apart_of_apartB sameCoords
  andCase orCase point point_injective polyLink exists_of_mem_edges eq_base_or_endpoint_of_apart)
open PolyLink (segment_subset_triangle)

namespace FarFloer.HaydenSundberg

/-- The smaller of two numbers, for the kernel. -/
def lowerNat (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

/-- The larger of two numbers, for the kernel. -/
def upperNat (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- The least point of a box that holds two points. -/
def lowerPoint (P Q : NatPoint) : NatPoint :=
  (lowerNat P.1 Q.1, lowerNat P.2.1 Q.2.1, lowerNat P.2.2 Q.2.2)

/-- The greatest point of a box that holds two points. -/
def upperPoint (P Q : NatPoint) : NatPoint :=
  (upperNat P.1 Q.1, upperNat P.2.1 Q.2.1, upperNat P.2.2 Q.2.2)

/-- The least and greatest points of the box round a list of edges. -/
def edgeSpan : List (NatPoint × NatPoint) → NatPoint × NatPoint
  | [] => ((0, 0, 0), (0, 0, 0))
  | [e] => (lowerPoint e.1 e.2, upperPoint e.1 e.2)
  | e :: l =>
    (lowerPoint (lowerPoint e.1 e.2) (edgeSpan l).1, upperPoint (upperPoint e.1 e.2) (edgeSpan l).2)

/-- Two boxes are disjoint, unfolded at once for the kernel. -/
def spansApartB (b c : NatPoint × NatPoint) : Bool :=
  Bool.casesOn (Nat.blt b.2.1 c.1.1) (Bool.casesOn (Nat.blt c.2.1 b.1.1)
    (Bool.casesOn (Nat.blt b.2.2.1 c.1.2.1) (Bool.casesOn (Nat.blt c.2.2.1 b.1.2.1)
      (Bool.casesOn (Nat.blt b.2.2.2 c.1.2.2) (Nat.blt c.2.2.2 b.1.2.2) true) true) true) true)
    true

/-- The edges in blocks of four with their boxes; `fuel` bounds the number of blocks. -/
def edgeBlocks : ℕ → List (NatPoint × NatPoint) →
    List ((NatPoint × NatPoint) × List (NatPoint × NatPoint))
  | 0, l => [(edgeSpan l, l)]
  | fuel + 1, l =>
    bif (l.drop 4).isEmpty then [(edgeSpan l, l)]
    else (edgeSpan (l.take 4), l.take 4) :: edgeBlocks fuel (l.drop 4)

/-- The product of the steps `a` to `b` and `b` to `c` in one coordinate, its positive part. -/
def stepPlus (a b c : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.sub b a) (Nat.sub c b)) (Nat.mul (Nat.sub a b) (Nat.sub b c))

/-- Its negative part. -/
def stepMinus (a b c : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.sub b a) (Nat.sub b c)) (Nat.mul (Nat.sub a b) (Nat.sub c b))

/-- The path from `P` by `Q` to `R` does not turn back by more than a right angle. -/
def stepForwardB (P Q R : NatPoint) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (stepMinus P.1 Q.1 R.1) (stepMinus P.2.1 Q.2.1 R.2.1))
      (stepMinus P.2.2 Q.2.2 R.2.2))
    (Nat.add (Nat.add (stepPlus P.1 Q.1 R.1) (stepPlus P.2.1 Q.2.1 R.2.1))
      (stepPlus P.2.2 Q.2.2 R.2.2))

/-- The two points are equal. -/
def samePlaceB (P Q : NatPoint) : Bool := sameCoords P.1 P.2.1 P.2.2 Q.1 Q.2.1 Q.2.2

/-- One edge follows the other without turning back. -/
def joinedB (e f : NatPoint × NatPoint) : Bool :=
  orCase (andCase (samePlaceB f.1 e.2) (andCase (stepForwardB e.1 e.2 f.2) (!samePlaceB e.2 f.2)))
    (andCase (samePlaceB f.2 e.1) (andCase (stepForwardB f.1 e.1 e.2) (!samePlaceB f.1 e.1)))

/-- A plane across one of the segments `AB`, `PQ` of a common plane leaves them on two sides;
these are two of the directions of `candidates`. -/
def normalApartB (A B P Q : Point) : Bool :=
  let a := diff B A
  let d := diff Q P
  let w := vecProd (vecProd a d) d
  let v := vecProd (vecProd a (diff P A)) a
  orCase (beside (dot w A) (dot w B) (dot w B) (dot w P) (dot w Q))
    (beside (dot v A) (dot v B) (dot v B) (dot v P) (dot v Q))

/-- The edge `f` is apart from the edge `e`: the quick tests for neighbours, for edges in
disjoint boxes and for edges in a common plane come before the general one. -/
def edgePairB (K : ℕ) (e f : NatPoint × NatPoint) : Bool :=
  orCase (joinedB e f) (orCase (spansApartB (edgeSpan [e]) (edgeSpan [f])) (orCase
    (normalApartB (fromNat K e.1) (fromNat K e.2) (fromNat K f.1) (fromNat K f.2))
    (apartB K e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2 e.2.1 e.2.2.1 e.2.2.2
      f.1.1 f.1.2.1 f.1.2.2 f.2.1 f.2.2.1 f.2.2.2)))

/-- The test holds for every two entries of a list, the earlier one taken first. -/
def pairsB {α : Type*} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => andCase (l.all (r a)) (pairsB r l)

/-- Every edge of one block is apart from every edge of another, the boxes being compared first. -/
def blockPairB (K : ℕ) (A B : (NatPoint × NatPoint) × List (NatPoint × NatPoint)) : Bool :=
  orCase (spansApartB A.1 B.1) (A.2.all fun e =>
    orCase (spansApartB (edgeSpan [e]) B.1) (B.2.all fun f => edgePairB K e f))

/-- Every two edges are apart, in one order, the blocks being compared first. -/
def edgesApartBlocksB (K : ℕ) (es : List (NatPoint × NatPoint)) : Bool :=
  let bs := edgeBlocks es.length es
  andCase (bs.all fun A => pairsB (edgePairB K) A.2) (pairsB (blockPairB K) bs)

/-- A number that tells most points apart. -/
def placeClass (P : NatPoint) : ℕ :=
  Nat.mod (Nat.add P.1 (Nat.add (Nat.mul 3 P.2.1) (Nat.mul 5 P.2.2))) 17

/-- No point is listed twice, only points of the same class being compared. -/
def distinctClassesB (l : List NatPoint) : Bool :=
  (List.range 17).all fun r => distinctNatB (l.filter fun P => Nat.beq (placeClass P) r)

/-- The state, translated by `K`, has three vertices to a component, no vertex twice and its
edges apart; the edges are compared in blocks. -/
def validBlocksB (K : ℕ) (S : List (List Point)) : Bool :=
  let S' := S.map (List.map (toNatPoint K))
  decide (fromNatState K S' = S) && S.all (fun l => Nat.ble 3 l.length) &&
    distinctClassesB S'.flatten && edgesApartBlocksB K (natEdges S')

/-- The box holds the point. -/
def SpanHolds (b : NatPoint × NatPoint) (P : NatPoint) : Prop :=
  (b.1.1 ≤ P.1 ∧ P.1 ≤ b.2.1) ∧ (b.1.2.1 ≤ P.2.1 ∧ P.2.1 ≤ b.2.2.1) ∧
    b.1.2.2 ≤ P.2.2 ∧ P.2.2 ≤ b.2.2.2

theorem lowerNat_eq_min (a b : ℕ) : lowerNat a b = min a b := by
  rw [lowerNat]
  cases h : Nat.ble a b
  · have : ¬a ≤ b := fun e => by simp [Nat.ble_eq_true_of_le e] at h
    simp; omega
  · have : a ≤ b := Nat.le_of_ble_eq_true h
    simp; omega

theorem upperNat_eq_max (a b : ℕ) : upperNat a b = max a b := by
  rw [upperNat]
  cases h : Nat.ble a b
  · have : ¬a ≤ b := fun e => by simp [Nat.ble_eq_true_of_le e] at h
    simp; omega
  · have : a ≤ b := Nat.le_of_ble_eq_true h
    simp; omega

theorem spansApartB_eq (b c : NatPoint × NatPoint) : spansApartB b c =
    (Nat.blt b.2.1 c.1.1 || (Nat.blt c.2.1 b.1.1 || (Nat.blt b.2.2.1 c.1.2.1 ||
      (Nat.blt c.2.2.1 b.1.2.1 || (Nat.blt b.2.2.2 c.1.2.2 || Nat.blt c.2.2.2 b.1.2.2))))) := by
  rw [spansApartB]
  cases Nat.blt b.2.1 c.1.1 <;> cases Nat.blt c.2.1 b.1.1 <;> cases Nat.blt b.2.2.1 c.1.2.1 <;>
    cases Nat.blt c.2.2.1 b.1.2.1 <;> cases Nat.blt b.2.2.2 c.1.2.2 <;> rfl

theorem spanHolds_edgeSpan : ∀ {l : List (NatPoint × NatPoint)}, ∀ e ∈ l,
    SpanHolds (edgeSpan l) e.1 ∧ SpanHolds (edgeSpan l) e.2
  | [], e, he => absurd he (by simp)
  | [f], e, he => by
    obtain rfl := List.mem_singleton.1 he
    simp [edgeSpan, SpanHolds, lowerPoint, upperPoint, lowerNat_eq_min, upperNat_eq_max]
  | f :: g :: l, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · simp [edgeSpan, SpanHolds, lowerPoint, upperPoint, lowerNat_eq_min, upperNat_eq_max]
    · have h := spanHolds_edgeSpan (l := g :: l) e he
      simp only [SpanHolds] at h
      simp only [edgeSpan, SpanHolds, lowerPoint, upperPoint, lowerNat_eq_min, upperNat_eq_max]
      omega

theorem exists_edgeBlock : ∀ {fuel : ℕ} {l : List (NatPoint × NatPoint)}, ∀ e ∈ l,
    ∃ B ∈ edgeBlocks fuel l, B.1 = edgeSpan B.2 ∧ e ∈ B.2
  | 0, l, e, he => ⟨_, List.mem_cons_self, rfl, he⟩
  | fuel + 1, l, e, he => by
    simp only [edgeBlocks]
    cases (l.drop 4).isEmpty
    · rw [← List.take_append_drop 4 l, List.mem_append] at he
      rcases he with he | he
      · exact ⟨_, List.mem_cons_self, rfl, he⟩
      · obtain ⟨B, hB, hs, heB⟩ := exists_edgeBlock (fuel := fuel) e he
        exact ⟨B, List.mem_cons_of_mem _ hB, hs, heB⟩
    · exact ⟨_, List.mem_cons_self, rfl, he⟩

/-- Edges in disjoint boxes are separated by a coordinate. -/
theorem apart_of_spansApartB {K : ℕ} {b c : NatPoint × NatPoint} {P Q R S : NatPoint}
    (hP : SpanHolds b P) (hQ : SpanHolds b Q) (hR : SpanHolds c R) (hS : SpanHolds c S)
    (h : spansApartB b c = true) :
    Apart (fromNat K P) (fromNat K Q) (fromNat K Q) (fromNat K R) (fromNat K S) := by
  simp only [spansApartB_eq, Bool.or_eq_true, Nat.blt_eq] at h
  simp only [SpanHolds] at hP hQ hR hS
  refine Or.inl ?_
  simp only [Knot.PolygonChain.boxApart, Knot.PolygonChain.beside, Bool.cond_eq_ite, fromNat,
    Knot.PolygonChain.ltB_eq_decide, Bool.or_eq_true, decide_eq_true_eq]
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl (by split_ifs <;> simp <;> omega))
  · exact Or.inl (Or.inl (by split_ifs <;> simp <;> omega))
  · exact Or.inl (Or.inr (by split_ifs <;> simp <;> omega))
  · exact Or.inl (Or.inr (by split_ifs <;> simp <;> omega))
  · exact Or.inr (by split_ifs <;> simp <;> omega)
  · exact Or.inr (by split_ifs <;> simp <;> omega)

theorem dot_nonneg_of_stepForwardB (K : ℕ) {P Q R : NatPoint} (h : stepForwardB P Q R = true) :
    0 ≤ dot (diff (fromNat K R) (fromNat K Q)) (diff (fromNat K Q) (fromNat K P)) := by
  have key : ∀ a b c : ℕ, ((stepPlus a b c : ℕ) : ℤ) - (stepMinus a b c : ℕ) =
      ((c : ℤ) - b) * ((b : ℤ) - a) := fun a b c => by
    rw [← Knot.PolygonChain.cast_sub_sub_cast_sub b a,
      ← Knot.PolygonChain.cast_sub_sub_cast_sub c b]
    simp only [stepPlus, stepMinus, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  have h' := Int.ofNat_le.2 (Nat.le_of_ble_eq_true h)
  simp only [Nat.add_eq, Nat.cast_add] at h'
  simp only [dot, diff, fromNat, sub_sub_sub_cancel_right]
  linarith [key P.1 Q.1 R.1, key P.2.1 Q.2.1 R.2.1, key P.2.2 Q.2.2 R.2.2]

theorem samePlaceB_iff {P Q : NatPoint} : samePlaceB P Q = true ↔ P = Q := by
  obtain ⟨a, b, c⟩ := P
  obtain ⟨a', b', c'⟩ := Q
  simp [samePlaceB, sameCoords, Knot.PolygonChain.andCase_eq]

/-- A pair that the quick or the general test passes is apart. -/
theorem apart_of_edgePairB {K : ℕ} {e f : NatPoint × NatPoint} (h : edgePairB K e f = true) :
    Apart (fromNat K e.1) (fromNat K e.2) (fromNat K e.2) (fromNat K f.1) (fromNat K f.2) := by
  obtain ⟨A, B⟩ := e
  obtain ⟨P, Q⟩ := f
  simp only [edgePairB, Knot.PolygonChain.orCase_eq, Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · simp only [joinedB, Knot.PolygonChain.orCase_eq, Knot.PolygonChain.andCase_eq, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, samePlaceB_iff] at h
    have hsq : ∀ {U V : NatPoint}, U ≠ V →
        0 < dot (diff (fromNat K V) (fromNat K U)) (diff (fromNat K V) (fromNat K U)) := by
      rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ hne
      simp only [ne_eq, Prod.mk.injEq, ← @Nat.cast_inj ℤ] at hne
      simp only [dot, diff, fromNat, sub_sub_sub_cancel_right]
      by_contra hle
      exact hne ⟨by nlinarith [sq_nonneg ((v' : ℤ) - v), sq_nonneg ((w' : ℤ) - w)],
        by nlinarith [sq_nonneg ((u' : ℤ) - u), sq_nonneg ((w' : ℤ) - w)],
        by nlinarith [sq_nonneg ((u' : ℤ) - u), sq_nonneg ((v' : ℤ) - v)]⟩
    refine Or.inr (Or.inr ⟨diff (fromNat K Q) (fromNat K P), by simp [candidates], ?_⟩)
    rcases h with ⟨rfl, hf, hne⟩ | ⟨rfl, hf, hne⟩
    · have h₁ := dot_nonneg_of_stepForwardB K hf
      have h₂ := hsq hne
      simp only [dot, diff] at h₁ h₂ ⊢
      exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inl
        ⟨by simp only [dot]; linarith, le_rfl, le_rfl, by simp only [dot]; linarith⟩⟩)
    · have h₁ := dot_nonneg_of_stepForwardB K hf
      have h₂ := hsq hne
      simp only [dot, diff] at h₁ h₂ ⊢
      exact Or.inr (Or.inr ⟨Or.inl rfl, Or.inr ⟨le_rfl, by simp only [dot]; linarith,
        by simp only [dot]; linarith, by simp only [dot]; linarith⟩⟩)
  · exact apart_of_spansApartB (spanHolds_edgeSpan (A, B) List.mem_cons_self).1
      (spanHolds_edgeSpan (A, B) List.mem_cons_self).2
      (spanHolds_edgeSpan (P, Q) List.mem_cons_self).1
      (spanHolds_edgeSpan (P, Q) List.mem_cons_self).2 h
  · simp only [normalApartB, Knot.PolygonChain.orCase_eq, Bool.or_eq_true] at h
    rcases h with h | h <;>
      exact Or.inr (Or.inr ⟨_, by simp [candidates], Or.inl h⟩)
  · exact apart_of_apartB h

theorem nodup_of_distinctClassesB {l : List NatPoint} (h : distinctClassesB l = true) :
    l.Nodup := by
  simp only [distinctClassesB, List.all_eq_true, List.mem_range] at h
  refine List.nodup_iff_count_le_one.2 fun P => ?_
  have hP := List.nodup_iff_count_le_one.1
    (nodup_of_distinctNatB (h (placeClass P) (Nat.mod_lt _ (by norm_num)))) P
  rwa [List.count_filter (by simp)] at hP

/-- What `pairsB` shows of two entries. -/
theorem rel_of_pairsB {α : Type*} {r : α → α → Bool} : ∀ {l : List α}, pairsB r l = true →
    ∀ a ∈ l, ∀ b ∈ l, a = b ∨ r a b = true ∨ r b a = true
  | [], _, a, ha, _, _ => absurd ha (by simp)
  | c :: l, h, a, ha, b, hb => by
    simp only [pairsB, Knot.PolygonChain.andCase_eq, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.1 ha with hac | ha <;> rcases List.mem_cons.1 hb with hbc | hb
    · exact Or.inl (hac.trans hbc.symm)
    · exact Or.inr (Or.inl (hac ▸ h.1 b hb))
    · exact Or.inr (Or.inr (hbc ▸ h.1 a ha))
    · exact rel_of_pairsB h.2 a ha b hb

/-- Edges of two blocks that pass are apart. -/
theorem apart_of_blockPairB {K : ℕ} {A B : (NatPoint × NatPoint) × List (NatPoint × NatPoint)}
    (hA : A.1 = edgeSpan A.2) (hB : B.1 = edgeSpan B.2) (h : blockPairB K A B = true)
    {e f : NatPoint × NatPoint} (he : e ∈ A.2) (hf : f ∈ B.2) :
    Apart (fromNat K e.1) (fromNat K e.2) (fromNat K e.2) (fromNat K f.1) (fromNat K f.2) := by
  simp only [blockPairB, List.all_eq_true, Knot.PolygonChain.orCase_eq, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [hA, hB] at h
    exact apart_of_spansApartB (spanHolds_edgeSpan e he).1 (spanHolds_edgeSpan e he).2
      (spanHolds_edgeSpan f hf).1 (spanHolds_edgeSpan f hf).2 h
  · rcases h e he with h | h
    · rw [hB] at h
      exact apart_of_spansApartB (spanHolds_edgeSpan e List.mem_cons_self).1
        (spanHolds_edgeSpan e List.mem_cons_self).2
        (spanHolds_edgeSpan f hf).1 (spanHolds_edgeSpan f hf).2 h
    · exact apart_of_edgePairB (h f hf)

/-- Two different edges that pass are apart in one of the two orders. -/
theorem apart_or_apart_of_edgesApartBlocksB {K : ℕ} {es : List (NatPoint × NatPoint)}
    (h : edgesApartBlocksB K es = true) {e f : NatPoint × NatPoint} (he : e ∈ es) (hf : f ∈ es)
    (hne : e ≠ f) :
    Apart (fromNat K e.1) (fromNat K e.2) (fromNat K e.2) (fromNat K f.1) (fromNat K f.2) ∨
      Apart (fromNat K f.1) (fromNat K f.2) (fromNat K f.2) (fromNat K e.1) (fromNat K e.2) := by
  simp only [edgesApartBlocksB, Knot.PolygonChain.andCase_eq, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨A, hA, hAs, heA⟩ := exists_edgeBlock (fuel := es.length) e he
  obtain ⟨B, hB, hBs, hfB⟩ := exists_edgeBlock (fuel := es.length) f hf
  rcases rel_of_pairsB h.2 A hA B hB with rfl | hAB | hBA
  · rcases rel_of_pairsB (h.1 A hA) e heA f hfB with e' | e' | e'
    · exact absurd e' hne
    · exact Or.inl (apart_of_edgePairB e')
    · exact Or.inr (apart_of_edgePairB e')
  · exact Or.inl (apart_of_blockPairB hAs hBs hAB heA hfB)
  · exact Or.inr (apart_of_blockPairB hBs hAs hBA hfB heA)

/-- **A state that passes the check in blocks is embedded.** -/
theorem embedded_of_validBlocksB {K n : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List Point)}
    (h : validBlocksB K S = true) (hn : S.length = n) : (polyLink n s S).Embedded := by
  simp only [validBlocksB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hS, hlen⟩, hdist⟩, hedge⟩ := h
  have hinj : Function.Injective (fromNat K) := fun P Q e => by
    obtain ⟨a, b, c⟩ := P
    obtain ⟨a', b', c'⟩ := Q
    simp only [fromNat, Prod.mk.injEq] at e ⊢
    omega
  have hmem : ∀ i : Fin n, S.getD i [] ∈ S := fun i => by
    rw [List.getD_eq_getElem _ _ (hn.symm ▸ i.isLt)]
    exact List.getElem_mem _
  have hnd : S.flatten.Nodup := by
    rw [← hS, fromNatState, ← List.map_flatten]
    exact (nodup_of_distinctClassesB hdist).map hinj
  rw [List.nodup_flatten] at hnd
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij v hv hv' => ?_, ?_⟩
  · simpa [polyLink] using hlen _ (hmem i)
  · exact (hnd.1 _ (hmem i)).map (point_injective hs)
  · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hv
    obtain ⟨Q, hQ, hPQ⟩ := List.mem_map.1 hv'
    obtain rfl := point_injective hs hPQ
    rw [List.getD_eq_getElem _ _ (hn.symm ▸ i.isLt)] at hP
    rw [List.getD_eq_getElem _ _ (hn.symm ▸ j.isLt)] at hQ
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hP hQ
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hQ hP
  intro e he e' he' hne x hx hx'
  obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := exists_of_mem_edges he
  obtain ⟨⟨P', Q'⟩, hPQ', rfl⟩ := exists_of_mem_edges he'
  rw [← hS, Knot.PolygonChain.allEdges_fromNatState, List.mem_map] at hPQ hPQ'
  obtain ⟨u, hu, hu'⟩ := hPQ
  obtain ⟨v, hv, hv'⟩ := hPQ'
  have huv : u ≠ v := fun e => hne (by subst e; rw [← hu', ← hv'])
  rw [Prod.ext_iff] at hu' hv'
  obtain ⟨rfl, rfl⟩ := hu'
  obtain ⟨rfl, rfl⟩ := hv'
  rcases apart_or_apart_of_edgesApartBlocksB hedge hu hv huv with h | h
  · rcases eq_base_or_endpoint_of_apart hs h (segment_subset_triangle _ _ _ hx) hx' with h' | h'
    · simp only [Prod.mk.injEq] at h'
      exact absurd (Prod.ext (hinj h'.1) (hinj h'.2)).symm huv
    · exact h'
  · rcases eq_base_or_endpoint_of_apart hs h (segment_subset_triangle _ _ _ hx') hx with h' | h'
    · simp only [Prod.mk.injEq] at h'
      exact absurd (Prod.ext (hinj h'.1) (hinj h'.2)) huv
    · exact h'.symm

end FarFloer.HaydenSundberg
