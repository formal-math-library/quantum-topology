/-
A faster check that the edges of integer polygons are apart.
-/
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Regular

/-!
# Edges of polygons compared in blocks

The edges of integer polygons are cut into blocks of four consecutive ones.  Two blocks whose
shadows lie in disjoint boxes need no look at their edges.  The edges between two consecutive
passages on a polygon are walked along on a mask of the passages.

## Main results

* `FarFloer.HaydenSundberg.apart_of_drawingBlocksB`: the condition of a drawing on pairs of edges.
* `FarFloer.HaydenSundberg.next_of_nextWalkB`: the condition on the arcs, by walks along the edges.
-/

open Diagram Diagram.IntPolygons
open Knot.PolygonChain (Point ltB ltB_eq_decide)

namespace FarFloer.HaydenSundberg

/-- The smaller of two integers. -/
def spanLower (a b : ℤ) : ℤ := bif ltB a b then a else b

/-- The larger of two integers. -/
def spanUpper (a b : ℤ) : ℤ := bif ltB a b then b else a

theorem spanLower_le (a b : ℤ) : spanLower a b ≤ a ∧ spanLower a b ≤ b := by
  rw [spanLower, ltB_eq_decide]
  by_cases h : a < b <;> simp [h] <;> omega

theorem le_spanUpper (a b : ℤ) : a ≤ spanUpper a b ∧ b ≤ spanUpper a b := by
  rw [spanUpper, ltB_eq_decide]
  by_cases h : a < b <;> simp [h] <;> omega

variable {k n : ℕ} {m : Fin k → ℕ}

/-- Two corners of a box round the shadows of a list of edges. -/
def shadowSpan (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) :
    List (Σ j : Fin k, Fin (m j + 1)) → Point × Point
  | [] => ((0, 0, 0), (0, 0, 0))
  | [p] =>
    let a := tail u p
    let b := head u p
    ((spanLower a.1 b.1, spanLower a.2.1 b.2.1, 0), (spanUpper a.1 b.1, spanUpper a.2.1 b.2.1, 0))
  | p :: l =>
    let a := tail u p
    let b := head u p
    let c := shadowSpan u l
    ((spanLower (spanLower a.1 b.1) c.1.1, spanLower (spanLower a.2.1 b.2.1) c.1.2.1, 0),
      (spanUpper (spanUpper a.1 b.1) c.2.1, spanUpper (spanUpper a.2.1 b.2.1) c.2.2.1, 0))

/-- A list in blocks of four; `fuel` bounds the number of blocks. -/
def fourBlocks {α : Type*} : ℕ → List α → List (List α)
  | 0, l => [l]
  | fuel + 1, l =>
    bif (l.drop 4).isEmpty then [l] else l.take 4 :: fourBlocks fuel (l.drop 4)

theorem flatten_fourBlocks {α : Type*} : ∀ (fuel : ℕ) (l : List α),
    (fourBlocks fuel l).flatten = l
  | 0, l => by simp [fourBlocks]
  | fuel + 1, l => by
    rw [fourBlocks]
    cases (l.drop 4).isEmpty
    · simp [flatten_fourBlocks fuel]
    · simp

/-- The point is in the box with the two corners. -/
def InPlaneSpan (c : Point × Point) (a : Point) : Prop :=
  c.1.1 ≤ a.1 ∧ a.1 ≤ c.2.1 ∧ c.1.2.1 ≤ a.2.1 ∧ a.2.1 ≤ c.2.2.1

theorem mem_shadowSpan (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) :
    ∀ {l : List (Σ j : Fin k, Fin (m j + 1))}, ∀ p ∈ l,
      InPlaneSpan (shadowSpan u l) (tail u p) ∧ InPlaneSpan (shadowSpan u l) (head u p)
  | [], p, hp => absurd hp (by simp)
  | [q], p, hp => by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨⟨(spanLower_le _ _).1, (le_spanUpper _ _).1, (spanLower_le _ _).1, (le_spanUpper _ _).1⟩,
      (spanLower_le _ _).2, (le_spanUpper _ _).2, (spanLower_le _ _).2, (le_spanUpper _ _).2⟩
  | q :: r :: l, p, hp => by
    have e : ∀ a b c : ℤ, spanLower (spanLower a b) c ≤ a ∧ spanLower (spanLower a b) c ≤ b ∧
        spanLower (spanLower a b) c ≤ c ∧ a ≤ spanUpper (spanUpper a b) c ∧
        b ≤ spanUpper (spanUpper a b) c ∧ c ≤ spanUpper (spanUpper a b) c := fun a b c => by
      have := spanLower_le a b
      have := spanLower_le (spanLower a b) c
      have := le_spanUpper a b
      have := le_spanUpper (spanUpper a b) c
      omega
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨⟨(e _ _ _).1, (e _ _ _).2.2.2.1, (e _ _ _).1, (e _ _ _).2.2.2.1⟩,
        (e _ _ _).2.1, (e _ _ _).2.2.2.2.1, (e _ _ _).2.1, (e _ _ _).2.2.2.2.1⟩
    · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₁', h₂', h₃', h₄'⟩ := mem_shadowSpan u (l := r :: l) p hp
      exact ⟨⟨(e _ _ _).2.2.1.trans h₁, h₂.trans (e _ _ _).2.2.2.2.2,
          (e _ _ _).2.2.1.trans h₃, h₄.trans (e _ _ _).2.2.2.2.2⟩,
        (e _ _ _).2.2.1.trans h₁', h₂'.trans (e _ _ _).2.2.2.2.2,
        (e _ _ _).2.2.1.trans h₃', h₄'.trans (e _ _ _).2.2.2.2.2⟩

/-- Edges in disjoint boxes have apart boxes. -/
theorem farB_of_inPlaneSpan {c d : Point × Point} {p q r t : Point}
    (h : Knot.PolygonChain.farB c.1 c.2 d.1 d.2 = true)
    (hp : InPlaneSpan c p) (hq : InPlaneSpan c q)
    (hr : InPlaneSpan d r) (ht : InPlaneSpan d t) : Knot.PolygonChain.farB p q r t = true := by
  simp only [Knot.PolygonChain.farB_iff, max_lt_iff, lt_min_iff] at h ⊢
  simp only [InPlaneSpan] at hp hq hr ht
  omega

/-- An edge outside a box has a box apart from those of the edges inside. -/
theorem farB_of_inPlaneSpan_right {d : Point × Point} {p q r t : Point}
    (h : Knot.PolygonChain.farB p q d.1 d.2 = true) (hr : InPlaneSpan d r) (ht : InPlaneSpan d t) :
    Knot.PolygonChain.farB p q r t = true := by
  simp only [Knot.PolygonChain.farB_iff, max_lt_iff, lt_min_iff] at h ⊢
  simp only [InPlaneSpan] at hr ht
  omega

/-- The test on two edges: they cross, follow one another or are apart; the boxes come first,
then the edges in succession and the test of being apart, the crossings last. -/
def drawingPairB (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin n → Σ j : Fin k, Fin (m j + 1)) (p q : Σ j : Fin k, Fin (m j + 1)) : Bool :=
  bif Knot.PolygonChain.farB (tail u p) (head u p) (tail u q) (head u q) then true else
    bif decide (Follows u p q) then true else
    bif decide (IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q)) then true else
    decide ((∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p)) ∨ Follows u p q ∨ Follows u q p ∨
      IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q))

/-- Every two edges cross, follow one another or are apart, the blocks being compared first. -/
def drawingBlocksB (fuel : ℕ) (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin n → Σ j : Fin k, Fin (m j + 1)) : Bool :=
  let bs := (fourBlocks fuel (edgeList m)).map fun l => (shadowSpan u l, l)
  bs.all (fun c => Knot.PolygonChain.pairsB (drawingPairB u A B) c.2) &&
    Knot.PolygonChain.pairsB (fun c d => bif Knot.PolygonChain.farB c.1.1 c.1.2 d.1.1 d.1.2
      then true else c.2.all fun p =>
        bif Knot.PolygonChain.farB (tail u p) (head u p) d.1.1 d.1.2 then true
        else d.2.all fun q => drawingPairB u A B p q) bs

/-- **The condition of a drawing on pairs of edges, from the check in blocks.** -/
theorem apart_of_drawingBlocksB (fuel : ℕ) {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
    {A B : Fin n → Σ j : Fin k, Fin (m j + 1)} (h : drawingBlocksB fuel u A B = true) :
    ∀ p q, p = q ∨ (∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p)) ∨
      Follows u p q ∨ Follows u q p ∨
      IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q) := by
  refine apart_of_apartPairsB (pairsB_of_pairwise (List.Pairwise.imp ?_
    (?_ : (edgeList m).Pairwise fun p q => drawingPairB u A B p q = true)))
  · intro p q hpq
    simp only [drawingPairB] at hpq
    cases hfar : Knot.PolygonChain.farB (tail u p) (head u p) (tail u q) (head u q)
    · simp only [hfar, cond_false] at hpq ⊢
      by_cases hf : Follows u p q
      · exact decide_eq_true (Or.inr (Or.inl hf))
      by_cases hs : IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q)
      · exact decide_eq_true (Or.inr (Or.inr (Or.inr hs)))
      simpa [hf, hs] using hpq
    · rfl
  simp only [drawingBlocksB, Bool.and_eq_true, List.all_map, List.all_eq_true,
    Function.comp_apply] at h
  rw [← flatten_fourBlocks fuel (edgeList m), List.pairwise_flatten]
  refine ⟨fun l hl => Knot.PolygonChain.pairwise_of_pairsB (h.1 l hl),
    ((List.pairwise_map).1 (Knot.PolygonChain.pairwise_of_pairsB h.2)).imp fun {l l'} hll p hp q
      hq => ?_⟩
  cases hfar : Knot.PolygonChain.farB (shadowSpan u l).1 (shadowSpan u l).2
    (shadowSpan u l').1 (shadowSpan u l').2
  · simp only [hfar, cond_false, List.all_eq_true] at hll
    have hp' := hll p hp
    cases hedge : Knot.PolygonChain.farB (tail u p) (head u p) (shadowSpan u l').1
      (shadowSpan u l').2
    · simp only [hedge, cond_false, List.all_eq_true] at hp'
      exact hp' q hq
    · rw [drawingPairB, farB_of_inPlaneSpan_right hedge (mem_shadowSpan u q hq).1
        (mem_shadowSpan u q hq).2]
      rfl
  · rw [drawingPairB, farB_of_inPlaneSpan hfar (mem_shadowSpan u p hp).1
      (mem_shadowSpan u p hp).2 (mem_shadowSpan u q hq).1 (mem_shadowSpan u q hq).2]
    rfl
where
  /-- A list whose entries pass pairwise passes the check. -/
  pairsB_of_pairwise {α : Type} {test : α → α → Bool} : ∀ {l : List α},
      (l.Pairwise fun x y => test x y = true) → Knot.PolygonChain.pairsB test l = true
    | [], _ => rfl
    | x :: xs, h => by
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
      have hall :
          (List.rec true (fun y _ r' => Bool.rec false r' (test x y)) xs : Bool) = true := by
        clear h h₂
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          show Bool.rec false _ (test x y) = true
          rw [h₁ y List.mem_cons_self]
          exact ih fun a ha => h₁ a (List.mem_cons_of_mem _ ha)
      show Bool.rec false (Knot.PolygonChain.pairsB test xs) _ = true
      rw [hall]
      exact pairsB_of_pairwise h₂

/-- The edges of the polygon `j` that are passages, as the bits of a number. -/
def passageMask (A B : Fin n → Σ j : Fin k, Fin (m j + 1)) (j : Fin k) : ℕ :=
  (List.finRange n).foldr (fun c x =>
    Nat.lor (bif Nat.beq (A c).1 j then 2 ^ ((A c).2 : ℕ) else 0)
      (Nat.lor (bif Nat.beq (B c).1 j then 2 ^ ((B c).2 : ℕ) else 0) x)) 0

/-- The arc from `d` leads along its polygon to the passage of the other end, and no edge strictly
between is in the mask of the polygon. -/
def nextWalkB {D : PD} (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)) (ε : Fin D.numCrossings → ℤˣ)
    (d : D.Dart) : Bool :=
  let τ := direction u A B ε d
  let p := passage A B d
  let M := passageMask A B p.1
  let g := gap τ p (passage A B (D.edge d))
  decide ((passage A B (D.edge d)).1 = p.1) && decide (direction u A B ε (D.edge d) = -τ) &&
    ltB 0 g && (List.range g.toNat).all fun e => Nat.beq e 0 ||
      !Nat.testBit M (((p.2 : ℕ) + τ * e) % ((m p.1 : ℤ) + 1)).toNat

theorem testBit_passageMask (A B : Fin n → Σ j : Fin k, Fin (m j + 1)) (c : Fin n) :
    Nat.testBit (passageMask A B (A c).1) (A c).2 = true ∧
      Nat.testBit (passageMask A B (B c).1) (B c).2 = true := by
  suffices h : ∀ l : List (Fin n), c ∈ l → ∀ j, ((A c).1 = j →
      Nat.testBit (l.foldr (fun c x => Nat.lor (bif Nat.beq (A c).1 j then 2 ^ ((A c).2 : ℕ) else 0)
        (Nat.lor (bif Nat.beq (B c).1 j then 2 ^ ((B c).2 : ℕ) else 0) x)) 0) (A c).2 = true) ∧
      ((B c).1 = j →
      Nat.testBit (l.foldr (fun c x => Nat.lor (bif Nat.beq (A c).1 j then 2 ^ ((A c).2 : ℕ) else 0)
        (Nat.lor (bif Nat.beq (B c).1 j then 2 ^ ((B c).2 : ℕ) else 0) x)) 0) (B c).2 = true) by
    exact ⟨(h _ (List.mem_finRange c) _).1 rfl, (h _ (List.mem_finRange c) _).2 rfl⟩
  intro l hc j
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    have hlor : ∀ x y i : ℕ, Nat.testBit (Nat.lor x y) i = (x.testBit i || y.testBit i) :=
      fun x y i => Nat.testBit_or x y i
    simp only [List.foldr_cons, hlor, Bool.or_eq_true]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨fun e => Or.inl (by simp [e, Nat.testBit_two_pow_self]),
        fun e => Or.inr (Or.inl (by simp [e, Nat.testBit_two_pow_self]))⟩
    · exact ⟨fun e => Or.inr (Or.inr ((ih hc).1 e)), fun e => Or.inr (Or.inr ((ih hc).2 e))⟩

/-- **The condition of a drawing on the arcs, from the walks along the edges.** -/
theorem next_of_nextWalkB {D : PD} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
    {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)} {ε : Fin D.numCrossings → ℤˣ}
    (h : ∀ d, nextWalkB u A B ε d = true) : ∀ d, (passage A B (D.edge d)).1 = (passage A B d).1 ∧
    direction u A B ε (D.edge d) = -direction u A B ε d ∧
    0 < gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ∧
    ∀ c, ((A c).1 ≠ (passage A B d).1 ∨
        gap (direction u A B ε d) (passage A B d) (A c) = 0 ∨
        gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
          gap (direction u A B ε d) (passage A B d) (A c)) ∧
      ((B c).1 ≠ (passage A B d).1 ∨
        gap (direction u A B ε d) (passage A B d) (B c) = 0 ∨
        gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
          gap (direction u A B ε d) (passage A B d) (B c)) := fun d => by
  have hd := h d
  simp only [nextWalkB, Bool.and_eq_true, decide_eq_true_eq, ltB_eq_decide, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hd
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, hwalk⟩ := hd
  refine ⟨h₁, h₂, h₃, fun c => ?_⟩
  set τ := direction u A B ε d with hτdef
  set p := passage A B d
  set g := gap τ p (passage A B (D.edge d))
  have hτ : τ = 1 ∨ τ = -1 := by
    rw [hτdef, direction]
    rcases Int.units_eq_one_or (ε d.1) with e | e <;> rw [e] <;> split_ifs <;> simp
  have key : ∀ q : Σ j : Fin k, Fin (m j + 1), Nat.testBit (passageMask A B q.1) q.2 = true →
      q.1 ≠ p.1 ∨ gap τ p q = 0 ∨ g ≤ gap τ p q := by
    intro ⟨j, a⟩ hq
    by_contra hne
    simp only [not_or, not_le, not_not] at hne
    obtain ⟨rfl, h0, hlt⟩ := hne
    have hN : (0 : ℤ) < (m p.1 : ℤ) + 1 := by omega
    have he0 : 0 ≤ gap τ p ⟨p.1, a⟩ := Int.emod_nonneg _ hN.ne'
    rcases hwalk (gap τ p ⟨p.1, a⟩).toNat (by omega) with hz | hbit
    · omega
    · have hsq : τ * τ = 1 := by rcases hτ with e | e <;> rw [e] <;> rfl
      have hcong : (((p.2 : ℕ) : ℤ) + τ * ((gap τ p ⟨p.1, a⟩).toNat : ℕ)) % ((m p.1 : ℤ) + 1) =
          ((a : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg he0, gap, Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd _
          (dvd_refl _), ← Int.mul_emod, ← Int.add_emod, ← mul_assoc, hsq, one_mul,
          add_sub_cancel]
        refine Int.emod_eq_of_lt (by omega) ?_
        exact_mod_cast a.isLt
      rw [hcong, Int.toNat_natCast, hq] at hbit
      exact Bool.noConfusion hbit
  exact ⟨key _ (testBit_passageMask A B c).1, key _ (testBit_passageMask A B c).2⟩

end FarFloer.HaydenSundberg
