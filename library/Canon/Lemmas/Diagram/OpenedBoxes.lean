/-
Explorations that begin with a part and end inside it.
-/
import Canon.Lemmas.Diagram.Boxes
import Canon.Lemmas.Diagram.Sweep
import Canon.Lemmas.Diagram.TurnedRim

/-!
# Opened boxes

When a diagram is explored from one of its parts, the crossings of this part are not looked at.
When everything outside it is known, the exploration may go on inside: then the part is taken out of
the sketch, and the other ends of the arcs at its rim become open ends round a hole.

## Main definitions

* `RefinedNotions.Sketch.isComplete`: everything outside the first piece is known.
* `RefinedNotions.Sketch.opened`: the sketch without its first piece.

## Main results

* `RefinedNotions.Sketch.exists_isDrawn`: the sketch with which an exploration from a part begins.
* `RefinedNotions.Sketch.IsDrawn.opened`: the first piece of a complete sketch may be taken out.
-/

open Diagram

namespace RefinedNotions

namespace Sketch

/-- Whether no end is open any more, and the ends `0`, …, `n - 1` of the first piece lead to other
pieces.  The known arcs are `A`, and the holes are `H`. -/
def isComplete (A : List (ℕ × ℕ)) (H : List (List ℕ)) (n : ℕ) : Bool :=
  and (FastDecide.allOf H fun l => l.rec true fun _ _ _ => false)
    (FastDecide.allBelow n fun i => Nat.ble 17 (mate A i))

/-- The arcs that do not lead to the first piece. -/
def outerArcs (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  A.rec [] fun e _ r => (and (Nat.ble 16 e.1) (Nat.ble 16 e.2)).rec r (e :: r)

/-- The ends to which the ends `n - 1`, …, `0` of the first piece are joined. -/
def outerEnds (A : List (ℕ × ℕ)) (n : ℕ) : List ℕ := n.rec [] fun i r => Nat.pred (mate A i) :: r

/-- The sketch without its first piece, which has `n` ends.  This piece is replaced by an empty one,
so that the others keep their numbers. -/
def opened (s : Sketch) (n : ℕ) : Sketch where
  pieces := ⟨0, 0, false⟩ :: s.pieces.tail
  arcs := outerArcs s.arcs
  holes := [outerEnds s.arcs n]

theorem isComplete_iff {A : List (ℕ × ℕ)} {H : List (List ℕ)} {n : ℕ} :
    isComplete A H n = true ↔ H.flatten = [] ∧ ∀ i < n, 16 < mate A i := by
  rw [isComplete, Bool.and_eq_true, FastDecide.allOf_iff, FastDecide.allBelow_iff,
    List.flatten_eq_nil_iff]
  refine and_congr (forall₂_congr fun l _ => ?_) (forall₂_congr fun i _ => Nat.ble_eq.to_iff)
  cases l <;> simp

theorem outerArcs_eq (A : List (ℕ × ℕ)) :
    outerArcs A = A.filter fun e => Nat.ble 16 e.1 && Nat.ble 16 e.2 := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    change ((Nat.ble 16 e.1 && Nat.ble 16 e.2).rec (outerArcs A) (e :: outerArcs A) :
      List (ℕ × ℕ)) = _
    rw [ih, List.filter_cons]
    cases Nat.ble 16 e.1 && Nat.ble 16 e.2 <;> rfl

theorem outerEnds_eq (A : List (ℕ × ℕ)) (n : ℕ) :
    outerEnds A n = ((List.range n).map fun i => mate A i - 1).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (mate A n - 1) :: outerEnds A n = _
    rw [ih, List.range_succ, List.map_append, List.reverse_append]
    rfl

variable {D : PD} {s : Sketch} {V : ℕ → Set D.Crossing} {φ : ℕ → D.Dart} {j n w : ℕ}

/-- **The sketch with which an exploration from a part begins.**  The ends of this part are numbered
from the start of a row of triangles. -/
theorem exists_isDrawn (hP : D.IsPrime) {X : Set D.Crossing} (hX : D.IsDiscPart X)
    (hne : Xᶜ.Nonempty) (hX' : D.numOut X = n + 1) (hn : n ≠ 0) (hn' : n < 16) :
    ∃ φ, (⟨[⟨n + 1, X.ncard, false⟩], [], [List.range (n + 1)]⟩ : Sketch).IsDrawn D (fun _ => X) φ ∧
      D.IsRim X ((List.range (n + 1)).map φ) ∧ StartsRow D n φ := by
  obtain ⟨l, hl⟩ := hP.exists_isRim hX hne
  obtain ⟨φ, h1, h2⟩ := exists_startsRow hl (hl.length_eq.trans hX')
  have h3 := isDrawn_of_isRim hX.inside h1 (by simpa using hn') (φ 0)
  have h4 : ∀ i ≤ n, ((List.range (n + 1)).map φ).getD i (φ 0) = φ i := fun i hi => by
    rw [← List.getElem_eq_getD (h := by simpa using Nat.lt_succ_of_le hi)]
    simp
  rw [List.length_map, List.length_range] at h3
  refine ⟨_, h3, ?_, h2.congr hn h4⟩
  rwa [List.map_congr_left fun i hi => h4 i (Nat.le_of_lt_succ (List.mem_range.1 hi))]

/-- **The first piece of a complete sketch is taken out.** -/
theorem IsDrawn.opened (h : s.IsDrawn D V φ) (hP : D.IsPrime) (hD : D.numPieces ≤ 1)
    (hs : s.pieces = ⟨n, w, false⟩ :: List.replicate j ⟨4, 1, true⟩)
    (hX : D.IsRim (V 0) ((List.range n).map φ)) (hn : n ≠ 0)
    (hX' : ((SimpleGraph.fromRel D.Adj).induce (V 0)ᶜ).Preconnected)
    (hc : isComplete s.arcs s.holes n = true) :
    (s.opened n).IsDrawn D (Function.update V 0 ∅) φ := by
  obtain ⟨hH, hm⟩ := isComplete_iff.1 hc
  have hin : ∀ q, s.IsCode q → (φ q).1 ∈ V (q / 16) := fun q =>
    h.fst_mem_of_isCode hP hs hX hn
  have hrim : ∀ i < n, (φ i).1 ∈ V 0 := fun i hi =>
    ((hX.mem_iff (φ i)).1 (List.mem_map_of_mem (by simpa using hi))).1
  have hlen : (s.opened n).pieces.length = s.pieces.length := by simp [Sketch.opened, hs]
  have hget : ∀ v, v ≠ 0 → (s.opened n).pieces[v]? = s.pieces[v]? := fun v hv => by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
    rw [Sketch.opened, hs]
    rfl
  have hget0 : ∀ p, (s.opened n).pieces[0]? = some p → p = ⟨0, 0, false⟩ := fun p hp =>
    (Option.some.inj hp).symm
  have hV : ∀ v, v ≠ 0 → Function.update V 0 ∅ v = V v := fun v hv =>
    Function.update_of_ne hv _ _
  have hV0 : Function.update V 0 ∅ 0 = ∅ := Function.update_self _ _ _
  have hpos : 0 < s.pieces.length := by simp [hs]
  -- the arcs that stay, and the new open ends
  have harc : ∀ e, e ∈ outerArcs s.arcs ↔ e ∈ s.arcs ∧ 16 ≤ e.1 ∧ 16 ≤ e.2 := fun e => by
    simp [outerArcs_eq]
  have hend : ∀ q ∈ outerEnds s.arcs n, ∃ i < n, mate s.arcs i = q + 1 ∧ 16 ≤ q := by
    intro q hq
    rw [outerEnds_eq, List.mem_reverse, List.mem_map] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    have := hm i (by simpa using hi)
    exact ⟨i, by simpa using hi, by lia, by lia⟩
  have hcode : ∀ q ∈ (s.opened n).codes, s.IsCode q ∧ 16 ≤ q := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq <;>
        obtain ⟨h1, h2, h3⟩ := (harc e).1 he
      · exact ⟨h.isCode _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem h1))), h2⟩
      · exact ⟨h.isCode _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem h1))), h3⟩
    · obtain ⟨i, -, hi, hq⟩ := hend q (by simpa [Sketch.opened] using hq)
      exact ⟨h.isCode_of_mate hi, hq⟩
  have hmap : (outerEnds s.arcs n).map φ = (((List.range n).map φ).map D.edge).reverse := by
    rw [outerEnds_eq, List.map_reverse, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have := hm i (by simpa using hi)
    exact (h.edge_of_mate (by lia : mate s.arcs i = mate s.arcs i - 1 + 1)).symm
  have hU : ∀ U, unionOf s.pieces.length (Function.update V 0 ∅) U =
      unionOf s.pieces.length V (2 * (U / 2)) := by
    intro U
    ext c
    constructor
    · rintro ⟨v, hv, hU, hc⟩
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := v) fun h0 => by
        rw [h0, hV0] at hc
        exact hc
      rw [hV _ v.succ_ne_zero] at hc
      refine ⟨_, hv, ?_, hc⟩
      rw [Nat.testBit_succ] at hU ⊢
      rwa [Nat.mul_div_cancel_left _ two_pos]
    · rintro ⟨v, hv, hU, hc⟩
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := v) fun h0 => by
        rw [h0, Nat.testBit_zero] at hU
        simp at hU
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ two_pos, ← Nat.testBit_succ] at hU
      exact ⟨_, hv, hU, by rwa [hV _ v.succ_ne_zero]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]
    intro v hv v' hv' c hc hc'
    by_cases h0 : v = 0
    · rw [h0, hV0] at hc
      exact hc.elim
    by_cases h0' : v' = 0
    · rw [h0', hV0] at hc'
      exact hc'.elim
    rw [hV v h0] at hc
    rw [hV v' h0'] at hc'
    exact h.eq_of_mem v hv v' hv' c hc hc'
  · intro v p hp
    by_cases h0 : v = 0
    · subst h0
      rw [hV0, hget0 p hp]
      exact Set.ncard_empty _
    · rw [hV v h0]
      exact h.ncard_eq v p (hget v h0 ▸ hp)
  · intro v p hp hp'
    by_cases h0 : v = 0
    · subst h0
      rw [hget0 p hp] at hp'
      exact absurd hp' (by simp)
    · exact h.turn v p (hget v h0 ▸ hp) hp'
  · refine List.nodup_append'.2 ⟨?_, ?_, ?_⟩
    · refine ((List.nodup_append'.1 h.nodup).1).sublist ?_
      rw [Sketch.opened, outerArcs_eq]
      exact (List.filter_sublist.map _).append (List.filter_sublist.map _)
    · have h1 : ((outerEnds s.arcs n).map φ).Nodup := by
        rw [hmap, List.nodup_reverse]
        exact hX.nodup.map D.edgePerm.injective
      simpa [Sketch.opened] using h1.of_map
    · intro q hq hq'
      obtain ⟨i, hi, hiq, -⟩ := hend q (by simpa [Sketch.opened] using hq')
      have h1 : ∀ x, s.IsCode x → 16 ≤ x → D.edge (φ q) ≠ φ x := fun x hx hx' he => by
        have h2 := hin x hx
        rw [← he, ← h.edge_of_mate hiq, D.edge_edge] at h2
        obtain ⟨p, hp, -⟩ := hx
        have := h.eq_of_mem _ (List.getElem?_eq_some_iff.1 hp).1 0 hpos _ h2 (hrim i hi)
        lia
      rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      · obtain ⟨h2, h3⟩ := hcode e.2 (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem he)))
        exact h1 _ h2 h3 (h.edge_eq e ((harc e).1 he).1)
      · obtain ⟨h2, h3⟩ := hcode e.1 (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem he)))
        exact h1 _ h2 h3 (by rw [← h.edge_eq e ((harc e).1 he).1, D.edge_edge])
  · intro q hq
    obtain ⟨⟨p, hp, hp'⟩, hq⟩ := hcode q hq
    exact ⟨p, by rwa [hget _ (by lia)], hp'⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := hcode q (List.mem_append_right _ hq)
    rw [hV _ (by lia)]
    exact hin q h1
  · exact fun e he => h.edge_eq e ((harc e).1 he).1
  · rw [hlen]
    intro U d hd hd'
    rw [hU] at hd hd'
    obtain ⟨q, ⟨p, hp, hp'⟩, h1, h2, h3⟩ := h.exists_code _ d hd hd'
    have h4 : ∀ v, v ≠ 0 → (2 * (U / 2)).testBit v = U.testBit v := fun v hv => by
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ two_pos, ← Nat.testBit_succ]
    have h5 : q / 16 ≠ 0 := fun h0 => by
      rw [h0, Nat.testBit_zero] at h1
      simp at h1
    refine ⟨q, ⟨p, by rwa [hget _ h5], hp'⟩, by rwa [← h4 _ h5], h2, fun e he h6 h7 => ?_⟩
    obtain ⟨h8, h9, h10⟩ := (harc e).1 he
    exact h3 e h8 (by rwa [h4 _ (by lia)]) (by rwa [h4 _ (by lia)])
  · have h1 : {c | ∃ v < (s.opened n).pieces.length, c ∈ Function.update V 0 ∅ v} = (V 0)ᶜ := by
      ext c
      rw [hlen]
      constructor
      · rintro ⟨v, hv, hc⟩ hc'
        by_cases h0 : v = 0
        · rw [h0, hV0] at hc
          exact hc
        · rw [hV v h0] at hc
          exact h0 (h.eq_of_mem v hv 0 hpos c hc hc')
      · intro hc
        obtain ⟨v, hv, hc'⟩ := h.hasHoles.mem_of_flatten_eq_nil (by
          rw [← List.map_flatten, hH, List.map_nil]) hD ⟨(φ 0).1, 0, hpos, hrim 0 (by lia)⟩ c
        have h0 : v ≠ 0 := fun h0 => hc (h0 ▸ hc')
        exact ⟨v, hv, by rwa [hV v h0]⟩
    rw [h1]
    change HasHoles D _ [(outerEnds s.arcs n).map φ]
    rw [hmap]
    exact hasHoles_of_isRim hX' hX.compl

end Sketch

end RefinedNotions
