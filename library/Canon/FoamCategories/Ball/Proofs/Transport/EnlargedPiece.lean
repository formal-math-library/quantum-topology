/-
A diagram in a disc continued by broken lines to the segments outside a larger one.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.InnerPiece
import Canon.Lemmas.FloerLinks.Adapted.Proofs.DiscParts

/-!
# Continued diagrams

The segments of a diagram in a round disc, broken lines from its points of the rim across a ring,
and the segments of a second diagram outside the larger disc, which start and stop where the broken
lines end, make one closed piece.

## Main definitions

* `FloerLinks.Enlarging.Joins`: broken lines that join two diagrams.
* `FloerLinks.Enlarging.Joins.whole`: the piece.

## Main results

* `FloerLinks.Enlarging.Joins.whole_isClosed`: the piece is closed.
-/

open Set GlFoam FoamCat
open FloerLinks.MovePlacement FloerLinks.Adapted

noncomputable section

namespace FloerLinks.Enlarging

variable {ι : Type} {R P : DrawnDiagram} {U₀ U : Set (ℝ × ℝ)} {m₀ m n : ℕ} {v : ι → ℕ → ℝ × ℝ}
  {fwd : ι → Bool}

/-- Broken lines of `n` segments across the ring between two discs join the segments of `R` in
the smaller disc to those of `P` outside the larger one, leading outwards where `fwd` says so. -/
structure Joins (R P : DrawnDiagram) (U₀ U : Set (ℝ × ℝ)) (m₀ m n : ℕ) (v : ι → ℕ → ℝ × ℝ)
    (fwd : ι → Bool) : Prop where
  /-- The small disc is strictly convex. -/
  convex₀ : StrictConvex ℝ U₀
  /-- The large disc is strictly convex. -/
  convex : StrictConvex ℝ U
  /-- The small disc is inside the large one. -/
  subset : U₀ ⊆ interior U
  /-- The inner diagram fits the small disc. -/
  fit₀ : FitsDisc R U₀ m₀
  /-- The outer diagram fits the large one. -/
  fit : FitsDisc P U m
  /-- There is a segment on each broken line. -/
  pos : 0 < n
  /-- A broken line starts on the small rim. -/
  start_mem : ∀ i, v i 0 ∈ U₀ ∧ v i 0 ∉ interior U₀
  /-- It ends on the large rim. -/
  end_mem : ∀ i, v i n ∈ U ∧ v i n ∉ interior U
  /-- Between, it is in the ring. -/
  middle_mem : ∀ i k, 0 < k → k < n → v i k ∈ interior U \ U₀
  /-- Its segments are proper. -/
  ne : ∀ i k, k < n → v i k ≠ v i (k + 1)
  /-- Their inner points are in the ring. -/
  open_subset : ∀ i k, k < n → openSegment ℝ (v i k) (v i (k + 1)) ⊆ interior U \ U₀
  /-- Two segments meet only where they follow each other. -/
  meet : ∀ i j k l, k < n → l < n → ∀ x ∈ segment ℝ (v i k) (v i (k + 1)),
    x ∈ segment ℝ (v j l) (v j (l + 1)) →
      i = j ∧ (k = l ∨ k + 1 = l ∧ x = v i l ∨ l + 1 = k ∧ x = v i k)
  /-- Where an inner segment stops on the small rim, a broken line leads outwards. -/
  inner_head : ∀ e, InDisc R U₀ e → R.head e ∉ interior U₀ →
    ∃ i, fwd i = true ∧ v i 0 = R.head e
  /-- Where an inner segment starts on it, one leads inwards. -/
  inner_tail : ∀ e, InDisc R U₀ e → R.tail e ∉ interior U₀ →
    ∃ i, fwd i = false ∧ v i 0 = R.tail e
  /-- Where a broken line leads inwards, an inner segment starts. -/
  inner_start : ∀ i, fwd i = false → ∃ e, InDisc R U₀ e ∧ R.tail e = v i 0
  /-- Where an outer segment starts on the large rim, a broken line leads outwards. -/
  outer_tail : ∀ e, ¬InDisc P U e → P.tail e ∈ U → ∃ i, fwd i = true ∧ v i n = P.tail e
  /-- Where one stops on it, one leads inwards. -/
  outer_head : ∀ e, ¬InDisc P U e → P.head e ∈ U → ∃ i, fwd i = false ∧ v i n = P.head e
  /-- Where a broken line leads outwards, an outer segment starts. -/
  outer_start : ∀ i, fwd i = true → ∃ e, ¬InDisc P U e ∧ P.tail e = v i n
  /-- Where a broken line leads inwards, an outer segment stops. -/
  outer_end : ∀ i, fwd i = false → ∃ e, ¬InDisc P U e ∧ P.head e = v i n
  /-- An outer segment meets the large disc in its ends only. -/
  outer_rim : ∀ e, ¬InDisc P U e → ∀ x ∈ segment ℝ (P.tail e) (P.head e), x ∈ U →
    x ∈ ({P.tail e, P.head e} : Set (ℝ × ℝ))

namespace Joins

/-- The ends of a segment of a broken line, in its direction. -/
def ends (v : ι → ℕ → ℝ × ℝ) (fwd : ι → Bool) (a : ι × Fin n) : (ℝ × ℝ) × ℝ × ℝ :=
  if fwd a.1 then (v a.1 a.2, v a.1 (a.2 + 1)) else (v a.1 (a.2 + 1), v a.1 a.2)

/-- The ends bound the segment of the broken line. -/
theorem segment_ends (a : ι × Fin n) :
    segment ℝ (ends v fwd a).1 (ends v fwd a).2 = segment ℝ (v a.1 a.2) (v a.1 (a.2 + 1)) := by
  unfold ends
  split <;> simp [segment_symm]

/-- The ends are two consecutive points of the broken line. -/
theorem pair_ends (a : ι × Fin n) :
    ({(ends v fwd a).1, (ends v fwd a).2} : Set (ℝ × ℝ)) = {v a.1 a.2, v a.1 (a.2 + 1)} := by
  unfold ends
  split <;> simp [pair_comm]

variable (hj : Joins R P U₀ U m₀ m n v fwd)
include hj

/-- A point of a broken line is in the large disc, outside the small interior. -/
theorem point_mem (i : ι) {k : ℕ} (hk : k ≤ n) : v i k ∈ U ∧ v i k ∉ interior U₀ := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · exact ⟨interior_subset (hj.subset (hj.start_mem i).1), (hj.start_mem i).2⟩
  rcases hk.eq_or_lt with rfl | hkn
  · exact ⟨(hj.end_mem i).1, fun h => (hj.end_mem i).2 (hj.subset (interior_subset h))⟩
  · exact ⟨interior_subset (hj.middle_mem i k hk0 hkn).1,
      fun h => (hj.middle_mem i k hk0 hkn).2 (interior_subset h)⟩

/-- Of the points of a broken line only the first is in the small disc. -/
theorem eq_zero_of_mem (i : ι) {k : ℕ} (hk : k ≤ n) (h : v i k ∈ U₀) : k = 0 := by
  by_contra h0
  rcases hk.eq_or_lt with rfl | hkn
  · exact (hj.end_mem i).2 (hj.subset h)
  · exact (hj.middle_mem i k (Nat.pos_of_ne_zero h0) hkn).2 h

/-- Of the points of a broken line only the last is off the large interior. -/
theorem eq_last_of_notMem (i : ι) {k : ℕ} (hk : k ≤ n) (h : v i k ∉ interior U) : k = n := by
  by_contra hn
  rcases k.eq_zero_or_pos with rfl | hk0
  · exact h (hj.subset (hj.start_mem i).1)
  · exact h (hj.middle_mem i k hk0 (lt_of_le_of_ne hk hn)).1

/-- Each point of the broken lines is one point of one of them. -/
theorem point_inj {i j : ι} {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : v i a = v j b) :
    i = j ∧ a = b := by
  -- a segment at each point
  have hseg : ∀ i a, a ≤ n → ∃ k, k < n ∧ v i a ∈ segment ℝ (v i k) (v i (k + 1)) ∧
      (a = k ∨ a = k + 1) := fun i a ha => by
    rcases ha.eq_or_lt with rfl | hlt
    · refine ⟨a - 1, by have := hj.pos; omega, ?_, .inr (by have := hj.pos; omega)⟩
      rw [Nat.sub_add_cancel hj.pos]
      exact right_mem_segment ℝ _ _
    · exact ⟨a, hlt, left_mem_segment ℝ _ _, .inl rfl⟩
  obtain ⟨k, hk, hik, hak⟩ := hseg i a ha
  obtain ⟨l, hl, hjl, hbl⟩ := hseg j b hb
  obtain ⟨rfl, h'⟩ := hj.meet i j k l hk hl _ hik (h ▸ hjl)
  refine ⟨rfl, ?_⟩
  have hne : ∀ p q, q = p + 1 → p < n → v i p ≠ v i q := fun p q hq hp => hq ▸ hj.ne i p hp
  rcases h' with rfl | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · rcases hak with rfl | rfl <;> rcases hbl with rfl | rfl
    exacts [rfl, absurd h (hne _ _ rfl hk), absurd h.symm (hne _ _ rfl hk), rfl]
  all_goals
    rcases hak with rfl | rfl <;> rcases hbl with rfl | rfl
    all_goals first
      | rfl
      | exact absurd hx (hne _ _ rfl ‹_›)
      | exact absurd hx.symm (hne _ _ rfl ‹_›)
      | exact absurd (hx.symm.trans h) (hne _ _ rfl ‹_›)
      | exact absurd (h.symm.trans hx) (hne _ _ rfl ‹_›)

/-- Two broken lines with one first point are one. -/
theorem eq_of_start {i j : ι} (h : v i 0 = v j 0) : i = j :=
  (hj.point_inj (Nat.zero_le _) (Nat.zero_le _) h).1

/-- Two broken lines with one last point are one. -/
theorem eq_of_end {i j : ι} (h : v i n = v j n) : i = j := (hj.point_inj le_rfl le_rfl h).1

/-- The segments of the broken lines are off the interior of the small disc. -/
theorem notMem_interior {a : ι × Fin n} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (ends v fwd a).1 (ends v fwd a).2) : x ∉ interior U₀ := by
  rw [segment_ends, ← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hx
  exacts [(hj.point_mem a.1 a.2.2.le).2, (hj.point_mem a.1 a.2.2).2,
    fun h => (hj.open_subset a.1 a.2 a.2.2 hx).2 (interior_subset h)]

/-- The segments of the broken lines as a piece without crossings. -/
def ring : Piece (ι × Fin n) Empty where
  tail a := (ends v fwd a).1
  head a := (ends v fwd a).2
  overEdge := Empty.elim
  underEdge := Empty.elim
  tail_ne_head a := by
    unfold ends
    split
    exacts [hj.ne a.1 a.2 a.2.2, (hj.ne a.1 a.2 a.2.2).symm]
  tail_injective := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [ends] at h
    split at h <;> split at h
    all_goals obtain ⟨rfl, he⟩ := hj.point_inj (by omega) (by omega) h
    all_goals first
      | contradiction
      | exact Prod.ext rfl (Fin.ext (show (k : ℕ) = l by omega))
  head_injective := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [ends] at h
    split at h <;> split at h
    all_goals obtain ⟨rfl, he⟩ := hj.point_inj (by omega) (by omega) h
    all_goals first
      | contradiction
      | exact Prod.ext rfl (Fin.ext (show (k : ℕ) = l by omega))
  crossing_injective x := x.elim Empty.elim Empty.elim
  crosses c := c.elim
  meet := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hne - x ⟨hx, hx'⟩
    rw [pair_ends, pair_ends]
    rw [segment_ends] at hx hx'
    obtain ⟨rfl, h⟩ := hj.meet i j k l k.2 l.2 x hx hx'
    rcases h with h | ⟨hkl, rfl⟩ | ⟨hkl, rfl⟩
    · exact (hne (Prod.ext rfl (Fin.ext h))).elim
    all_goals simp [← hkl]
  quad_edge c := c.elim
  quad_quad c := c.elim

/-- The broken lines are off the interior of the small disc. -/
theorem ring_outside : hj.ring.Outside U₀ :=
  ⟨fun _ => eq_empty_iff_forall_notMem.2 fun _ hx => hj.notMem_interior hx.1 hx.2,
    fun c => c.elim⟩

/-- The crossings in the small disc in their order. -/
def innerIndex (k : Fin (R.numCrossings - m₀)) : Fin R.numCrossings := ⟨m₀ + k, by omega⟩

/-- The segments and crossings of the inner diagram in the small disc. -/
def innerPiece : Piece {f // InDisc R U₀ f} (Fin (R.numCrossings - m₀)) :=
  Piece.ofDiagram R (InDisc R U₀) innerIndex
    (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun k => (hj.fit₀.2.2.2 _ (Nat.le_add_right m₀ k)).1)
    (fun k => (hj.fit₀.2.2.2 _ (Nat.le_add_right m₀ k)).2) fun x ho _ => by
      have := (inDisc_over_iff hj.convex₀ hj.fit₀ x).1 ho
      exact ⟨⟨x - m₀, by omega⟩, Fin.ext (show m₀ + (x - m₀) = (x : ℕ) by omega)⟩

/-- The inner diagram continued by the broken lines. -/
def inner : Piece ((ι × Fin n) ⊕ {f // InDisc R U₀ f}) (Empty ⊕ Fin (R.numCrossings - m₀)) :=
  hj.ring.glue hj.innerPiece hj.convex₀ hj.ring_outside (fun f => f.2)
    (fun z hz _ => by
      refine ⟨fun a ha => ?_, fun x => x.elim⟩
      have hzU : z ∈ U₀ := by
        rcases hz with ⟨f, rfl⟩ | ⟨f, rfl⟩
        exacts [f.2.1, f.2.2]
      show z ∈ ({(ends v fwd a).1, (ends v fwd a).2} : Set _)
      rw [pair_ends]
      rw [show segment ℝ (hj.ring.tail a) (hj.ring.head a) =
        segment ℝ (v a.1 a.2) (v a.1 (a.2 + 1)) from segment_ends a,
        ← insert_endpoints_openSegment] at ha
      rcases ha with rfl | rfl | ha
      · simp
      · simp
      · exact absurd hzU (hj.open_subset a.1 a.2 a.2.2 ha).2)
    (fun a f h => by
      replace h : (ends v fwd a).1 = R.tail f.1 := h
      have hU := f.2.1
      rw [← h] at hU
      have hni := hj.notMem_interior (left_mem_segment ℝ (ends v fwd a).1 (ends v fwd a).2)
      obtain ⟨i, hi, hv⟩ := hj.inner_tail f.1 f.2 (h ▸ hni)
      cases hf : fwd a.1 <;> simp only [ends, hf, Bool.false_eq_true, if_false, if_true] at h hU
      · exact absurd (hj.eq_zero_of_mem a.1 a.2.2 hU) (Nat.succ_ne_zero _)
      · rw [hj.eq_zero_of_mem a.1 a.2.2.le hU, ← hv] at h
        rw [hj.eq_of_start h, hi] at hf
        exact Bool.false_ne_true hf)
    (fun a f h => by
      replace h : (ends v fwd a).2 = R.head f.1 := h
      have hU := f.2.2
      rw [← h] at hU
      have hni := hj.notMem_interior (right_mem_segment ℝ (ends v fwd a).1 (ends v fwd a).2)
      obtain ⟨i, hi, hv⟩ := hj.inner_head f.1 f.2 (h ▸ hni)
      cases hf : fwd a.1 <;> simp only [ends, hf, Bool.false_eq_true, if_false, if_true] at h hU
      · rw [hj.eq_zero_of_mem a.1 a.2.2.le hU, ← hv] at h
        rw [hj.eq_of_start h, hi] at hf
        exact Bool.false_ne_true hf.symm
      · exact absurd (hj.eq_zero_of_mem a.1 a.2.2 hU) (Nat.succ_ne_zero _))

/-- The continued inner diagram is in the large disc. -/
theorem inner_inside : hj.inner.Inside U := by
  rintro (a | f)
  · show (ends v fwd a).1 ∈ U ∧ (ends v fwd a).2 ∈ U
    unfold ends
    split
    exacts [⟨(hj.point_mem a.1 a.2.2.le).1, (hj.point_mem a.1 a.2.2).1⟩,
      ⟨(hj.point_mem a.1 a.2.2).1, (hj.point_mem a.1 a.2.2.le).1⟩]
  · exact ⟨interior_subset (hj.subset f.2.1), interior_subset (hj.subset f.2.2)⟩

/-- An inner segment reaches the large rim only at the end of a broken line. -/
theorem inner_side {e : (ι × Fin n) ⊕ {f // InDisc R U₀ f}} {z : ℝ × ℝ} (hz : z ∉ interior U) :
    (hj.inner.tail e = z → ∃ i, z = v i n ∧ fwd i = false) ∧
      (hj.inner.head e = z → ∃ i, z = v i n ∧ fwd i = true) := by
  rcases e with a | f
  · cases hf : fwd a.1
    · refine ⟨fun h => ⟨a.1, ?_, hf⟩, fun h => ?_⟩
      · replace h : v a.1 (a.2 + 1) = z := by
          refine Eq.trans ?_ h
          simp [inner, Piece.glue, ring, ends, hf]
        exact h.symm.trans (congrArg (v a.1) (hj.eq_last_of_notMem a.1 a.2.2 (h.symm ▸ hz)))
      · replace h : v a.1 a.2 = z := by
          refine Eq.trans ?_ h
          simp [inner, Piece.glue, ring, ends, hf]
        exact absurd (hj.eq_last_of_notMem a.1 a.2.2.le (h.symm ▸ hz)) a.2.2.ne
    · refine ⟨fun h => ?_, fun h => ⟨a.1, ?_, hf⟩⟩
      · replace h : v a.1 a.2 = z := by
          refine Eq.trans ?_ h
          simp [inner, Piece.glue, ring, ends, hf]
        exact absurd (hj.eq_last_of_notMem a.1 a.2.2.le (h.symm ▸ hz)) a.2.2.ne
      · replace h : v a.1 (a.2 + 1) = z := by
          refine Eq.trans ?_ h
          simp [inner, Piece.glue, ring, ends, hf]
        exact h.symm.trans (congrArg (v a.1) (hj.eq_last_of_notMem a.1 a.2.2 (h.symm ▸ hz)))
  · exact ⟨fun h => absurd (h ▸ hj.subset f.2.1) hz, fun h => absurd (h ▸ hj.subset f.2.2) hz⟩

/-- The outer segments with the crossings outside. -/
def outer : Piece {e // ¬InDisc P U e} (Fin m) :=
  Piece.ofDiagram P (fun e => ¬InDisc P U e) (Fin.castLE hj.fit.1) (Fin.castLE_injective _)
    (fun x h => hull_inter_ne_empty hj.convex (.inl rfl) h
      (hj.fit.2.2.1 (Fin.castLE hj.fit.1 x) x.2))
    (fun x h => hull_inter_ne_empty hj.convex (.inr rfl) h
      (hj.fit.2.2.1 (Fin.castLE hj.fit.1 x) x.2))
    fun x h _ => ⟨⟨x, not_le.1 fun hle => h (hj.fit.2.2.2 x hle).1⟩, rfl⟩

/-- The outer segments with the continued inner diagram. -/
def whole : Piece ({e // ¬InDisc P U e} ⊕ ((ι × Fin n) ⊕ {f // InDisc R U₀ f}))
    (Fin m ⊕ (Empty ⊕ Fin (R.numCrossings - m₀))) :=
  hj.outer.glue hj.inner hj.convex
    ⟨fun e => eq_empty_iff_forall_notMem.2 fun _ hz =>
        notMem_interior_of_not_inDisc hj.fit e.2 hz.1 hz.2,
      fun x => hj.fit.2.2.1 _ x.2⟩
    hj.inner_inside
    (fun z hz hzi => by
      have hzU : z ∈ U := by
        rcases hz with ⟨e, rfl⟩ | ⟨e, rfl⟩
        exacts [(hj.inner_inside e).1, (hj.inner_inside e).2]
      refine ⟨fun e he => hj.outer_rim e.1 e.2 z he hzU, fun x hx => ?_⟩
      -- an outer segment has an end there
      obtain ⟨e, -, hez⟩ : ∃ e, ¬InDisc P U e ∧ (P.tail e = z ∨ P.head e = z) := by
        obtain ⟨i, rfl⟩ : ∃ i, z = v i n := by
          rcases hz with ⟨e, he⟩ | ⟨e, he⟩
          exacts [((hj.inner_side hzi).1 he).imp fun _ => And.left,
            ((hj.inner_side hzi).2 he).imp fun _ => And.left]
        cases hf : fwd i
        · obtain ⟨e, he, heh⟩ := hj.outer_end i hf
          exact ⟨e, he, .inr heh⟩
        · obtain ⟨e, he, het⟩ := hj.outer_start i hf
          exact ⟨e, he, .inl het⟩
      set x' := Fin.castLE hj.fit.1 x
      by_cases hx' : e = P.overEdge x' ∨ e = P.underEdge x'
      · rcases hx' with rfl | rfl <;> rcases hez with rfl | rfl <;>
          simp [Piece.corners, outer, Piece.ofDiagram, x']
      · push Not at hx'
        exact (P.quad_edge x' e hx'.1 hx'.2 ⟨hx, by
          rcases hez with rfl | rfl
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]⟩).1)
    (fun e e' h => by
      replace h : P.tail e.1 = hj.inner.tail e' := h
      obtain ⟨i, hi, hv⟩ := hj.outer_tail e.1 e.2 (h ▸ (hj.inner_inside e').1)
      obtain ⟨j, hjz, hjf⟩ := (hj.inner_side (e := e')
        (notMem_interior_of_not_inDisc hj.fit e.2 (left_mem_segment ℝ _ _))).1 h.symm
      rw [hj.eq_of_end (hv.trans hjz), hjf] at hi
      exact Bool.false_ne_true hi)
    (fun e e' h => by
      replace h : P.head e.1 = hj.inner.head e' := h
      obtain ⟨i, hi, hv⟩ := hj.outer_head e.1 e.2 (h ▸ (hj.inner_inside e').2)
      obtain ⟨j, hjz, hjf⟩ := (hj.inner_side (e := e')
        (notMem_interior_of_not_inDisc hj.fit e.2 (right_mem_segment ℝ _ _))).2 h.symm
      rw [hj.eq_of_end (hv.trans hjz), hjf] at hi
      exact Bool.false_ne_true hi.symm)

/-- The whole piece is closed. -/
theorem whole_isClosed [Finite ι] : hj.whole.IsClosed := by
  refine Piece.isClosed_of_forall_next _ ?_
  have hn := Nat.sub_add_cancel (hj.pos : 1 ≤ n)
  rintro (⟨d, hd⟩ | (⟨i, k⟩ | ⟨f, hf⟩))
  · by_cases hin : P.head d ∈ U
    · obtain ⟨i, hi, hv⟩ := hj.outer_head d hd hin
      refine ⟨.inr (.inl (i, ⟨n - 1, by omega⟩)), ?_⟩
      show (ends v fwd _).1 = P.head d
      simp [ends, hi, hn, hv]
    · obtain ⟨d', hd'⟩ := (P.existsUnique_next d).exists
      exact ⟨.inl ⟨d', fun h => hin (hd' ▸ h.1)⟩, hd'⟩
  · show ∃ a, hj.whole.tail a = (ends v fwd (i, k)).2
    cases hi : fwd i
    · simp only [ends, hi, Bool.false_eq_true, if_false]
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
      · obtain ⟨e, he, het⟩ := hj.inner_start i hi
        exact ⟨.inr (.inr ⟨e, he⟩), het.trans (hk ▸ rfl)⟩
      · refine ⟨.inr (.inl (i, ⟨k - 1, by omega⟩)), ?_⟩
        show (ends v fwd _).1 = _
        simp [ends, hi, Nat.sub_add_cancel (hk : 1 ≤ (k : ℕ))]
    · simp only [ends, hi, if_true]
      by_cases hk : (k : ℕ) + 1 < n
      · refine ⟨.inr (.inl (i, ⟨k + 1, hk⟩)), ?_⟩
        show (ends v fwd _).1 = _
        simp [ends, hi]
      · obtain ⟨e, he, het⟩ := hj.outer_start i hi
        exact ⟨.inl ⟨e, he⟩, het.trans (by rw [show (k : ℕ) + 1 = n by omega])⟩
  · obtain ⟨f', hf'⟩ := (R.existsUnique_next f).exists
    by_cases hfi : R.head f ∈ interior U₀
    · have hin : InDisc R U₀ f' := not_not.1 fun h =>
        notMem_interior_of_not_inDisc hj.fit₀ h (left_mem_segment ℝ _ _) (hf' ▸ hfi)
      exact ⟨.inr (.inr ⟨f', hin⟩), hf'⟩
    · obtain ⟨i, hi, hv⟩ := hj.inner_head f hf hfi
      refine ⟨.inr (.inl (i, ⟨0, hj.pos⟩)), ?_⟩
      show (ends v fwd _).1 = R.head f
      simp [ends, hi, hv]

end Joins

end FloerLinks.Enlarging

end
