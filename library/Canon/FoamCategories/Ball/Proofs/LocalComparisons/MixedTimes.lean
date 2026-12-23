/-
Shrinking crossings at times of their own.
-/
import Canon.Lemmas.FloerLinks.SameLink.Shrink
import Canon.Lemmas.FloerLinks.InnerMoves.Slides

/-!
# Crossings shrunk at different times

At a thin size each crossing may be shrunk at a time of its own, the plain segment between two
crossings following at each end the crossing there.  The moved cuts are still in position, and
each moves along the free points of the diagram.

## Main definitions

* `FloerLinks.InnerMoves.junctionTime`: the time at which the start of a segment moves.
* `FloerLinks.InnerMoves.mixedPoint`: the places of the cuts.

## Main results

* `FloerLinks.InnerMoves.isPosition_mixed`: they are in position.
* `FloerLinks.InnerMoves.mixedPoint_mem_freeSupport`: they are free points of the diagram.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {D : DrawnDiagram} {κ s u : ℝ} {τ : Fin D.numCrossings → ℝ}

open Classical in
/-- The time of the crossing with a corner at the start of the segment, zero if there is none. -/
def junctionTime (D : DrawnDiagram) (τ : Fin D.numCrossings → ℝ) (e : Fin D.numEdges) : ℝ :=
  if h : ∃ h : CrossingEnd D, h.corner = D.tail e then τ h.choose.crossing else 0

/-- The place of a piece's start when every crossing is shrunk at its own time. -/
def mixedPoint (D : DrawnDiagram) (κ : ℝ) (τ : Fin D.numCrossings → ℝ)
    (q : Fin (cutPieces D (straightCuts D κ 0)).card) : ℝ × ℝ :=
  shrunkPoint D κ (junctionTime D τ (parent q)) (parent q) (start q)

/-- The first end of a track when every crossing is shrunk at its own time. -/
def mixedFirst (D : DrawnDiagram) (κ : ℝ) (τ : Fin D.numCrossings → ℝ) (i : Track D) : ℝ × ℝ :=
  trackFirst D κ (junctionTime D τ (trackEdge i)) i

/-- The last end of a track when every crossing is shrunk at its own time. -/
def mixedLast (D : DrawnDiagram) (κ : ℝ) (τ : Fin D.numCrossings → ℝ) (i : Track D) : ℝ × ℝ :=
  trackLast D κ (junctionTime D τ (D.succEdge (trackEdge i))) i

/-- A segment in a crossing is that of an end of it. -/
theorem exists_end_of_not_isPlain {e : Fin D.numEdges} (he : ¬D.IsPlain e) :
    ∃ x : Fin D.numCrossings ⊕ Fin D.numCrossings, Sum.elim D.overEdge D.underEdge x = e := by
  obtain ⟨c, hc | hc⟩ := exists_crossing_of_not_isPlain he
  exacts [⟨.inl c, hc.symm⟩, ⟨.inr c, hc.symm⟩]

/-- At the corner of a crossing the time is that of the crossing. -/
theorem junctionTime_of_corner (hA : CrossingsApart D) {h : CrossingEnd D} {e : Fin D.numEdges}
    (he : h.corner = D.tail e) : junctionTime D τ e = τ h.crossing := by
  have hex : ∃ h : CrossingEnd D, h.corner = D.tail e := ⟨h, he⟩
  rw [junctionTime, dif_pos hex,
    CrossingEnd.corner_injective hA (hex.choose_spec.trans he.symm)]

/-- A segment whose time is not zero starts at the corner of a crossing of this time. -/
theorem exists_of_junctionTime_ne {e : Fin D.numEdges} (he : junctionTime D τ e ≠ 0) :
    ∃ h : CrossingEnd D, h.corner = D.tail e ∧ τ h.crossing = junctionTime D τ e := by
  unfold junctionTime at he ⊢
  split_ifs at he ⊢ with hex
  · exact ⟨_, hex.choose_spec, rfl⟩
  · exact absurd rfl he

/-- Times in the unit interval give such times. -/
theorem junctionTime_mem (hτ : ∀ c, τ c ∈ Icc (0 : ℝ) 1) (e : Fin D.numEdges) :
    junctionTime D τ e ∈ Icc (0 : ℝ) 1 := by
  unfold junctionTime
  split_ifs
  exacts [hτ _, left_mem_Icc.2 zero_le_one]

/-- The times at the two ends of the segment of a crossing. -/
theorem junctionTime_edge (hA : CrossingsApart D) (h : CrossingEnd D) :
    junctionTime D τ h.edge = τ h.crossing ∧
      junctionTime D τ (D.succEdge h.edge) = τ h.crossing := by
  obtain ⟨x, b⟩ := h
  exact ⟨junctionTime_of_corner hA (h := (x, false)) rfl,
    junctionTime_of_corner hA (h := (x, true)) (D.tail_succEdge _).symm⟩

/-- The time at the end of the other segment at a corner. -/
theorem junctionTime_next (hA : CrossingsApart D) (h : CrossingEnd D) :
    bif h.2 then junctionTime D τ h.next = τ h.crossing
      else junctionTime D τ (D.succEdge h.next) = τ h.crossing := by
  have hn := h.next_spec
  obtain ⟨x, _ | _⟩ := h
  · exact junctionTime_of_corner hA (h := (x, false))
      (hn.symm.trans (D.tail_succEdge _).symm)
  · exact junctionTime_of_corner hA (h := (x, true)) hn.symm

/-- A track begins at a fixed point or at an end of the arm at the crossing whose time it has. -/
theorem first_cases (hA : CrossingsApart D) (i : Track D) :
    (∀ s, trackFirst D κ s i = trackFirst D κ 0 i) ∨ ∃ h : CrossingEnd D,
      junctionTime D τ (trackEdge i) = τ h.crossing ∧
      ((∀ s, trackFirst D κ s i = innerEnd κ s h) ∨ ∀ s, trackFirst D κ s i = outerEnd κ s h) := by
  rcases i with e | h
  · by_cases he : D.IsPlain e
    · by_cases hp : D.IsPlain (D.succEdge.symm e)
      · exact .inl fun s => by simp [trackFirst, lowEnd, he, hp]
      obtain ⟨x, hx⟩ := exists_end_of_not_isPlain hp
      have hn : CrossingEnd.next (D := D) (x, true) = e := by
        simp [CrossingEnd.next, CrossingEnd.edge, hx]
      refine .inr ⟨(x, true), ?_, .inr fun s => ?_⟩
      · refine (congrArg (junctionTime D τ) hn).symm.trans ?_
        exact junctionTime_next hA (x, true)
      · rw [CrossingEnd.outerEnd_eq (x, true) hA, hn]
        rfl
    · obtain ⟨x, rfl⟩ := exists_end_of_not_isPlain he
      refine .inr ⟨(x, false), (junctionTime_edge hA (x, false)).1, .inl fun s => ?_⟩
      rw [CrossingEnd.innerEnd_eq]
      rfl
  · refine .inr ⟨h, (junctionTime_edge hA h).1, ?_⟩
    rcases h with ⟨x, _ | _⟩
    exacts [.inr fun _ => rfl, .inl fun _ => rfl]

section

variable (hκ : IsThin D κ) (hA : CrossingsApart D)
include hκ

/-- The straight parts reach at most the size into their segments from either end. -/
theorem ends_bounds (hs : s ∈ Icc (0 : ℝ) 1) (e : Fin D.numEdges) :
    0 ≤ lowEnd D κ s e ∧ lowEnd D κ s e ≤ κ ∧ 1 - κ ≤ highEnd D κ s e ∧ highEnd D κ s e ≤ 1 := by
  have := hκ.pos
  have h1 : 0 ≤ s * κ := mul_nonneg hs.1 hκ.pos.le
  have h2 : s * κ ≤ κ := mul_le_of_le_one_left hκ.pos.le hs.2
  have h3 : (1 - s) * κ = κ - s * κ := by ring
  unfold lowEnd highEnd
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

include hA

/-- The moved end of a piece is the moved stop at the time of the end of its segment. -/
theorem mixedPoint_succEdge (q : Fin (cutPieces D (straightCuts D κ 0)).card) :
    mixedPoint D κ τ ((cutDiagram D _ hκ.isCuts_zero).succEdge q) =
      shrunkPoint D κ (junctionTime D τ (D.succEdge (parent q)))
        (parent ((cutDiagram D _ hκ.isCuts_zero).succEdge q))
        (start ((cutDiagram D _ hκ.isCuts_zero).succEdge q)) := by
  have hn : (cutDiagram D _ hκ.isCuts_zero).succEdge q = hκ.isCuts_zero.nextPiece q :=
    (cutDiagram D _ hκ.isCuts_zero).follows_iff.1 (hκ.isCuts_zero.point_start_nextPiece q)
  have key : junctionTime D τ (parent (hκ.isCuts_zero.nextPiece q)) =
      junctionTime D τ (D.succEdge (parent q)) := by
    unfold IsCuts.nextPiece
    split_ifs with h1
    · rw [parent_pieceFrom]
    rw [parent_pieceFrom]
    obtain ⟨x, hx⟩ := exists_end_of_not_isPlain (e := parent q) fun hp => h1 (by
      obtain ⟨-, h0, -, hm, hl, -, -⟩ := hκ.isCuts_zero.piece_spec q
      rw [hκ.isShort.plain _ hp] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left (h0.trans_lt hl).ne')
    obtain ⟨e₁, e₂⟩ := junctionTime_edge (τ := τ) hA (x, false)
    rw [← hx]
    exact e₁.trans e₂.symm
  rw [← key, hn]
  rfl

/-- The moved piece of a track runs between the ends of the track. -/
theorem mixed_track {q : Fin (cutPieces D (straightCuts D κ 0)).card} {i : Track D}
    (hp : parent q = trackEdge i) (hs : start q = trackFrom D κ i) :
    mixedPoint D κ τ q = mixedFirst D κ τ i ∧
      mixedPoint D κ τ ((cutDiagram D _ hκ.isCuts_zero).succEdge q) = mixedLast D κ τ i := by
  refine ⟨?_, ?_⟩
  · refine (hκ.moved_track hA hp hs).1.trans ?_
    rw [hp]
    rfl
  · refine (mixedPoint_succEdge hκ hA q).trans ((hκ.moved_track hA hp hs).2.trans ?_)
    rw [hp]
    rfl

/-- Cuts whose time is zero stand still. -/
theorem mixedPoint_of_time_zero {q : Fin (cutPieces D (straightCuts D κ 0)).card}
    (h : junctionTime D τ (parent q) = 0) : mixedPoint D κ τ q = point D (parent q) (start q) := by
  rw [mixedPoint, h]
  exact congrFun (hκ.shrunkPoint_zero hA) q

variable (hτ : ∀ c, τ c ∈ Icc (0 : ℝ) 1)
include hτ

/-- Tracks begin at different points. -/
theorem mixedFirst_injective : Function.Injective (mixedFirst D κ τ) := by
  intro i j he
  have hbox : ∀ {h : CrossingEnd D} {k : Track D},
      junctionTime D τ (trackEdge k) = τ h.crossing →
      ((∀ s, trackFirst D κ s k = innerEnd κ s h) ∨ ∀ s, trackFirst D κ s k = outerEnd κ s h) →
      mixedFirst D κ τ k ∈ h.box κ := fun {h k} _ hk => by
    have ht := junctionTime_mem hτ (trackEdge k)
    rcases hk with hk | hk <;> rw [mixedFirst, hk] <;> refine h.arm_subset_box hκ.pos.le ht ?_
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have single : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → mixedFirst D κ τ i = trackFirst D κ s i →
      mixedFirst D κ τ j = trackFirst D κ s j → i = j := fun hs e e' =>
    hκ.trackFirst_injective hA hs (e.symm.trans (he.trans e'))
  rcases first_cases (τ := τ) (κ := κ) hA i with hi | ⟨h, hi, hi'⟩
  · exact single (junctionTime_mem hτ (trackEdge j)) ((hi _).trans (hi _).symm) rfl
  rcases first_cases (τ := τ) (κ := κ) hA j with hj | ⟨h', hj, hj'⟩
  · exact single (junctionTime_mem hτ (trackEdge i)) rfl ((hj _).trans (hj _).symm)
  obtain rfl : h = h' := by
    by_contra hne
    exact disjoint_left.1 (hκ.box_disjoint h h' hne) (hbox hi hi') (he ▸ hbox hj hj')
  exact single (junctionTime_mem hτ (trackEdge i)) rfl
    (congrArg (trackFirst D κ · j) (hj.trans hi.symm))

omit hA in
/-- Straight parts whose ends move at different times still lie on their segments. -/
theorem straight_mixed {e : Fin D.numEdges} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (mixedFirst D κ τ (.inl e)) (mixedLast D κ τ (.inl e))) :
    ∃ y ∈ Icc (lowEnd D κ (junctionTime D τ e) e)
      (highEnd D κ (junctionTime D τ (D.succEdge e)) e), y ∈ Icc (0 : ℝ) 1 ∧
      point D e y = z ∧ ((y = 0 ∨ y = 1) →
        z ∈ ({mixedFirst D κ τ (.inl e), mixedLast D κ τ (.inl e)} : Set (ℝ × ℝ))) := by
  obtain ⟨l₀, l₁, -, -⟩ := ends_bounds hκ (junctionTime_mem hτ e) e
  obtain ⟨-, -, r₀, r₁⟩ := ends_bounds hκ (junctionTime_mem hτ (D.succEdge e)) e
  have := hκ.lt_half
  simp only [mixedFirst, mixedLast, trackFirst, trackLast, trackEdge, Sum.elim_inl, id_eq] at hz ⊢
  rw [segment_point (by linarith)] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  refine ⟨y, hy, ⟨l₀.trans hy.1, hy.2.trans r₁⟩, rfl, ?_⟩
  rintro (rfl | rfl)
  · exact .inl (congrArg _ (le_antisymm l₀ hy.1))
  · exact .inr (congrArg _ (le_antisymm hy.2 r₁))

omit hκ hτ in
/-- An arm whose time is that of its crossing. -/
theorem mixed_arm (h : CrossingEnd D) :
    mixedFirst D κ τ (.inr h) = trackFirst D κ (τ h.crossing) (.inr h) ∧
      mixedLast D κ τ (.inr h) = trackLast D κ (τ h.crossing) (.inr h) := by
  simp only [mixedFirst, mixedLast, trackEdge, Sum.elim_inr, junctionTime_edge hA h, and_self]

/-- An arm meets a straight part at most in a common end. -/
theorem arm_straight_mixed (h : CrossingEnd D) (f : Fin D.numEdges) :
    segment ℝ (mixedFirst D κ τ (.inr h)) (mixedLast D κ τ (.inr h)) ∩
        segment ℝ (mixedFirst D κ τ (.inl f)) (mixedLast D κ τ (.inl f)) ⊆
      ({mixedFirst D κ τ (.inr h), mixedLast D κ τ (.inr h)} : Set (ℝ × ℝ)) ∩
        {mixedFirst D κ τ (.inl f), mixedLast D κ τ (.inl f)} := by
  set s := τ h.crossing
  have hs : s ∈ Icc (0 : ℝ) 1 := hτ _
  obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA h
  simp only [e₁, e₂, h.trackSegment_eq, h.trackEnds_eq]
  rintro z ⟨hz, hz'⟩
  obtain ⟨y, hy, hyI, hyz, -⟩ := straight_mixed hκ hτ hz'
  rcases eq_or_ne f h.edge with rfl | he
  · have k₁ : mixedFirst D κ τ (.inl h.edge) = trackFirst D κ s (.inl h.edge) := by
      simp [mixedFirst, trackEdge, junctionTime_edge hA h, s]
    have k₂ : mixedLast D κ τ (.inl h.edge) = trackLast D κ s (.inl h.edge) := by
      simp [mixedLast, trackEdge, junctionTime_edge hA h, s]
    rw [k₁, k₂] at hz' ⊢
    exact hκ.arm_straight hs hA h h.edge ⟨hz, hz'⟩
  rcases eq_or_ne f h.next with rfl | hn
  · -- near the corner the segment has the time of the crossing
    obtain ⟨ℓ, hu, hw, -⟩ := hκ.separates h
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := h.arm_subset_box hκ.pos.le hs hz
    obtain ⟨μ, hμ, hyμ⟩ : ∃ μ : ℝ, y = (bif h.2 then μ else 1 - μ) ∧
        z = h.corner + μ • h.outward := by
      refine ⟨bif h.2 then y else 1 - y, by cases h.2 <;> simp, ?_⟩
      rw [← h.point_next, ← hyz]
      cases h.2 <;> simp
    have hμκ : μ ≤ κ := by
      have e := congrArg ℓ (hab.trans hyμ)
      simp only [map_add, map_sub, map_smul, smul_eq_mul] at e
      refine le_of_mul_le_mul_right ?_ hw
      nlinarith [mul_nonneg ha.1 hu.le, mul_le_mul_of_nonneg_right hb.2 hw.le]
    obtain ⟨l₀, l₁, r₀, r₁⟩ := ends_bounds hκ hs h.next
    have := hκ.lt_half
    have hzs : z ∈ segment ℝ (trackFirst D κ s (.inl h.next))
        (trackLast D κ s (.inl h.next)) := by
      simp only [trackFirst, trackLast, segment_point (hκ.ends_mem hs h.next).2.1.le]
      refine ⟨y, ?_, hyz⟩
      have hj := junctionTime_next (τ := τ) hA h
      rcases hb' : h.2 <;> simp only [hb', Bool.cond_true, Bool.cond_false] at hμ hj
      · rw [hj] at hy
        exact ⟨by linarith [hy.1], hy.2⟩
      · rw [hj] at hy
        exact ⟨hy.1, by linarith [hy.2]⟩
    obtain rfl := hκ.arm_straight_next hs hA h ⟨hz, hzs⟩
    refine ⟨.inr rfl, ?_⟩
    rw [h.outerEnd_eq hA]
    have hj := junctionTime_next (τ := τ) hA h
    rcases hb' : h.2 <;> simp only [hb', Bool.cond_true, Bool.cond_false] at hj ⊢
    · exact .inr (by simp [mixedLast, trackLast, trackEdge, hj, s])
    · exact .inl (by simp [mixedFirst, trackFirst, trackEdge, hj, s])
  exact absurd (mem_segment_iff.2 ⟨y, hyI, hyz⟩)
    (disjoint_left.1 (hκ.edge_disjoint h f he hn) (h.arm_subset_box hκ.pos.le hs hz))

/-- Tracks that form no crossing meet at most in common ends. -/
theorem track_meet_mixed {i j : Track D} (hne : i ≠ j)
    (hc : ∀ c, ¬(.inl (D.overEdge c) = i ∧ .inl (D.underEdge c) = j) ∧
      ¬(.inl (D.overEdge c) = j ∧ .inl (D.underEdge c) = i)) :
    segment ℝ (mixedFirst D κ τ i) (mixedLast D κ τ i) ∩
        segment ℝ (mixedFirst D κ τ j) (mixedLast D κ τ j) ⊆
      ({mixedFirst D κ τ i, mixedLast D κ τ i} : Set (ℝ × ℝ)) ∩
        {mixedFirst D κ τ j, mixedLast D κ τ j} := by
  rcases i with e | h <;> rcases j with f | h'
  · rintro z ⟨hz, hz'⟩
    obtain ⟨y, -, hyI, hyz, hy⟩ := straight_mixed hκ hτ hz
    obtain ⟨y', -, hyI', hyz', hy'⟩ := straight_mixed hκ hτ hz'
    obtain ⟨k, k'⟩ := D.meet e f (fun h => hne (congrArg _ h))
      (fun c => ⟨fun h => (hc c).1 ⟨congrArg _ h.1, congrArg _ h.2⟩,
        fun h => (hc c).2 ⟨congrArg _ h.1, congrArg _ h.2⟩⟩)
      ⟨mem_segment_iff.2 ⟨y, hyI, hyz⟩, mem_segment_iff.2 ⟨y', hyI', hyz'⟩⟩
    refine ⟨hy ?_, hy' ?_⟩
    · exact k.imp (fun k => point_injective _ (hyz.trans (k.trans (point_zero _).symm)))
        fun k => point_injective _ (hyz.trans (k.trans (point_one _).symm))
    · exact k'.imp (fun k => point_injective _ (hyz'.trans (k.trans (point_zero _).symm)))
        fun k => point_injective _ (hyz'.trans (k.trans (point_one _).symm))
  · exact fun z hz => (arm_straight_mixed hκ hA hτ h' e ⟨hz.2, hz.1⟩).symm
  · exact arm_straight_mixed hκ hA hτ h f
  · obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA h
    obtain ⟨e₁', e₂'⟩ := mixed_arm (κ := κ) (τ := τ) hA h'
    simp only [e₁, e₂, e₁', e₂', CrossingEnd.trackSegment_eq]
    rintro z ⟨hz, hz'⟩
    exact (disjoint_left.1 (hκ.box_disjoint h h' fun e => hne (congrArg Sum.inr e))
      (h.arm_subset_box hκ.pos.le (hτ _) hz)
      (h'.arm_subset_box hκ.pos.le (hτ _) hz')).elim

omit hκ hτ in
/-- The corners of a moved crossing are those at its time. -/
theorem mixed_crossing (c : Fin D.numCrossings) :
    mixedFirst D κ τ (.inl (D.overEdge c)) = trackFirst D κ (τ c) (.inl (D.overEdge c)) ∧
      mixedLast D κ τ (.inl (D.overEdge c)) = trackLast D κ (τ c) (.inl (D.overEdge c)) ∧
      mixedFirst D κ τ (.inl (D.underEdge c)) = trackFirst D κ (τ c) (.inl (D.underEdge c)) ∧
      mixedLast D κ τ (.inl (D.underEdge c)) = trackLast D κ (τ c) (.inl (D.underEdge c)) := by
  have ho := junctionTime_edge (τ := τ) hA (.inl c, true)
  have hu := junctionTime_edge (τ := τ) hA (.inr c, true)
  simp only [CrossingEnd.edge, CrossingEnd.crossing, Sum.elim_inl, Sum.elim_inr, id_eq] at ho hu
  simp only [mixedFirst, mixedLast, trackEdge, Sum.elim_inl, id_eq, ho, hu, and_self]

/-- A moved quadrilateral meets the other tracks at most in common ends. -/
theorem quad_track_mixed {c : Fin D.numCrossings} {i : Track D} (ho : i ≠ .inl (D.overEdge c))
    (hu : i ≠ .inl (D.underEdge c)) :
    convexHull ℝ (shrunkCorners D κ (τ c) c) ∩
        segment ℝ (mixedFirst D κ τ i) (mixedLast D κ τ i) ⊆
      shrunkCorners D κ (τ c) c ∩ {mixedFirst D κ τ i, mixedLast D κ τ i} := by
  rintro z ⟨hz, hz'⟩
  rcases i with e | h
  · obtain ⟨y, -, hyI, hyz, hy⟩ := straight_mixed hκ hτ hz'
    obtain ⟨k, k'⟩ := D.quad_edge c e (fun h => ho (congrArg _ h)) (fun h => hu (congrArg _ h))
      ⟨hκ.hull_shrunk_subset (hτ c) c hz, mem_segment_iff.2 ⟨y, hyI, hyz⟩⟩
    refine ⟨?_, hy (k'.imp (fun k => point_injective _ (hyz.trans (k.trans (point_zero _).symm)))
      fun k => point_injective _ (hyz.trans (k.trans (point_one _).symm)))⟩
    rw [hκ.shrunkCorners_eq (hτ c)] at hz ⊢
    exact (hκ.isCuts (hτ c)).mem_pieceCorners_of_mem_corners hz k
  · obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA h
    rw [e₁, e₂, h.trackSegment_eq] at hz'
    rw [e₁, e₂, h.trackEnds_eq]
    rcases eq_or_ne c h.crossing with rfl | hc
    · obtain rfl := hκ.quad_arm (hτ _) h ⟨hz, hz'⟩
      exact ⟨IsThin.innerEnd_mem h, .inl rfl⟩
    · exact absurd (hκ.hull_shrunk_subset (hτ c) c hz)
        (disjoint_left.1 (hκ.quad_disjoint h c hc) (h.arm_subset_box hκ.pos.le (hτ _) hz'))

omit hA in
/-- Moved quadrilaterals meet at most in common corners. -/
theorem quad_quad_mixed {c c' : Fin D.numCrossings} (hne : c ≠ c') :
    convexHull ℝ (shrunkCorners D κ (τ c) c) ∩ convexHull ℝ (shrunkCorners D κ (τ c') c') ⊆
      shrunkCorners D κ (τ c) c ∩ shrunkCorners D κ (τ c') c' := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨k, k'⟩ := D.quad_quad c c' hne
    ⟨hκ.hull_shrunk_subset (hτ c) c hz, hκ.hull_shrunk_subset (hτ c') c' hz'⟩
  rw [hκ.shrunkCorners_eq (hτ c)] at hz ⊢
  rw [hκ.shrunkCorners_eq (hτ c')] at hz' ⊢
  exact ⟨(hκ.isCuts (hτ c)).mem_pieceCorners_of_mem_corners hz k,
    (hκ.isCuts (hτ c')).mem_pieceCorners_of_mem_corners hz' k'⟩

/-- **Positions.**  Crossings may be shrunk at times of their own. -/
theorem isPosition_mixed :
    IsPosition (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ τ) := by
  choose σ hσp hσs using hκ.exists_track
  set E := cutDiagram D _ hκ.isCuts_zero with hE
  have hσ : Function.Injective σ := fun q q' h =>
    piece_ext ((hσp q).trans ((congrArg trackEdge h).trans (hσp q').symm))
      ((hσs q).trans ((congrArg (trackFrom D κ) h).trans (hσs q').symm))
  have ho : ∀ c, σ (hκ.isCuts_zero.overPiece c) = .inl (D.overEdge c) := fun c =>
    hκ.trackFirst_injective hA (left_mem_Icc.2 zero_le_one) <|
      (hκ.moved_track hA (hσp _) (hσs _)).1.symm.trans
        (hκ.moved_track hA (hκ.isCuts_zero.parent_overPiece c) (hκ.crossing_piece c).1).1
  have hu : ∀ c, σ (hκ.isCuts_zero.underPiece c) = .inl (D.underEdge c) := fun c =>
    hκ.trackFirst_injective hA (left_mem_Icc.2 zero_le_one) <|
      (hκ.moved_track hA (hσp _) (hσs _)).1.symm.trans
        (hκ.moved_track hA (hκ.isCuts_zero.parent_underPiece c) (hκ.crossing_piece c).2).1
  suffices key : ∀ (T : Fin E.numEdges → ℝ × ℝ) (σ : Fin E.numEdges → Track D),
      (∀ q, T q = mixedFirst D κ τ (σ q)) → (∀ q, T (E.succEdge q) = mixedLast D κ τ (σ q)) →
      Function.Injective σ → (∀ c, σ (E.overEdge c) = .inl (D.overEdge c)) →
      (∀ c, σ (E.underEdge c) = .inl (D.underEdge c)) → IsPosition E T from
    key _ σ (fun q => (mixed_track hκ hA (hσp q) (hσs q)).1)
      (fun q => (mixed_track hκ hA (hσp q) (hσs q)).2) hσ ho hu
  intro T σ h₁ h₂ hσ ho hu
  have hseg : ∀ q, movedSegment E T q =
      segment ℝ (mixedFirst D κ τ (σ q)) (mixedLast D κ τ (σ q)) := fun q =>
    congrArg₂ (segment ℝ) (h₁ q) (h₂ q)
  have hcorners : ∀ c, movedCorners E T c = shrunkCorners D κ (τ c) c := fun c => by
    obtain ⟨a, b, a', b'⟩ := mixed_crossing (κ := κ) (τ := τ) hA c
    rw [movedCorners, h₂, h₂, h₁, h₁, ho, hu, a, b, a', b']
    rfl
  refine ⟨fun q q' h => hσ (mixedFirst_injective hκ hA hτ ((h₁ q).symm.trans (h.trans (h₁ q')))),
    fun c => ?_, fun q q' hne hc => ?_, fun c q hq hq' => ?_, fun c c' hne => ?_⟩
  · obtain ⟨a, b, a', b'⟩ := mixed_crossing (κ := κ) (τ := τ) hA c
    have k₁ := hκ.moved_track (t := τ c) hA (hκ.isCuts_zero.parent_overPiece c)
      (hκ.crossing_piece c).1
    have k₂ := hκ.moved_track (t := τ c) hA (hκ.isCuts_zero.parent_underPiece c)
      (hκ.crossing_piece c).2
    have h := (hκ.isPosition hA (hτ c)).crosses c
    beta_reduce at h
    rw [show E.overEdge c = hκ.isCuts_zero.overPiece c from rfl,
      show E.underEdge c = hκ.isCuts_zero.underPiece c from rfl] at h
    rw [k₁.1, k₁.2, k₂.1, k₂.2] at h
    rw [h₂, h₂, h₁, h₁, ho, hu, a, b, a', b']
    exact h
  · rw [hseg, hseg, h₂, h₂, h₁, h₁]
    exact track_meet_mixed hκ hA hτ (hσ.ne hne) fun c =>
      ⟨fun h => (hc c).1 ⟨hσ ((ho c).trans h.1), hσ ((hu c).trans h.2)⟩,
        fun h => (hc c).2 ⟨hσ ((ho c).trans h.1), hσ ((hu c).trans h.2)⟩⟩
  · rw [hseg, h₂, h₁, hcorners]
    exact quad_track_mixed hκ hA hτ (fun h => hq (hσ (h.trans (ho c).symm)))
      fun h => hq' (hσ (h.trans (hu c).symm))
  · rw [hcorners, hcorners]
    exact quad_quad_mixed hκ hτ hne

omit hκ hA hτ in
/-- A cut is no crossing. -/
theorem point_cut_mem_freeSupport {S : Fin D.numEdges → Finset ℝ} (hS : IsCuts D S)
    {e : Fin D.numEdges} {y : ℝ} (hy : y ∈ S e) : point D e y ∈ freeSupport D := by
  refine point_mem_freeSupport (hS.subset e y hy) fun c r hr hrc hyr => ?_
  subst hyr
  rcases eq_over_or_under (c := c) (hrc ▸ mem_segment_iff.2 ⟨y, hr, rfl⟩) with rfl | rfl
  · exact hS.over_notMem c ((point_injective _ hrc) ▸ hy)
  · exact hS.under_notMem c
      ((point_injective _ (hrc.trans (point_overParam c))) ▸ hy)

/-- **Free.**  The moved cuts are free points of the diagram. -/
theorem mixedPoint_mem_freeSupport (q : Fin (cutPieces D (straightCuts D κ 0)).card) :
    mixedPoint D κ τ q ∈ freeSupport D := by
  obtain ⟨i, hp, hs⟩ := hκ.exists_track q
  rw [(mixed_track hκ hA hp hs).1, mixedFirst]
  have ht := junctionTime_mem hτ (trackEdge i)
  have hfree : ∀ e y, y ∈ straightCuts D κ (junctionTime D τ (trackEdge i)) e →
      point D e y ∈ freeSupport D := fun e y => point_cut_mem_freeSupport (hκ.isCuts ht)
  rcases i with e | h
  · exact hfree e _ (by simp [straightCuts, trackEdge])
  · obtain ⟨x, _ | _⟩ := h
    · simp only [trackFirst, Bool.cond_false, CrossingEnd.outerEnd_eq (x, false) hA]
      exact hfree _ _ (by simp [straightCuts])
    · simp only [trackFirst, Bool.cond_true, CrossingEnd.innerEnd_eq]
      exact hfree _ _ (by simp [straightCuts])

end

end FloerLinks.InnerMoves
