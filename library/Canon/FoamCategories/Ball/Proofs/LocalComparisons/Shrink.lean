/-
Shrinking the crossings inside a disc as moves inside it.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.MixedTimes
import Canon.Lemmas.FloerLinks.InnerMoves.Follow
import Canon.Lemmas.FloerLinks.InnerMoves.Move

/-!
# Shrinking the crossings inside a disc

A diagram inside a disc is joined by moves there to its cut with short crossing segments inside:
its segments next to these crossings are cut at a thin size and the corners of the crossings
slide into their segments, while the crossings outside stand still.  The map of points slides the
points along the free arcs.

## Main definitions

* `FloerLinks.InnerMoves.innerTimes`: the times of the crossings.

## Main results

* `FloerLinks.InnerMoves.exists_innerChain_shrink`: the moves.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {κ t : ℝ}
  {τ : Fin D.numCrossings → ℝ}

/-- The crossings numbered from `m` on have the time `t`, the others stand still. -/
def innerTimes (D : DrawnDiagram) (m : ℕ) (t : ℝ) (c : Fin D.numCrossings) : ℝ :=
  if m ≤ (c : ℕ) then t else 0

/-- The times lie in the unit interval. -/
theorem innerTimes_mem (ht : t ∈ Icc (0 : ℝ) 1) (c : Fin D.numCrossings) :
    innerTimes D m t c ∈ Icc (0 : ℝ) 1 := by
  unfold innerTimes
  split_ifs
  exacts [ht, left_mem_Icc.2 zero_le_one]

/-- At the whole times each crossing has the time zero or one. -/
theorem innerTimes_cases (ht : t = 0 ∨ t = 1) (c : Fin D.numCrossings) :
    innerTimes D m t c = 0 ∨ innerTimes D m t c = 1 := by
  unfold innerTimes
  split_ifs
  exacts [ht, .inl rfl]

/-- The moved cuts change continuously. -/
theorem continuous_mixedPoint (q : Fin (cutPieces D (straightCuts D κ 0)).card) :
    Continuous fun t => mixedPoint D κ (innerTimes D m t) q :=
  (continuous_shrunkPoint (parent q) (start q)).comp (by
    unfold junctionTime innerTimes
    split_ifs <;> fun_prop)

/-- At the time zero nothing moves. -/
theorem mixedPoint_innerTimes_zero (hκ : IsThin D κ) (hA : CrossingsApart D) :
    mixedPoint D κ (innerTimes D m 0) = (cutDiagram D _ hκ.isCuts_zero).tail := by
  funext q
  refine mixedPoint_of_time_zero hκ hA ?_
  unfold junctionTime innerTimes
  split_ifs <;> rfl

/-- A free point is joined by free points to the start of a segment. -/
theorem exists_joinedIn_tail {x : ℝ × ℝ} (hx : x ∈ freeSupport D) :
    ∃ e, JoinedIn (freeSupport D) x (D.tail e) := by
  obtain ⟨a, ha⟩ := mem_iUnion.1 hx.1
  obtain ⟨y, hy, rfl⟩ := mem_segment_iff.1 ha
  have key : ∀ z ∈ Icc (0 : ℝ) 1, (∀ w ∈ uIcc y z, point D a w ∈ freeSupport D) →
      JoinedIn (freeSupport D) (point D a y) (point D a z) := fun z _ h =>
    (((convex_uIcc y z).isPathConnected ⟨y, left_mem_uIcc⟩).image
      AffineMap.lineMap_continuous).joinedIn _ (mem_image_of_mem _ left_mem_uIcc) _
      (mem_image_of_mem _ right_mem_uIcc) |>.mono (image_subset_iff.2 h)
  by_cases h0 : ∀ w ∈ uIcc y 0, point D a w ∈ freeSupport D
  · exact ⟨a, point_zero (D := D) a ▸ key 0 (left_mem_Icc.2 zero_le_one) h0⟩
  refine ⟨D.succEdge a, ?_⟩
  rw [D.tail_succEdge, ← point_one]
  refine key 1 (right_mem_Icc.2 zero_le_one) fun w hw => ?_
  push Not at h0
  obtain ⟨v, hv, hvfree⟩ := h0
  rw [uIcc_of_ge hy.1] at hv
  rw [uIcc_of_le hy.2] at hw
  have hcross : ∀ {w}, w ∈ Icc (0 : ℝ) 1 → point D a w ∉ freeSupport D →
      ∃ c, (a = D.overEdge c ∧ w = overParam D c) ∨ (a = D.underEdge c ∧ w = underParam D c) := by
    intro w hw hn
    have hn' : ∃ c, Placement.IsCrossPoint D c (point D a w) := by
      by_contra! hne
      exact hn ⟨point_mem_diagramSupport hw, hne⟩
    obtain ⟨c, hc⟩ := hn'
    have hX := eq_crossPt hc.1 hc.2
    rcases eq_over_or_under (c := c) (hX ▸ mem_segment_iff.2 ⟨w, hw, rfl⟩) with rfl | rfl
    · exact ⟨c, .inl ⟨rfl, point_injective _ hX⟩⟩
    · exact ⟨c, .inr ⟨rfl, point_injective _ (hX.trans (point_overParam c))⟩⟩
  by_contra hwfree
  obtain ⟨c, hc⟩ := hcross ⟨hv.1, hv.2.trans hy.2⟩ hvfree
  obtain ⟨c', hc'⟩ := hcross ⟨hy.1.trans hw.1, hw.2⟩ hwfree
  have hvw : v = w := by
    rcases hc with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases hc' with ⟨e', rfl⟩ | ⟨e', rfl⟩
    · rw [Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl c')
        (e.symm.trans e'))]
    · exact absurd (D.crossing_injective (a₁ := .inl c) (a₂ := .inr c') (e.symm.trans e'))
        (by simp)
    · exact absurd (D.crossing_injective (a₁ := .inr c) (a₂ := .inl c') (e.symm.trans e'))
        (by simp)
    · rw [Sum.inr_injective (D.crossing_injective (a₁ := .inr c) (a₂ := .inr c')
        (e.symm.trans e'))]
  have hyv : v = y := le_antisymm hv.2 (hvw ▸ hw.1)
  exact hvfree (hyv ▸ hx)

section

variable (hκ : IsThin D κ) (hA : CrossingsApart D)
include hκ hA

/-- The track of the piece around a crossing is its straight part. -/
theorem track_crossing {c : Fin D.numCrossings} {i : Track D} :
    (trackEdge i = D.overEdge c → trackFrom D κ i = start (hκ.isCuts_zero.overPiece c) →
      i = .inl (D.overEdge c)) ∧
    (trackEdge i = D.underEdge c → trackFrom D κ i = start (hκ.isCuts_zero.underPiece c) →
      i = .inl (D.underEdge c)) := by
  constructor <;> intro hp hs <;>
    refine hκ.trackFirst_injective hA (left_mem_Icc.2 zero_le_one) ?_
  · exact ((hκ.moved_track hA ((hκ.isCuts_zero.parent_overPiece c).trans hp.symm)
        hs.symm).1.symm).trans
      (hκ.moved_track hA (hκ.isCuts_zero.parent_overPiece c) (hκ.crossing_piece c).1).1
  · exact ((hκ.moved_track hA ((hκ.isCuts_zero.parent_underPiece c).trans hp.symm)
        hs.symm).1.symm).trans
      (hκ.moved_track hA (hκ.isCuts_zero.parent_underPiece c) (hκ.crossing_piece c).2).1

variable (h01 : ∀ c, τ c = 0 ∨ τ c = 1)
include h01

omit hκ in
/-- With whole times a segment begins with its straight part or with an arm. -/
theorem exists_track_first (a : Fin D.numEdges) :
    lowEnd D κ (junctionTime D τ a) a = 0 ∨ ∃ h : CrossingEnd D,
      ((h.next = a ∧ τ h.crossing = 1) ∨ (h.edge = a ∧ τ h.crossing = 0)) ∧
      mixedFirst D κ τ (.inr h) = D.tail a ∧
      mixedLast D κ τ (.inr h) = point D a (lowEnd D κ (junctionTime D τ a) a) := by
  refine or_iff_not_imp_left.2 fun hl => ?_
  by_cases ha : D.IsPlain a
  · obtain ⟨x, hx⟩ := exists_end_of_not_isPlain (e := D.succEdge.symm a) fun hp =>
      hl (by simp [lowEnd, ha, hp])
    have hn : CrossingEnd.next (D := D) (x, true) = a := by
      simp [CrossingEnd.next, CrossingEnd.edge, hx]
    have hJ : junctionTime D τ a = τ (CrossingEnd.crossing (D := D) (x, true)) :=
      hn ▸ junctionTime_next hA (x, true)
    have h1 : τ (CrossingEnd.crossing (D := D) (x, true)) = 1 := (h01 _).resolve_left fun h0 =>
      hl (by
        have := CrossingEnd.end_next (κ := κ) (t := junctionTime D τ a) (D := D) (x, true) hA
        simp only [hn, Bool.cond_true] at this
        rw [this, hJ, h0, zero_mul])
    obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA (x, true)
    refine ⟨(x, true), .inl ⟨hn, h1⟩, ?_, ?_⟩
    · rw [e₁, h1]
      simpa [trackFirst, innerEnd, hn] using (CrossingEnd.next_spec (D := D) (x, true)).symm
    · rw [e₂, hJ]
      simp only [trackLast, Bool.cond_true]
      rw [CrossingEnd.outerEnd_eq (x, true) hA, hn]
      rfl
  · obtain ⟨x, rfl⟩ := exists_end_of_not_isPlain ha
    have hJ : junctionTime D τ (CrossingEnd.edge (D := D) (x, false)) =
        τ (CrossingEnd.crossing (D := D) (x, false)) := (junctionTime_edge hA _).1
    have h0 : τ (CrossingEnd.crossing (D := D) (x, false)) = 0 := (h01 _).resolve_right fun h1 =>
      hl (by
        change lowEnd D κ (junctionTime D τ (CrossingEnd.edge (D := D) (x, false)))
          (CrossingEnd.edge (D := D) (x, false)) = 0
        rw [hJ, h1]
        simp [lowEnd, CrossingEnd.not_isPlain_edge (D := D) (x, false)])
    obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA (x, false)
    refine ⟨(x, false), .inr ⟨rfl, h0⟩, ?_, ?_⟩
    · rw [e₁, h0]
      simp [trackFirst, outerEnd, CrossingEnd.corner, CrossingEnd.edge]
    · rw [e₂]
      change _ = point D (CrossingEnd.edge (D := D) (x, false))
        (lowEnd D κ (junctionTime D τ (CrossingEnd.edge (D := D) (x, false)))
          (CrossingEnd.edge (D := D) (x, false)))
      rw [hJ]
      simp only [trackLast, Bool.cond_false]
      rw [CrossingEnd.innerEnd_eq]
      rfl

omit hκ in
/-- With whole times a segment ends with its straight part or with an arm. -/
theorem exists_track_last (a : Fin D.numEdges) :
    highEnd D κ (junctionTime D τ (D.succEdge a)) a = 1 ∨ ∃ h : CrossingEnd D,
      ((h.next = a ∧ τ h.crossing = 1) ∨ (h.edge = a ∧ τ h.crossing = 0)) ∧
      mixedFirst D κ τ (.inr h) = point D a (highEnd D κ (junctionTime D τ (D.succEdge a)) a) ∧
      mixedLast D κ τ (.inr h) = D.head a := by
  refine or_iff_not_imp_left.2 fun hl => ?_
  by_cases ha : D.IsPlain a
  · obtain ⟨x, hx⟩ := exists_end_of_not_isPlain (e := D.succEdge a) fun hp =>
      hl (by simp [highEnd, ha, hp])
    have hn : CrossingEnd.next (D := D) (x, false) = a := by
      simp [CrossingEnd.next, CrossingEnd.edge, hx]
    have hJ : junctionTime D τ (D.succEdge a) = τ (CrossingEnd.crossing (D := D) (x, false)) :=
      hn ▸ junctionTime_next hA (x, false)
    have h1 : τ (CrossingEnd.crossing (D := D) (x, false)) = 1 := (h01 _).resolve_left fun h0 =>
      hl (by
        have := CrossingEnd.end_next (κ := κ) (t := junctionTime D τ (D.succEdge a))
          (D := D) (x, false) hA
        simp only [hn, Bool.cond_false] at this
        rw [this, hJ, h0, zero_mul, sub_zero])
    obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA (x, false)
    refine ⟨(x, false), .inl ⟨hn, h1⟩, ?_, ?_⟩
    · rw [e₁, hJ]
      simp only [trackFirst, Bool.cond_false]
      rw [CrossingEnd.outerEnd_eq (x, false) hA, hn]
      rfl
    · rw [e₂, h1]
      simpa [trackLast, innerEnd, hn] using (CrossingEnd.next_spec (D := D) (x, false)).symm
  · obtain ⟨x, rfl⟩ := exists_end_of_not_isPlain ha
    have hJ : junctionTime D τ (D.succEdge (CrossingEnd.edge (D := D) (x, true))) =
        τ (CrossingEnd.crossing (D := D) (x, true)) := (junctionTime_edge hA _).2
    have h0 : τ (CrossingEnd.crossing (D := D) (x, true)) = 0 := (h01 _).resolve_right fun h1 =>
      hl (by
        change highEnd D κ (junctionTime D τ (D.succEdge (CrossingEnd.edge (D := D) (x, true))))
          (CrossingEnd.edge (D := D) (x, true)) = 1
        rw [hJ, h1]
        simp [highEnd, CrossingEnd.not_isPlain_edge (D := D) (x, true)])
    obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA (x, true)
    refine ⟨(x, true), .inr ⟨rfl, h0⟩, ?_, ?_⟩
    · rw [e₁]
      change _ = point D (CrossingEnd.edge (D := D) (x, true))
        (highEnd D κ (junctionTime D τ (D.succEdge (CrossingEnd.edge (D := D) (x, true))))
          (CrossingEnd.edge (D := D) (x, true)))
      rw [hJ]
      simp only [trackFirst, Bool.cond_true]
      rw [CrossingEnd.innerEnd_eq]
      rfl
    · rw [e₂, h0]
      simp [trackLast, outerEnd, CrossingEnd.corner, CrossingEnd.edge]

/-- With whole times every segment starts where a moved piece does. -/
theorem exists_mixedPoint_eq_tail (a : Fin D.numEdges) :
    ∃ q, mixedPoint D κ τ q = D.tail a := by
  obtain ⟨i, hi⟩ : ∃ i, mixedFirst D κ τ i = D.tail a := by
    rcases exists_track_first (κ := κ) hA h01 a with h | ⟨h, -, e, -⟩
    · exact ⟨.inl a, by simp [mixedFirst, trackFirst, trackEdge, h]⟩
    · exact ⟨_, e⟩
  obtain ⟨q, hp, hs⟩ := hκ.exists_piece_track i
  exact ⟨q, (mixed_track hκ hA hp hs).1.trans hi⟩

/-- With whole times every moved piece lies on a segment, the straight part on its own. -/
theorem mixedSegment_subset (i : Track D) : ∃ a, (∀ e, i = .inl e → a = e) ∧
    segment ℝ (mixedFirst D κ τ i) (mixedLast D κ τ i) ⊆ segment ℝ (D.tail a) (D.head a) := by
  have hτ : ∀ c, τ c ∈ Icc (0 : ℝ) 1 := fun c => by rcases h01 c with h | h <;> simp [h]
  rcases i with e | h
  · refine ⟨e, fun _ h => Sum.inl_injective h, fun z hz => ?_⟩
    obtain ⟨y, -, hyI, hyz, -⟩ := straight_mixed hκ hτ hz
    exact mem_segment_iff.2 ⟨y, hyI, hyz⟩
  obtain ⟨e₁, e₂⟩ := mixed_arm (κ := κ) (τ := τ) hA h
  rw [e₁, e₂]
  rcases h01 h.crossing with h0 | h1
  · refine ⟨h.edge, fun _ h => absurd h Sum.inr_ne_inl, ?_⟩
    obtain ⟨q, hp, hs⟩ := hκ.exists_piece_track (.inr h)
    obtain ⟨k₁, k₂⟩ := hκ.moved_track (t := 0) hA hp hs
    have k := hκ.shrunkPoint_zero hA
    rw [h0, ← k₁, ← k₂]
    rw [show shrunkPoint D κ 0 (parent q) (start q) = point D (parent q) (start q) from
        congrFun k q,
      show shrunkPoint D κ 0 (parent ((cutDiagram D _ hκ.isCuts_zero).succEdge q))
        (start ((cutDiagram D _ hκ.isCuts_zero).succEdge q)) = point D (parent q) (stop q) from
        (congrFun k _).trans ((cutDiagram D _ hκ.isCuts_zero).tail_succEdge q)]
    refine (convex_segment _ _).segment_subset ?_ ?_ <;>
      refine mem_segment_iff.2 ⟨_, hκ.isCuts_zero.Icc_subset q ?_, congrArg (point D · _) hp.symm⟩
    exacts [left_mem_Icc.2 (hκ.isCuts_zero.piece_spec q).2.2.2.2.1.le,
      right_mem_Icc.2 (hκ.isCuts_zero.piece_spec q).2.2.2.2.1.le]
  · refine ⟨h.next, fun _ h => absurd h Sum.inr_ne_inl, ?_⟩
    obtain ⟨a, b, ha, hab, hb, e, e'⟩ := hκ.exists_target_params (.inr h)
    rw [h1, e, e']
    exact (convex_segment _ _).segment_subset
      (mem_segment_iff.2 ⟨a, ⟨ha, by linarith⟩, rfl⟩)
      (mem_segment_iff.2 ⟨b, ⟨by linarith, hb⟩, rfl⟩)

/-- With whole times the moved pieces cover the diagram. -/
theorem exists_mem_mixedSegment {z : ℝ × ℝ} (hz : z ∈ diagramSupport D) :
    ∃ q, z ∈ movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ τ) q := by
  have hτ : ∀ c, τ c ∈ Icc (0 : ℝ) 1 := fun c => by rcases h01 c with h | h <;> simp [h]
  obtain ⟨a, ha⟩ := mem_iUnion.1 hz
  obtain ⟨y, hy, rfl⟩ := mem_segment_iff.1 ha
  suffices ∃ i, point D a y ∈ segment ℝ (mixedFirst D κ τ i) (mixedLast D κ τ i) by
    obtain ⟨i, hi⟩ := this
    obtain ⟨q, hp, hs⟩ := hκ.exists_piece_track i
    obtain ⟨e₁, e₂⟩ := mixed_track (τ := τ) hκ hA hp hs
    refine ⟨q, ?_⟩
    unfold movedSegment
    rw [e₁, e₂]
    exact hi
  obtain ⟨l₀, l₁, -, -⟩ := ends_bounds hκ (junctionTime_mem hτ a) a
  obtain ⟨-, -, r₀, r₁⟩ := ends_bounds hκ (junctionTime_mem hτ (D.succEdge a)) a
  have := hκ.lt_half
  rcases lt_or_ge y (lowEnd D κ (junctionTime D τ a) a) with hlo | hlo
  · obtain ⟨h, -, e, e'⟩ := (exists_track_first (κ := κ) hA h01 a).resolve_left fun h => by
      linarith [hy.1]
    refine ⟨.inr h, ?_⟩
    rw [e, e', ← point_zero, segment_point l₀]
    exact mem_image_of_mem _ ⟨hy.1, hlo.le⟩
  rcases lt_or_ge (highEnd D κ (junctionTime D τ (D.succEdge a)) a) y with hhi | hhi
  · obtain ⟨h, -, e, e'⟩ := (exists_track_last (κ := κ) hA h01 a).resolve_left fun h => by
      linarith [hy.2]
    refine ⟨.inr h, ?_⟩
    rw [e, e', ← point_one, segment_point r₁]
    exact mem_image_of_mem _ ⟨hhi.le, hy.2⟩
  refine ⟨.inl a, ?_⟩
  simp only [mixedFirst, mixedLast, trackFirst, trackLast, trackEdge, Sum.elim_inl, id_eq]
  rw [segment_point (by linarith)]
  exact mem_image_of_mem _ ⟨hlo, hhi⟩

/-- The crossing lies on its two moved pieces, and each on its segment. -/
theorem crossPt_mem_moved (c : Fin D.numCrossings) :
    let E := cutDiagram D _ hκ.isCuts_zero
    (crossPt D c ∈ movedSegment E (mixedPoint D κ τ) (hκ.isCuts_zero.overPiece c) ∧
      crossPt D c ∈ movedSegment E (mixedPoint D κ τ) (hκ.isCuts_zero.underPiece c)) ∧
    movedSegment E (mixedPoint D κ τ) (hκ.isCuts_zero.overPiece c) ⊆
      segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∧
    movedSegment E (mixedPoint D κ τ) (hκ.isCuts_zero.underPiece c) ⊆
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := by
  intro E
  have hτ : τ c ∈ Icc (0 : ℝ) 1 := by rcases h01 c with h | h <;> simp [h]
  obtain ⟨a, b, a', b'⟩ := mixed_crossing (κ := κ) (τ := τ) hA c
  obtain ⟨o₁, o₂⟩ := mixed_track (τ := τ) (i := .inl (D.overEdge c)) hκ hA
    (hκ.isCuts_zero.parent_overPiece c) (hκ.crossing_piece c).1
  obtain ⟨u₁, u₂⟩ := mixed_track (τ := τ) (i := .inl (D.underEdge c)) hκ hA
    (hκ.isCuts_zero.parent_underPiece c) (hκ.crossing_piece c).2
  unfold movedSegment
  rw [o₁, o₂, u₁, u₂, a, b, a', b']
  refine ⟨⟨?_, ?_⟩, hκ.straight_subset hτ _, hκ.straight_subset hτ _⟩
  · simp only [trackFirst, trackLast, segment_point (hκ.ends_mem hτ _).2.1.le]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self (hκ.param_mem_straight hτ (.inl c, true)))
  · simp only [trackFirst, trackLast, segment_point (hκ.ends_mem hτ _).2.1.le]
    exact ⟨_, Ioo_subset_Icc_self (hκ.param_mem_straight hτ (.inr c, true)),
      (point_overParam c).symm⟩

/-- A map carrying moved pieces onto moved pieces keeps the free points. -/
theorem mapsTo_freeSupport {τ' : Fin D.numCrossings → ℝ} (h01' : ∀ c, τ' c = 0 ∨ τ' c = 1)
    (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∀ q, MapsTo g (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ τ) q)
      (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ τ') q))
    (hg' : ∀ q, MapsTo g.symm (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ τ') q)
      (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ τ) q)) :
    MapsTo g (freeSupport D) (freeSupport D) := by
  intro x hx
  obtain ⟨q, hq⟩ := exists_mem_mixedSegment hκ hA h01 hx.1
  refine ⟨?_, fun c hc => hx.2 c ?_⟩
  · obtain ⟨i, hp, hs⟩ := hκ.exists_track q
    obtain ⟨a, -, ha⟩ := mixedSegment_subset hκ hA h01' i
    obtain ⟨e₁, e₂⟩ := mixed_track (τ := τ') hκ hA hp hs
    have h := hg q hq
    unfold movedSegment at h
    rw [e₁, e₂] at h
    exact mem_iUnion.2 ⟨a, ha h⟩
  · obtain ⟨⟨k₁, k₂⟩, -⟩ := crossPt_mem_moved hκ hA h01' c
    obtain ⟨-, s₁, s₂⟩ := crossPt_mem_moved hκ hA h01 c
    rw [← eq_crossPt hc.1 hc.2] at k₁ k₂
    have e₁ := hg' _ k₁
    have e₂ := hg' _ k₂
    rw [g.symm_apply_apply] at e₁ e₂
    exact ⟨s₁ e₁, s₂ e₂⟩

end

/-- An end of a crossing inside, with the segments there. -/
theorem IsInner.end_spec (H : IsInner D U m) (h : CrossingEnd D) :
    (InDisc D U h.edge ↔ m ≤ (h.crossing : ℕ)) ∧
      (m ≤ (h.crossing : ℕ) → h.corner ∈ interior U ∧ InDisc D U h.next) := by
  refine ⟨?_, fun hc => ?_⟩
  · obtain ⟨c | c, b⟩ := h
    exacts [(H.inDisc_crossing c).1, (H.inDisc_crossing c).2]
  have hi := H.corners_mem _ hc h.corner_mem_corners
  refine ⟨hi, by_contra fun hn => H.notMem_interior hn ?_ hi⟩
  have hs := h.next_spec
  cases hb : h.2 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at hs <;> rw [← hs]
  exacts [right_mem_segment ℝ _ _, left_mem_segment ℝ _ _]

/-- **Inside.**  While the crossings inside shrink, the cuts move inside the disc. -/
theorem movesInside_mixed (H : IsInner D U m) (hκ : IsThin D κ) (ht : t ∈ Icc (0 : ℝ) 1) :
    MovesInside D U hκ.isCuts_zero (mixedPoint D κ (innerTimes D m t)) where
  position := isPosition_mixed hκ H.apart (innerTimes_mem ht)
  mem q := by
    obtain ⟨i, hp, hs⟩ := hκ.exists_track q
    have hstill : junctionTime D (innerTimes D m t) (parent q) = 0 →
        mixedPoint D κ (innerTimes D m t) q = point D (parent q) (start q) :=
      mixedPoint_of_time_zero hκ H.apart
    rcases first_cases (τ := innerTimes D m t) (κ := κ) H.apart i with hi | ⟨h, hJ, hi⟩
    · refine .inr ((mixed_track hκ H.apart hp hs).1.trans ((hi _).trans ?_))
      rw [← (hκ.moved_track H.apart hp hs).1]
      exact congrFun (hκ.shrunkPoint_zero H.apart) q
    rw [← hp] at hJ
    by_cases hc : m ≤ (h.crossing : ℕ)
    swap
    · exact .inr (hstill (hJ.trans (if_neg hc)))
    left
    obtain ⟨hcor, hnext⟩ := (H.end_spec h).2 hc
    have hJ' : junctionTime D (innerTimes D m t) (parent q) = t := hJ.trans (if_pos hc)
    rw [(mixed_track hκ H.apart hp hs).1, mixedFirst, ← hp, hJ']
    have hb : t * κ < 1 ∧ (1 - t) * κ < 1 ∧ 0 ≤ t * κ ∧ 0 ≤ (1 - t) * κ := by
      have := hκ.lt_half
      have := hκ.pos
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]
    rcases hi with hi | hi <;> rw [hi]
    · refine H.strictConvex.convex.interior.segment_subset hcor
        (H.corners_mem _ hc h.corner_sub_inward_mem.1) ?_
      refine ⟨1 - (1 - t) * κ, (1 - t) * κ, by linarith, hb.2.2.2, by ring, ?_⟩
      simp only [innerEnd]
      module
    · rw [outerEnd, ← h.point_next]
      rcases hb.2.2.1.eq_or_lt with h0 | h0
      · rw [← h0, h.point_next, zero_smul, add_zero]
        exact hcor
      refine H.point_mem_interior hnext ?_
      cases h.2 <;> simp only [Bool.cond_true, Bool.cond_false]
      exacts [⟨by linarith, by linarith⟩, ⟨h0, hb.1⟩]
  still q hq := by
    have key : ∀ e, D.tail e ∈ segment ℝ (D.tail (parent q)) (D.head (parent q)) →
        junctionTime D (innerTimes D m t) e = 0 := fun e he => by
      by_contra h0
      obtain ⟨h, hc, hτ⟩ := exists_of_junctionTime_ne h0
      have hm : m ≤ (h.crossing : ℕ) := by_contra fun hn =>
        h0 (hτ.symm.trans (if_neg hn))
      exact H.notMem_interior hq he (hc ▸ ((H.end_spec h).2 hm).1)
    refine ⟨mixedPoint_of_time_zero hκ H.apart (key _ (left_mem_segment ℝ _ _)), ?_⟩
    rw [mixedPoint_succEdge hκ H.apart,
      key _ (D.tail_succEdge (parent q) ▸ right_mem_segment ℝ _ _)]
    exact (congrFun (hκ.shrunkPoint_zero H.apart) _).trans
      ((cutDiagram D _ hκ.isCuts_zero).tail_succEdge q)

/-- With the crossings inside at their old size the ends of the moved pieces, joined again
outside, are those of a subdivision of the diagram. -/
theorem exists_subdivision_data (H : IsInner D U m) (hκ : IsThin D κ)
    (M : MovesInside D U hκ.isCuts_zero (mixedPoint D κ (innerTimes D m 1)))
    (A B : Fin (cutPieces D (innerCuts D U (straightCuts D κ 0))).card → ℝ × ℝ)
    (hA₀ : ∀ P, A P = coarse U hκ.isCuts_zero (mixedPoint D κ (innerTimes D m 1)) P)
    (hB₀ : ∀ P, B P = coarse U hκ.isCuts_zero (mixedPoint D κ (innerTimes D m 1))
      ((cutDiagram D _ (isCuts_innerCuts (U := U) hκ.isCuts_zero)).succEdge P)) :
    ∃ p : Fin (cutPieces D (innerCuts D U (straightCuts D κ 0))).card → Fin D.numEdges,
      (∀ P, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ A P = point D (p P) a ∧ B P = point D (p P) b) ∧
      (∀ a, ∃ P, p P = a ∧ A P = D.tail a) ∧ (∀ a, ∃ P, p P = a ∧ B P = D.head a) ∧
      ∀ c, (p ((isCuts_innerCuts (U := U) hκ.isCuts_zero).overPiece c) = D.overEdge c ∧
          A ((isCuts_innerCuts (U := U) hκ.isCuts_zero).overPiece c) = D.tail (D.overEdge c) ∧
          B ((isCuts_innerCuts (U := U) hκ.isCuts_zero).overPiece c) = D.head (D.overEdge c)) ∧
        p ((isCuts_innerCuts (U := U) hκ.isCuts_zero).underPiece c) = D.underEdge c ∧
          A ((isCuts_innerCuts (U := U) hκ.isCuts_zero).underPiece c) = D.tail (D.underEdge c) ∧
          B ((isCuts_innerCuts (U := U) hκ.isCuts_zero).underPiece c) =
            D.head (D.underEdge c) := by
  classical
  set τ := innerTimes D m 1 with hτdef
  have hA := H.apart
  have hS := hκ.isCuts_zero
  have hC := isCuts_innerCuts (U := U) hS
  have h01 : ∀ c, τ c = 0 ∨ τ c = 1 := innerTimes_cases (.inr rfl)
  have hτ : ∀ c, τ c ∈ Icc (0 : ℝ) 1 := innerTimes_mem (right_mem_Icc.2 zero_le_one)
  choose σ hσp hσs using hκ.exists_track
  let q : Fin (cutPieces D (innerCuts D U (straightCuts D κ 0))).card →
      Fin (cutPieces D (straightCuts D κ 0)).card := fun P =>
    pieceFrom (parent P) (start P) (innerCuts_subset hS _ (hC.piece_spec P).1)
      (hC.piece_spec P).2.2.1.ne
  let p : Fin (cutPieces D (innerCuts D U (straightCuts D κ 0))).card → Fin D.numEdges := fun P =>
    if InDisc D U (parent P) then trackTarget (σ (q P)) else parent P
  have hqp : ∀ P, parent (q P) = parent P := fun P => parent_pieceFrom ..
  have hqs : ∀ P, start (q P) = start P := fun P => start_pieceFrom ..
  have hin : ∀ {P}, InDisc D U (parent P) → A P = mixedFirst D κ τ (σ (q P)) ∧
      B P = mixedLast D κ τ (σ (q P)) := fun {P} hP => by
    obtain ⟨-, r, hp, hs, -, e₁, e₂⟩ := (M.segment_cases P).resolve_right fun h => h.1 hP
    obtain rfl : r = q P := piece_ext (hp.trans (hqp P).symm) (hs.trans (hqs P).symm)
    exact ⟨(hA₀ P).trans (e₁.trans (mixed_track hκ hA (hσp _) (hσs _)).1),
      (hB₀ P).trans (e₂.trans (mixed_track hκ hA (hσp _) (hσs _)).2)⟩
  have hout : ∀ {P}, ¬InDisc D U (parent P) → A P = D.tail (parent P) ∧
      B P = D.head (parent P) := fun {P} hP => by
    obtain ⟨-, e₁, e₂⟩ := (M.segment_cases P).resolve_left fun h => hP h.1
    obtain ⟨h0, h1⟩ := innerCuts_ends hS hP
    exact ⟨(hA₀ P).trans (e₁.trans (by rw [h0, point_zero])),
      (hB₀ P).trans (e₂.trans (by rw [h1, point_one]))⟩
  -- the piece of a track in the disc
  have hpiece : ∀ i, InDisc D U (trackEdge i) → ∃ P, InDisc D U (parent P) ∧ σ (q P) = i := by
    intro i hi
    obtain ⟨r, hp, hs⟩ := hκ.exists_piece_track i
    obtain ⟨hm, -, h1, -⟩ := hS.piece_spec r
    have hm' : start r ∈ innerCuts D U (straightCuts D κ 0) (parent r) := by
      rwa [innerCuts_of_inDisc (hp ▸ hi)]
    refine ⟨pieceFrom (parent r) (start r) hm' h1.ne, by rw [parent_pieceFrom, hp]; exact hi, ?_⟩
    have hr : q (pieceFrom (parent r) (start r) hm' h1.ne) = r :=
      piece_ext (by rw [hqp, parent_pieceFrom]) (by rw [hqs, start_pieceFrom])
    rw [hr]
    exact hκ.trackFirst_injective hA (left_mem_Icc.2 zero_le_one)
      ((hκ.moved_track hA (hσp r) (hσs r)).1.symm.trans (hκ.moved_track hA hp hs).1)
  have hparams : ∀ P, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      A P = point D (p P) a ∧ B P = point D (p P) b := by
    intro P
    by_cases hP : InDisc D U (parent P)
    swap
    · obtain ⟨e₁, e₂⟩ := hout hP
      exact ⟨0, 1, le_rfl, zero_lt_one, le_rfl, by simp [p, hP, e₁], by simp [p, hP, e₂]⟩
    obtain ⟨e₁, e₂⟩ := hin hP
    have hi : InDisc D U (trackEdge (σ (q P))) := (hσp (q P)).symm.trans (hqp P) ▸ hP
    simp only [p, hP, if_true, e₁, e₂]
    generalize σ (q P) = i at hi
    rcases i with e | h
    · obtain ⟨l₀, l₁, -, -⟩ := ends_bounds hκ (junctionTime_mem hτ e) e
      obtain ⟨-, -, r₀, r₁⟩ := ends_bounds hκ (junctionTime_mem hτ (D.succEdge e)) e
      exact ⟨_, _, l₀, by linarith [hκ.lt_half], r₁, rfl, rfl⟩
    · obtain ⟨f₁, f₂⟩ := mixed_arm (κ := κ) (τ := τ) hA h
      have h1 : τ h.crossing = 1 := if_pos ((H.end_spec h).1.1 hi)
      rw [f₁, f₂, h1]
      exact hκ.exists_target_params (.inr h)
  have hend : ∀ {a : Fin D.numEdges}, ¬InDisc D U a →
      ∃ P, p P = a ∧ A P = D.tail a ∧ B P = D.head a := fun {a} ha => by
    set P := pieceFrom a 0 (hC.zero_mem a) zero_ne_one
    have hP : parent P = a := parent_pieceFrom ..
    obtain ⟨e₁, e₂⟩ := hout (P := P) (hP.symm ▸ ha)
    exact ⟨P, by simp [p, hP, ha], hP ▸ e₁, hP ▸ e₂⟩
  have harm : ∀ {a h}, InDisc D U a →
      (CrossingEnd.next h = a ∧ τ (CrossingEnd.crossing h) = 1) ∨
        (CrossingEnd.edge h = a ∧ τ (CrossingEnd.crossing h) = 0) →
      InDisc D U (trackEdge (.inr h)) ∧ trackTarget (.inr h) = a := by
    intro a h ha hh
    rcases hh with ⟨hn, h1⟩ | ⟨he, h0⟩
    · have hm : m ≤ (h.crossing : ℕ) := by_contra fun hn' =>
        zero_ne_one ((if_neg hn').symm.trans h1)
      exact ⟨(H.end_spec h).1.2 hm, hn⟩
    · exact absurd ((if_pos ((H.end_spec h).1.1 (he ▸ ha))).symm.trans h0) one_ne_zero
  refine ⟨p, hparams, fun a => ?_, fun a => ?_, fun c => ⟨?_, ?_⟩⟩
  · by_cases ha : InDisc D U a
    · obtain ⟨i, hi, hit, hia⟩ : ∃ i, InDisc D U (trackEdge i) ∧ trackTarget i = a ∧
          mixedFirst D κ τ i = D.tail a := by
        rcases exists_track_first (κ := κ) hA h01 a with h | ⟨h, hh, e, -⟩
        · exact ⟨.inl a, ha, rfl, by simp [mixedFirst, trackFirst, trackEdge, h]⟩
        · exact ⟨_, (harm ha hh).1, (harm ha hh).2, e⟩
      obtain ⟨P, hP, rfl⟩ := hpiece i hi
      exact ⟨P, by simp [p, hP, hit], (hin hP).1.trans hia⟩
    · obtain ⟨P, hP, e, -⟩ := hend ha
      exact ⟨P, hP, e⟩
  · by_cases ha : InDisc D U a
    · obtain ⟨i, hi, hit, hia⟩ : ∃ i, InDisc D U (trackEdge i) ∧ trackTarget i = a ∧
          mixedLast D κ τ i = D.head a := by
        rcases exists_track_last (κ := κ) hA h01 a with h | ⟨h, hh, -, e⟩
        · exact ⟨.inl a, ha, rfl, by simp [mixedLast, trackLast, trackEdge, h]⟩
        · exact ⟨_, (harm ha hh).1, (harm ha hh).2, e⟩
      obtain ⟨P, hP, rfl⟩ := hpiece i hi
      exact ⟨P, by simp [p, hP, hit], (hin hP).2.trans hia⟩
    · obtain ⟨P, hP, -, e⟩ := hend ha
      exact ⟨P, hP, e⟩
  · have hpar := hC.parent_overPiece c
    by_cases hc : InDisc D U (D.overEdge c)
    · have hP : InDisc D U (parent (hC.overPiece c)) := hpar.symm ▸ hc
      obtain ⟨-, r, hp, hs, hl, -⟩ := (M.segment_cases (hC.overPiece c)).resolve_right
        fun h => h.1 hP
      have hr : r = q (hC.overPiece c) := piece_ext (hp.trans (hqp _).symm) (hs.trans (hqs _).symm)
      have ho := (crossing_piece hS (c := c) hp hs hl).1.2 rfl
      have hi : σ (q (hC.overPiece c)) = .inl (D.overEdge c) :=
        (track_crossing hκ hA).1 ((hσp _).symm.trans (by rw [hqp, hpar]))
          ((hσs _).symm.trans (congrArg start (hr.symm.trans ho.symm)))
      obtain ⟨e₁, e₂⟩ := hin hP
      have h1 : τ c = 1 := if_pos ((H.inDisc_crossing c).1.1 hc)
      obtain ⟨a, b, -, -⟩ := mixed_crossing (κ := κ) (τ := τ) hA c
      rw [hi, a, h1] at e₁
      rw [hi, b, h1] at e₂
      refine ⟨by simp [p, hi, trackTarget], e₁.trans ?_, e₂.trans ?_⟩
      · simp [trackFirst, lowEnd, show ¬D.IsPlain (D.overEdge c) from fun h => (h c).1 rfl]
      · simp [trackLast, highEnd, show ¬D.IsPlain (D.overEdge c) from fun h => (h c).1 rfl]
    · obtain ⟨e₁, e₂⟩ := hout (P := hC.overPiece c) (hpar.symm ▸ hc)
      exact ⟨by simp [p, hpar, hc], hpar ▸ e₁, hpar ▸ e₂⟩
  · have hpar := hC.parent_underPiece c
    by_cases hc : InDisc D U (D.underEdge c)
    · have hP : InDisc D U (parent (hC.underPiece c)) := hpar.symm ▸ hc
      obtain ⟨-, r, hp, hs, hl, -⟩ := (M.segment_cases (hC.underPiece c)).resolve_right
        fun h => h.1 hP
      have hr : r = q (hC.underPiece c) := piece_ext (hp.trans (hqp _).symm) (hs.trans (hqs _).symm)
      have ho := (crossing_piece hS (c := c) hp hs hl).2.2 rfl
      have hi : σ (q (hC.underPiece c)) = .inl (D.underEdge c) :=
        (track_crossing hκ hA).2 ((hσp _).symm.trans (by rw [hqp, hpar]))
          ((hσs _).symm.trans (congrArg start (hr.symm.trans ho.symm)))
      obtain ⟨e₁, e₂⟩ := hin hP
      have h1 : τ c = 1 := if_pos ((H.inDisc_crossing c).2.1 hc)
      obtain ⟨-, -, a, b⟩ := mixed_crossing (κ := κ) (τ := τ) hA c
      rw [hi, a, h1] at e₁
      rw [hi, b, h1] at e₂
      refine ⟨by simp [p, hi, trackTarget], e₁.trans ?_, e₂.trans ?_⟩
      · simp [trackFirst, lowEnd, show ¬D.IsPlain (D.underEdge c) from fun h => (h c).2 rfl]
      · simp [trackLast, highEnd, show ¬D.IsPlain (D.underEdge c) from fun h => (h c).2 rfl]
    · obtain ⟨e₁, e₂⟩ := hout (P := hC.underPiece c) (hpar.symm ▸ hc)
      exact ⟨by simp [p, hpar, hc], hpar ▸ e₁, hpar ▸ e₂⟩

/-- With the crossings inside at their old size the moved pieces, joined again outside, subdivide
the diagram. -/
theorem exists_isSegmentSubdivision_mixed (H : IsInner D U m) (hκ : IsThin D κ)
    (M : MovesInside D U hκ.isCuts_zero (mixedPoint D κ (innerTimes D m 1))) :
    ∃ p σ, IsSegmentSubdivision D
      (reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hκ.isCuts_zero))
        (coarse U hκ.isCuts_zero (mixedPoint D κ (innerTimes D m 1))) (M.isPosition_coarse H))
      p σ := by
  obtain ⟨p, hparams, hfirst, hlast, hcross⟩ :=
    exists_subdivision_data H hκ M _ _ (fun _ => rfl) fun _ => rfl
  refine ⟨p, Equiv.refl _, fun P => ?_, fun P => ?_, fun P => ?_, hfirst, hlast,
    fun c => (hcross c).1, fun c => (hcross c).2⟩
  · obtain ⟨a, b, ha, hab, hb, e, -⟩ := hparams P
    exact mem_segment_iff.2 ⟨a, ⟨ha, hab.le.trans hb⟩, e.symm⟩
  · obtain ⟨a, b, ha, hab, hb, -, e⟩ := hparams P
    exact mem_segment_iff.2 ⟨b, ⟨ha.trans hab.le, hb⟩, e.symm⟩
  · obtain ⟨a, b, -, hab, -, e, e'⟩ := hparams P
    exact ⟨b - a, sub_pos.2 hab, (congrArg₂ (· - ·) e' e).trans
      (by rw [point_eq, point_eq]; module)⟩

/-- The cuts move along free points. -/
theorem joinedIn_mixedPoint (hκ : IsThin D κ) (hA : CrossingsApart D)
    (q : Fin (cutPieces D (straightCuts D κ 0)).card) :
    JoinedIn (freeSupport D) (mixedPoint D κ (innerTimes D m 0) q)
      (mixedPoint D κ (innerTimes D m 1) q) := by
  have hf : ContinuousOn (fun t => mixedPoint D κ (innerTimes D m t) q) (Icc 0 1) :=
    (continuous_mixedPoint q).continuousOn
  refine JoinedIn.ofLine hf rfl rfl ?_
  rintro _ ⟨t, ht, rfl⟩
  exact mixedPoint_mem_freeSupport hκ hA (innerTimes_mem ht) q

/-- A map carrying the moved pieces onto the pieces, and cuts to cuts, slides the points. -/
theorem slides_of_moved (hκ : IsThin D κ) (hA : CrossingsApart D) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∀ q, MapsTo g
      (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ (innerTimes D m 1)) q)
      (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ (innerTimes D m 0)) q))
    (hg' : ∀ q, MapsTo g.symm
      (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ (innerTimes D m 0)) q)
      (movedSegment (cutDiagram D _ hκ.isCuts_zero) (mixedPoint D κ (innerTimes D m 1)) q))
    (hpt : ∀ q, g (mixedPoint D κ (innerTimes D m 1) q) = mixedPoint D κ (innerTimes D m 0) q) :
    Slides D g ∧ Slides D g.symm := by
  have h₁ := innerTimes_cases (D := D) (m := m) (t := 1) (.inr rfl)
  have h₀ := innerTimes_cases (D := D) (m := m) (t := 0) (.inl rfl)
  have hG : MapsTo g (freeSupport D) (freeSupport D) := mapsTo_freeSupport hκ hA h₁ h₀ g hg hg'
  have hG' : MapsTo g.symm (freeSupport D) (freeSupport D) :=
    mapsTo_freeSupport hκ hA h₀ h₁ g.symm hg' hg
  have hs : Slides D g := fun x hx => by
    obtain ⟨e, he⟩ := exists_joinedIn_tail hx
    obtain ⟨q, hq⟩ := exists_mixedPoint_eq_tail hκ hA h₁ e
    have hmap : JoinedIn (freeSupport D) (g x) (g (D.tail e)) :=
      (he.map g.continuous).mono (image_subset_iff.2 hG)
    rw [← hq] at hmap he
    rw [hpt] at hmap
    exact (hmap.trans (joinedIn_mixedPoint hκ hA q)).trans he.symm
  exact ⟨hs, fun x hx => by simpa using (hs _ (hG' hx)).symm⟩

/-- **Shrinking.**  A diagram inside a disc is joined by moves there, sliding its points along
free arcs, to its cut with short crossing segments inside. -/
theorem exists_innerChain_shrink (H : IsInner D U m) :
    ∃ S, ∃ hS : IsShort D S, ∃ G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      InnerChain U m D (cutDiagram D _ (isCuts_innerCuts (U := U) hS.toIsCuts)) G ∧
      InnerChain U m (cutDiagram D _ (isCuts_innerCuts (U := U) hS.toIsCuts)) D G.symm ∧
      Slides D G ∧ Slides D G.symm := by
  have hA := H.apart
  obtain ⟨κ, hκ⟩ := exists_isThin hA
  have hS := hκ.isCuts_zero
  set E := cutDiagram D _ hκ.isCuts_zero
  let T : ℝ → Fin (cutPieces D (straightCuts D κ 0)).card → ℝ × ℝ :=
    fun t => mixedPoint D κ (innerTimes D m (1 - t))
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, MovesInside D U hκ.isCuts_zero (T t) := fun t ht =>
    movesInside_mixed H hκ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcont : Continuous T := continuous_pi fun q =>
    (continuous_mixedPoint q).comp (continuous_const.sub continuous_id)
  obtain ⟨k', hfol⟩ := exists_isFollowedBy_of_path (D := E) hcont.continuousOn
    (fun t ht => (hM t ht).position) (Homeomorph.refl (ℝ × ℝ))
  have hT0 : T 0 = mixedPoint D κ (innerTimes D m 1) := by simp [T]
  have hT1 : T 1 = mixedPoint D κ (innerTimes D m 0) := by simp [T]
  obtain ⟨hfwd, hback⟩ := innerChain_of_path H (hM 0 (left_mem_Icc.2 zero_le_one))
    (hM 1 (right_mem_Icc.2 zero_le_one)) T hcont.continuousOn hM rfl rfl hfol
  -- the two ends
  have M₁ : MovesInside D U hκ.isCuts_zero (mixedPoint D κ (innerTimes D m 1)) :=
    hT0 ▸ hM 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨p, σ, hsub⟩ := exists_isSegmentSubdivision_mixed H hκ M₁
  have heq : ∀ (A B : Fin (cutPieces D (straightCuts D κ 0)).card → ℝ × ℝ), A = B →
      ∀ (hA' : IsPosition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS A))
        (hB' : IsPosition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS B)),
      reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS A) hA' =
        reposition (cutDiagram D _ (isCuts_innerCuts (U := U) hS)) (coarse U hS B) hB' := by
    rintro A B rfl _ _
    rfl
  rw [heq _ _ hT0 _ (M₁.isPosition_coarse H),
    heq _ _ (hT1.trans (mixedPoint_innerTimes_zero hκ hA)) _
      (movesInside_tail.isPosition_coarse H), reposition_coarse_tail] at hfwd hback
  have hapart := crossingsApart_reposition (hT := M₁.isPosition_coarse H)
    (crossingsApart_cutDiagram (hS := isCuts_innerCuts (U := U) hS) hA)
  -- the pieces
  have hpieces : ∀ q, MapsTo k'.symm (movedSegment E (T 0) q) (movedSegment E (T 1) q) ∧
      MapsTo k' (movedSegment E (T 1) q) (movedSegment E (T 0) q) ∧ k' (T 1 q) = T 0 q := by
    intro q
    obtain ⟨φ, hc, hm, f₀, f₁, he⟩ := hfol q
    unfold movedSegment
    simp only [segment_eq_image_lineMap]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hc
        (show u ∈ Icc (φ 0) (φ 1) by rwa [f₀, f₁])
      exact ⟨s, hs, (k'.symm_apply_apply _).symm.trans (congrArg k'.symm (he s hs))⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨φ s, mapsTo_of_ends hm f₀ f₁ hs, (he s hs).symm⟩
    · simpa [f₀] using he 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hslide, hslide'⟩ := slides_of_moved (m := m) hκ hA k'.symm
    (fun q => by rw [← hT0, ← hT1]; exact (hpieces q).1)
    (fun q => by rw [← hT0, ← hT1]; exact (hpieces q).2.1) fun q => by
      rw [← hT0, ← hT1, ← (hpieces q).2.2, k'.symm_apply_apply]
  have hto := InnerChain.trans (InnerChain.cut (M₁.agreeOutside H).symm hA hapart hsub) hfwd
  have hfro := InnerChain.trans hback (InnerChain.uncut (M₁.agreeOutside H) hapart hA hsub)
  refine ⟨_, hκ.isShort, k'.symm, ?_, ?_, hslide, hslide'⟩
  · exact hto
  · exact hfro

end FloerLinks.InnerMoves

end
