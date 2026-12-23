/-
The rims of the sections of the cells, piece by piece.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.CellPoints
import Canon.Lemmas.SkeinStructure.Guts.BlockSquares

/-!
# The rim of a section

At each of its edges the section of a cell has an arc of the rim of its disc, up to the ends of
the edge next to held gaps, and over each gap the gap itself or its chord.  These pieces follow
each other in the order of the edges and meet only so; they make up the frontier of the section.
So the section is a square with its edges opposite when there are two of them, and a disc with
the pieces in equal steps on its circle in general.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.edgeInterval`, `SkeinStructure.Guts.DiscSystem.gapPiece`.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_cellCycle`: the edges in their order.
* `SkeinStructure.Guts.DiscSystem.mem_pieces_of_mem_frontier`: the pieces make up the frontier.
* `SkeinStructure.Guts.DiscSystem.exists_cellSquare`: the square of two edges.
* `SkeinStructure.Guts.DiscSystem.exists_cellPolygon`: the polygon of a cell.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {i : Fin m} {V : Set (Σ i, Fin (D.sides i))} {s s' x : Σ i, Fin (D.sides i)}

open scoped Classical in
variable (D) in
/-- Where the section of a cell begins on one of its edges. -/
def edgeStart (V : Set (Σ i, Fin (D.sides i))) (x : Σ i, Fin (D.sides i)) : ℝ :=
  if ∃ s, D.HoldsGap V s ∧ D.nextSlot s = x then 2 * (x.2 : ℕ)
  else 2 * (x.2 : ℕ) + D.cellPos V x - D.cellWidth x.1 0

open scoped Classical in
variable (D) in
/-- Where the section of a cell ends on one of its edges. -/
def edgeStop (V : Set (Σ i, Fin (D.sides i))) (x : Σ i, Fin (D.sides i)) : ℝ :=
  if D.HoldsGap V x then 2 * (x.2 : ℕ) + 1 else 2 * (x.2 : ℕ) + D.cellPos V x + D.cellWidth x.1 0

variable (D) in
/-- The arc of the section of a cell on one of its edges. -/
def edgeInterval (V : Set (Σ i, Fin (D.sides i))) (x : Σ i, Fin (D.sides i)) :
    C(I, closedBall (0 : ℂ) 1) :=
  ⟨fun u => ⟨D.rimAt x.1 (AffineMap.lineMap (D.edgeStart V x) (D.edgeStop V x) (u : ℝ)),
    mem_closedBall_zero_iff.2 (norm_rimAt _ _).le⟩,
    (continuous_subtype_val.comp (Circle.exp.continuous.comp ((continuous_const.mul
      (AffineMap.lineMap_continuous.comp continuous_subtype_val)).div_const _))).subtype_mk _⟩

open scoped Classical in
variable (D) in
/-- The part of the frontier of the section of a cell over a gap: the gap when it is held, the
chord otherwise. -/
def gapPiece (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) :
    C(I, closedBall (0 : ℂ) 1) :=
  if D.HoldsGap V s then ⟨D.gapArc s.1 s.2, continuous_gapArc _ _⟩
  else ⟨fun u => ⟨AffineMap.lineMap (D.rimAt s.1 (D.gapStart V 0 s))
      (D.rimAt s.1 (D.gapStop V 0 s)) (u : ℝ),
    (convex_closedBall (0 : ℂ) 1).lineMap_mem (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le)
      (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le) u.2⟩,
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Over a gap not held the piece is the chord of the gap. -/
theorem gapPiece_eq_gapPoint (q : D.gaps) (u : I) :
    D.gapPiece q.1.2.1 q.1.2.2 u = D.gapPoint q 0 u := by
  rw [gapPiece, if_neg q.2.2.2]
  refine Subtype.ext ?_
  simp only [ContinuousMap.coe_mk, gapPoint, q.2.1.2 _ q.2.2.1]

/-- Over a held gap the piece is the gap. -/
theorem gapPiece_of_holdsGap (h : D.HoldsGap V s) (u : I) :
    D.gapPiece V s u = D.gapArc s.1 s.2 u := by
  rw [gapPiece, if_pos h]
  rfl

/-- The edge after a held gap is the next of the cell. -/
theorem cellNext_eq_of_holdsGap (hD : D.IsPrime) (hV : V ∈ D.cells) (h : D.HoldsGap V s) :
    D.cellNext V s = D.nextSlot s :=
  (firstStep_eq_one_of_holdsGap hD hV h).2

/-- Bounds on the arc at an edge: it holds the interval about the position and stays in the
edge. -/
theorem edgeInterval_bounds (hD : D.IsPrime) (hV : V ∈ D.cells) (hx : x ∈ V) :
    2 * ((x.2 : ℕ) : ℝ) ≤ D.edgeStart V x ∧
      D.edgeStart V x ≤ 2 * (x.2 : ℕ) + D.cellPos V x - D.cellWidth x.1 0 ∧
      2 * (x.2 : ℕ) + D.cellPos V x + D.cellWidth x.1 0 ≤ D.edgeStop V x ∧
      D.edgeStop V x ≤ 2 * (x.2 : ℕ) + 1 ∧ D.edgeStart V x < D.edgeStop V x := by
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := 0) x.1 x.2.pos (by simp)
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV hx
  have hk : (0 : ℝ) < 1 / D.sides x.1 := div_pos one_pos (Nat.cast_pos.2 x.2.pos)
  have ek : 3 / (16 * (D.sides x.1 : ℝ)) = 3 / 16 * (1 / D.sides x.1) := by ring
  rw [edgeStart, edgeStop]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> linarith

/-- The arc at an edge lies on the edge. -/
theorem edgeInterval_mem_edgeArc (hD : D.IsPrime) (hV : V ∈ D.cells) (hx : x ∈ V) (u : I) :
    D.edgeInterval V x u ∈ D.edgeArc x.1 x.2 := by
  obtain ⟨h₁, -, -, h₄, h₅⟩ := edgeInterval_bounds hD hV hx
  refine ⟨Real.pi * AffineMap.lineMap (D.edgeStart V x) (D.edgeStop V x) (u : ℝ) / D.sides x.1,
    ⟨?_, ?_⟩, rfl⟩ <;>
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      (Nat.cast_nonneg _) <;>
    rw [AffineMap.lineMap_apply_ring'] <;> nlinarith [u.2.1, u.2.2]

/-- The points of the arc at an edge are on edges. -/
theorem edgeInterval_mem_edges (hD : D.IsPrime) (hV : V ∈ D.cells) (hx : x ∈ V) (u : I) :
    D.edgeInterval V x u ∈ D.edges x.1 :=
  edgeArc_subset_edges _ _ (edgeInterval_mem_edgeArc hD hV hx u)

/-- Beside a side the arc at an edge lies in the face of the edge. -/
theorem side_edgeInterval_mem (hD : D.IsPrime) (hV : V ∈ D.cells) (hx : x ∈ V) (b : Bool) (u : I) :
    D.side x.1 b (D.edgeInterval V x u) ∈ D.edgeFace x.1 b x.2 := by
  have hedge := edgeInterval_mem_edgeArc hD hV hx u
  rw [edgeFace, ← face_side_eq b (edgePoint_mem_edges D x.1 x.2)
    (show _ ∈ connectedComponentIn (D.edges x.1) (D.edgePoint x.1 x.2) by
      rw [connectedComponentIn_edgePoint]; exact hedge)]
  exact mem_connectedComponentIn (side_mem b (edgeArc_subset_edges _ _ hedge))

/-- The arcs at the edges of a cell are injective and do not meet. -/
theorem edgeInterval_inj (hD : D.IsPrime) (hV : V ∈ D.cells) {y : Σ i, Fin (D.sides i)} (hx : x ∈ V)
    (hy : y ∈ V) {u v : I} (h : D.edgeInterval V x u = D.edgeInterval V y v) : x = y ∧ u = v := by
  obtain ⟨i, f⟩ := x
  obtain ⟨i', g⟩ := y
  obtain rfl : i = i' := fst_eq_of_mem_cells hV hx hy
  obtain rfl := eq_of_mem_edgeArc (edgeInterval_mem_edgeArc hD hV hx u)
    (h ▸ edgeInterval_mem_edgeArc hD hV hy v)
  refine ⟨rfl, ?_⟩
  obtain ⟨h₁, -, -, h₄, h₅⟩ := edgeInterval_bounds hD hV hx
  have hk : (2 : ℝ) ≤ D.sides i := by exact_mod_cast hD.two_le_sides i
  have key : ∀ a c : I, (a : ℝ) < c → D.edgeInterval V ⟨i, f⟩ a ≠ D.edgeInterval V ⟨i, f⟩ c := by
    intro a c hac e
    refine rimAt_ne (D := D) (i := i)
      (u := AffineMap.lineMap (D.edgeStart V ⟨i, f⟩) (D.edgeStop V ⟨i, f⟩) (a : ℝ))
      (v := AffineMap.lineMap (D.edgeStart V ⟨i, f⟩) (D.edgeStop V ⟨i, f⟩) (c : ℝ)) ?_ ?_
      (congrArg (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) e) <;>
      simp only [AffineMap.lineMap_apply_ring'] <;>
      nlinarith [a.2.1, c.2.2]
  by_contra hne
  rcases lt_or_gt_of_ne fun e => hne (Subtype.ext e) with hlt | hlt
  exacts [key u v hlt h, key v u hlt h.symm]

/-- The arc at an edge lies in the section. -/
theorem edgeInterval_mem_cellSection (hD : D.IsPrime) (hV : V ∈ D.cellsOn i) (hx : x ∈ V) (u : I) :
    (D.edgeInterval V x u : ℂ) ∈ D.cellSection i V 0 := by
  obtain rfl := hV.2 x hx
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := edgeInterval_bounds hD hV.1 hx
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := 0) x.1 x.2.pos (by simp)
  show D.rimAt x.1 _ ∈ _
  set c := AffineMap.lineMap (D.edgeStart V x) (D.edgeStop V x) (u : ℝ) with hc
  have hc₁ : D.edgeStart V x ≤ c := by
    rw [hc, AffineMap.lineMap_apply_ring']; nlinarith [u.2.1]
  have hc₂ : c ≤ D.edgeStop V x := by
    rw [hc, AffineMap.lineMap_apply_ring']; nlinarith [u.2.2]
  by_cases hmid : |c - 2 * (x.2 : ℕ) - D.cellPos V x| ≤ D.cellWidth x.1 0
  · have := rimAt_mem_cellSection hD hV.1 hx rfl (t := 0) (by simp) hmid
    convert this using 2
    ring
  rw [abs_le, not_and_or, not_le, not_le] at hmid
  rcases hmid with hmid | hmid
  · -- before the interval only after a held gap
    obtain ⟨s, hs, rfl⟩ : ∃ s, D.HoldsGap V s ∧ D.nextSlot s = x := by
      by_contra hno
      rw [edgeStart, if_neg hno] at hc₁
      linarith
    obtain ⟨l, hl⟩ := exists_steps_cast (s := s) (x := D.nextSlot s) rfl
    rw [slotSteps_nextSlot hD s] at hl
    obtain ⟨q₁, -⟩ := cellPos_bounds hD hV.1 hs.1
    obtain ⟨-, p₂⟩ := cellPos_bounds hD hV.1 hx
    have hk : (0 : ℝ) < 1 / D.sides s.1 := div_pos one_pos (Nat.cast_pos.2 s.2.pos)
    have ek : 3 / (16 * (D.sides s.1 : ℝ)) = 3 / 16 * (1 / D.sides s.1) := by ring
    simp only [show (D.nextSlot s).1 = s.1 from rfl] at *
    have := rimAt_mem_cellSection_of_holdsGap hD hV.1 hs (t := 0) (by simp)
      (d := c - 2 * ((D.nextSlot s).2 : ℕ) + 2)
      (by linarith [cellPos_bounds hD hV.1 hs.1]) (by linarith)
    rw [← rimAt_add_period s.1 c (-l)]
    convert this using 2
    rw [hl]
    push_cast
    ring
  · -- after it only before a held gap
    have hs : D.HoldsGap V x := by
      by_contra hno
      rw [edgeStop, if_neg hno] at hc₂
      linarith
    obtain ⟨-, p₂⟩ := cellPos_bounds hD hV.1 hx
    obtain ⟨q₁, -⟩ := cellPos_bounds hD hV.1 hs.2.1
    have hk : (0 : ℝ) < 1 / D.sides x.1 := div_pos one_pos (Nat.cast_pos.2 x.2.pos)
    have ek : 3 / (16 * (D.sides x.1 : ℝ)) = 3 / 16 * (1 / D.sides x.1) := by ring
    simp only [show (D.nextSlot x).1 = x.1 from rfl] at *
    have := rimAt_mem_cellSection_of_holdsGap hD hV.1 hs (t := 0) (by simp)
      (d := c - 2 * (x.2 : ℕ)) (by linarith) (by linarith)
    convert this using 2
    ring

/-- The arc at an edge runs into the piece over the gap after it. -/
theorem edgeInterval_one :
    D.edgeInterval V s 1 = D.gapPiece V s 0 := by
  refine Subtype.ext ?_
  by_cases h : D.HoldsGap V s
  · rw [gapPiece, if_pos h]
    simp [edgeInterval, edgeStop, h, gapArc, rimAt]
  · rw [gapPiece, if_neg h]
    simp [edgeInterval, edgeStop, h, gapStart]

/-- The piece over a gap runs into the arc at the next edge. -/
theorem gapPiece_one (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) :
    D.gapPiece V s 1 = D.edgeInterval V (D.cellNext V s) 0 := by
  obtain ⟨hy, -, hya⟩ := cellNext_spec hD hV s
  refine Subtype.ext ?_
  by_cases h : D.HoldsGap V s
  · obtain ⟨l, hl⟩ := exists_steps_cast (s := s) (x := D.nextSlot s) rfl
    rw [slotSteps_nextSlot hD s] at hl
    have hst : D.edgeStart V (D.nextSlot s) = 2 * ((D.nextSlot s).2 : ℕ) := by
      rw [edgeStart, if_pos ⟨s, h, rfl⟩]
    rw [gapPiece, if_pos h, cellNext_eq_of_holdsGap hD hV h]
    simp only [edgeInterval, ContinuousMap.coe_mk, Icc.coe_zero, AffineMap.lineMap_apply_zero, hst]
    show D.rimAt s.1 (2 * (s.2 : ℕ) + 1 + ((1 : I) : ℝ)) = D.rimAt s.1 _
    rw [← rimAt_add_period s.1 (2 * (s.2 : ℕ) + 1 + ((1 : I) : ℝ)) l, hl, Icc.coe_one]
    congr 1
    push_cast
    ring
  · obtain ⟨l, hl⟩ := exists_steps_cast (fst_eq_of_mem_cells hV hs hy)
    have hst : ¬ ∃ s', D.HoldsGap V s' ∧ D.nextSlot s' = D.cellNext V s := by
      rintro ⟨s', hs', he⟩
      rw [← cellNext_eq_of_holdsGap hD hV hs'] at he
      exact h (cellNext_injOn hD hV hs'.1 hs he ▸ hs')
    rw [gapPiece, if_neg h]
    simp only [edgeInterval, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero,
      AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, edgeStart, if_neg hst]
    rw [← rimAt_add_period s.1 (D.gapStop V 0 s) l, gapStop]
    have hsy := fst_eq_of_mem_cells hV hs hy
    generalize D.cellNext V s = y at hy hya hl hsy
    obtain ⟨j, g⟩ := y
    obtain ⟨j', f⟩ := s
    obtain rfl : j' = j := hsy
    congr 1
    rw [hl, hya]
    ring

/-- The piece over a gap lies in the section. -/
theorem gapPiece_mem_cellSection (hD : D.IsPrime) (hV : V ∈ D.cellsOn i) (hs : s ∈ V) (u : I) :
    (D.gapPiece V s u : ℂ) ∈ D.cellSection i V 0 := by
  obtain rfl := hV.2 s hs
  by_cases h : D.HoldsGap V s
  · rw [gapPiece_of_holdsGap h]
    obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := 0) s.1 s.2.pos (by simp)
    obtain ⟨-, p₂⟩ := cellPos_bounds hD hV.1 hs
    obtain ⟨q₁, -⟩ := cellPos_bounds hD hV.1 h.2.1
    have hk : (0 : ℝ) < 1 / D.sides s.1 := div_pos one_pos (Nat.cast_pos.2 s.2.pos)
    simp only [show (D.nextSlot s).1 = s.1 from rfl] at q₁
    have := rimAt_mem_cellSection_of_holdsGap hD hV.1 h (t := 0) (by simp) (d := 1 + (u : ℝ))
      (by linarith [u.2.1]) (by linarith [u.2.2])
    convert this using 1
    simp only [gapArc, rimAt]
    congr 3
    ring
  · refine cellChord_subset hD hV.1 hs rfl (by simp) ?_
    rw [gapPiece, if_neg h, cellChord, segment_eq_image_lineMap]
    exact ⟨u, u.2, rfl⟩

/-- Only the ends of the piece over a gap are on edges. -/
theorem gapPiece_mem_edges_iff (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) (u : I) :
    D.gapPiece V s u ∈ D.edges s.1 ↔ u = 0 ∨ u = 1 := by
  by_cases h : D.HoldsGap V s
  · rw [gapPiece_of_holdsGap h, ← (slab_gapArc_mem s.1 s.2 u 0).2, D.slab_mem_iff]
    rfl
  · refine ⟨fun he => ?_, ?_⟩
    · rw [gapPiece, if_neg h] at he
      have hne := rimAt_gapStart_ne hD hV hs rfl (t := 0) (by simp)
      have h0 : chordMap (D.rimAt s.1 (D.gapStart V 0 s)) (D.rimAt s.1 (D.gapStop V 0 s))
          (AffineMap.lineMap (D.rimAt s.1 (D.gapStart V 0 s)) (D.rimAt s.1 (D.gapStop V 0 s))
            (u : ℝ)) = 0 := by
        refine ((setOf_chordMap_eq_zero (norm_rimAt _ _) (norm_rimAt _ _) hne).ge ?_).2
        rw [segment_eq_image_lineMap]
        exact ⟨u, u.2, rfl⟩
      by_contra hu
      push Not at hu
      refine chordMap_ne_zero (norm_rimAt _ _) (norm_rimAt _ _) hne he.1 ?_ ?_ h0 <;> intro e <;>
        simp only [AffineMap.lineMap_eq_left_iff, AffineMap.lineMap_eq_right_iff, hne, false_or,
          ContinuousMap.coe_mk] at e
      exacts [hu.1 (Subtype.ext e), hu.2 (Subtype.ext e)]
    · have hy := (cellNext_spec hD hV s).1
      rintro (rfl | rfl)
      · rw [← edgeInterval_one (V := V) (s := s)]
        exact edgeInterval_mem_edges hD hV hs 1
      · rw [gapPiece_one hD hV hs, fst_eq_of_mem_cells hV hs hy]
        exact edgeInterval_mem_edges hD hV hy 0

/-- A piece over a gap is on the rim where the gap is held, and at its ends. -/
theorem norm_gapPiece_iff (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) (u : I) :
    ‖(D.gapPiece V s u : ℂ)‖ = 1 ↔ D.HoldsGap V s ∨ u = 0 ∨ u = 1 := by
  refine ⟨fun hn => ?_, ?_⟩
  · by_contra! h
    have hne := rimAt_gapStart_ne hD hV hs rfl (t := 0) (by simp)
    rw [gapPiece, if_neg h.1] at hn
    refine chordMap_ne_zero (norm_rimAt _ _) (norm_rimAt _ _) hne hn ?_ ?_
      ((setOf_chordMap_eq_zero (norm_rimAt _ _) (norm_rimAt _ _) hne).ge
        (by rw [segment_eq_image_lineMap]; exact ⟨u, u.2, rfl⟩)).2 <;> intro e <;>
      simp only [AffineMap.lineMap_eq_left_iff, AffineMap.lineMap_eq_right_iff, hne, false_or,
        ContinuousMap.coe_mk] at e
    exacts [h.2.1 (Subtype.ext e), h.2.2 (Subtype.ext e)]
  · rintro (h | hu)
    · rw [gapPiece_of_holdsGap h]
      exact Circle.norm_coe _
    · exact ((gapPiece_mem_edges_iff hD hV hs u).2 hu).1

/-- The pieces over the gaps are injective and do not meet. -/
theorem gapPiece_inj (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) (hs' : s' ∈ V) {u u' : I}
    (h : D.gapPiece V s u = D.gapPiece V s' u') : s = s' ∧ u = u' := by
  have hss : s.1 = s'.1 := fst_eq_of_mem_cells hV hs hs'
  have he : (u = 0 ∨ u = 1) ↔ (u' = 0 ∨ u' = 1) := by
    rw [← gapPiece_mem_edges_iff hD hV hs, ← gapPiece_mem_edges_iff hD hV hs', h, hss]
  have hy := (cellNext_spec hD hV s).1
  have hy' := (cellNext_spec hD hV s').1
  by_cases hu : u = 0 ∨ u = 1
  · rcases hu with rfl | rfl <;> rcases he.1 (by simp) with rfl | rfl
    · rw [← edgeInterval_one (V := V) (s := s), ← edgeInterval_one (V := V) (s := s')] at h
      exact ⟨(edgeInterval_inj hD hV hs hs' h).1, rfl⟩
    · rw [← edgeInterval_one (V := V) (s := s), gapPiece_one hD hV hs'] at h
      exact absurd (edgeInterval_inj hD hV hs hy' h).2 one_ne_zero
    · rw [← edgeInterval_one (V := V) (s := s'), gapPiece_one hD hV hs] at h
      exact absurd (edgeInterval_inj hD hV hy hs' h).2 zero_ne_one
    · rw [gapPiece_one hD hV hs, gapPiece_one hD hV hs'] at h
      exact ⟨cellNext_injOn hD hV hs hs' (edgeInterval_inj hD hV hy hy' h).1, rfl⟩
  have hu' : ¬ (u' = 0 ∨ u' = 1) := fun e => hu (he.2 e)
  have hhold : D.HoldsGap V s ↔ D.HoldsGap V s' := by
    have h1 := norm_gapPiece_iff hD hV hs u
    rw [h, norm_gapPiece_iff hD hV hs' u'] at h1
    tauto
  by_cases hh : D.HoldsGap V s
  · rw [gapPiece_of_holdsGap hh, gapPiece_of_holdsGap (hhold.1 hh)] at h
    obtain ⟨i, f⟩ := s
    obtain ⟨i', f'⟩ := s'
    obtain rfl : i = i' := hss
    obtain ⟨rfl, rfl⟩ := eq_of_gapArc_eq h
    exact ⟨rfl, rfl⟩
  · obtain rfl : s = s' := by
      by_contra hne
      refine disjoint_left.1 (disjoint_cellChord hD hV hs hs' hne rfl (t := 0) (by simp))
        (show (D.gapPiece V s u : ℂ) ∈ _ from ?_) ?_
      · rw [gapPiece, if_neg hh, cellChord, segment_eq_image_lineMap]
        exact ⟨u, u.2, rfl⟩
      · rw [h, gapPiece, if_neg fun e => hh (hhold.2 e), cellChord, segment_eq_image_lineMap, hss]
        exact ⟨u', u'.2, rfl⟩
    refine ⟨rfl, Subtype.ext ?_⟩
    rw [gapPiece, if_neg hh] at h
    exact AffineMap.lineMap_injective ℝ (rimAt_gapStart_ne hD hV hs rfl (t := 0) (by simp))
      (congrArg Subtype.val h)

/-- An arc at an edge meets a piece over a gap at their common end only. -/
theorem edgeInterval_eq_gapPiece (hD : D.IsPrime) (hV : V ∈ D.cells) (hx : x ∈ V) (hs : s ∈ V)
    {u v : I} (h : D.edgeInterval V x u = D.gapPiece V s v) :
    (x = s ∧ u = 1 ∧ v = 0) ∨ (x = D.cellNext V s ∧ u = 0 ∧ v = 1) := by
  have he := edgeInterval_mem_edges hD hV hx u
  rw [h, fst_eq_of_mem_cells hV hx hs, gapPiece_mem_edges_iff hD hV hs] at he
  rcases he with rfl | rfl
  · rw [← edgeInterval_one (V := V) (s := s)] at h
    exact Or.inl ⟨(edgeInterval_inj hD hV hx hs h).1, (edgeInterval_inj hD hV hx hs h).2, rfl⟩
  · rw [gapPiece_one hD hV hs] at h
    have hy := (cellNext_spec hD hV s).1
    exact Or.inr ⟨(edgeInterval_inj hD hV hx hy h).1, (edgeInterval_inj hD hV hx hy h).2, rfl⟩

/-- The pieces over gaps not held are on the frontier of the section, as are the points of the
rim of the disc. -/
theorem pieces_subset_frontier (hX : IsPared P) (hD : D.IsPrime) (hV : V ∈ D.cellsOn i)
    (hs : s ∈ V) (u : I) :
    (D.edgeInterval V s u : ℂ) ∈ frontier (D.cellSection i V 0) ∧
      (D.gapPiece V s u : ℂ) ∈ frontier (D.cellSection i V 0) := by
  have hc := (isCompact_cellSection (i := i) (t := 0) V).1.isClosed
  have hcirc : ∀ z ∈ D.cellSection i V 0, ‖z‖ = 1 → z ∈ frontier (D.cellSection i V 0) := by
    intro z hz hn
    refine hc.frontier_eq ▸ ⟨hz, fun hi => ?_⟩
    have := interior_mono (show D.cellSection i V 0 ⊆ closedBall 0 1 from fun z hz => hz.1) hi
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    exact this.ne hn
  refine ⟨hcirc _ (edgeInterval_mem_cellSection hD hV hs u) (norm_rimAt _ _), ?_⟩
  by_cases h : D.HoldsGap V s
  · exact hcirc _ (gapPiece_mem_cellSection hD hV hs u)
      ((norm_gapPiece_iff hD hV.1 hs u).2 (Or.inl h))
  refine hc.frontier_eq ▸ ⟨gapPiece_mem_cellSection hD hV hs u, fun hi => ?_⟩
  have hfr : D.gapPiece V s u ∈ frontier (D.sectionSet 0 i) := by
    rw [frontier_sectionSet hX hD (by simp)]
    refine mem_iUnion₂.2 ⟨V, hV, mem_iUnion₂.2 ⟨s, ⟨hs, h⟩, ?_⟩⟩
    rw [gapPiece, if_neg h, cellChord, segment_eq_image_lineMap, ← hV.2 s hs]
    exact ⟨u, u.2, rfl⟩
  exact hfr.2 (interior_maximal
    (t := (Subtype.val ⁻¹' interior (D.cellSection i V 0) : Set (closedBall (0 : ℂ) 1)))
    (fun y hy => show (y : ℂ) ∈ ⋃ W ∈ D.cellsOn i, D.cellSection i W 0 from
      mem_iUnion₂.2 ⟨V, hV, interior_subset (s := D.cellSection i V 0) hy⟩)
    (isOpen_interior.preimage continuous_subtype_val) hi)

/-- The section has inner points. -/
theorem nonempty_interior_cellSection (hD : D.IsPrime) (hV : V ∈ D.cellsOn i) :
    (interior (D.cellSection i V 0)).Nonempty := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V)
    (by have := two_le_ncard_of_mem_cells hD hV.1; omega)
  obtain rfl := hV.2 s hs
  obtain ⟨hy, hye, -⟩ := cellNext_spec hD hV.1 s
  set y := D.cellNext V s
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := 0) s.1 s.2.pos (by simp)
  let c : (Σ i, Fin (D.sides i)) → ℂ := fun x => D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + 0)
  have hpos : ∀ x ∈ V, ∀ t ∈ V, 0 < chordMap (D.rimAt s.1 (D.gapStart V 0 t))
      (D.rimAt s.1 (D.gapStop V 0 t)) (c x) := by
    intro x hx t ht
    have h := (chordMap_edge hD hV.1 ht hx (t := 0) (by simp) (d := 0)
      (by rw [abs_zero, hV.2 t ht]; exact w₁.le)).2 (by
        rw [hV.2 t ht]; rintro (⟨-, h⟩ | ⟨-, h⟩) <;> linarith)
    rwa [hV.2 t ht] at h
  have hmem : ∀ x ∈ V, c x ∈ D.cellSection s.1 V 0 := fun x hx =>
    rimAt_mem_cellSection hD hV.1 hx (hV.2 x hx) (by simp) (by simpa using w₁.le)
  have hne : c s ≠ c y := fun e => hye ((cellPoint_inj hD hV.1 hy hs (t := 0) (r := 0) (r' := 0)
    (by simp) (by simp) (by simp) (Subtype.ext (by
      simpa [cellPoint, c, hV.2 y hy] using e.symm))).1)
  set z := (1 / 2 : ℝ) • c s + (1 / 2 : ℝ) • c y with hz
  refine ⟨z, interior_maximal (t := ball 0 1 ∩ ⋂ t ∈ V, {w | 0 <
      chordMap (D.rimAt s.1 (D.gapStart V 0 t)) (D.rimAt s.1 (D.gapStop V 0 t)) w})
    (fun w hw => by
      refine ⟨ball_subset_closedBall hw.1, fun t ht _ => ?_⟩
      have h := mem_iInter₂.1 hw.2 t ht
      exact le_of_lt (show (0 : ℝ) < _ from h))
    (isOpen_ball.inter ((toFinite V).isOpen_biInter fun t _ =>
      isOpen_lt continuous_const (continuous_chordMap _ _))) ⟨?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, hz]
    exact norm_combo_lt_of_ne (norm_rimAt _ _).le (norm_rimAt _ _).le hne (by norm_num)
      (by norm_num) (by norm_num)
  · refine mem_iInter₂.2 fun t ht => ?_
    show (0 : ℝ) < _
    rw [hz, Convex.combo_affine_apply (by norm_num)]
    simp only [smul_eq_mul]
    linarith [hpos s hs t ht, hpos y hy t ht]

/-- A chart of the disc onto the section with the circle on its frontier. -/
theorem exists_sectionChart (hD : D.IsPrime) (hV : V ∈ D.cellsOn i) :
    ∃ e : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1, IsEmbedding e ∧
      range e = (↑) ⁻¹' D.cellSection i V 0 ∧
      e '' {z | ‖(z : ℂ)‖ = 1} = (↑) ⁻¹' frontier (D.cellSection i V 0) := by
  obtain ⟨hc, hconv⟩ := isCompact_cellSection (i := i) (t := 0) V
  obtain ⟨h, hh⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℂ) rfl hconv hc
    (nonempty_interior_cellSection hD hV) (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hh
  have hsub : D.cellSection i V 0 ⊆ closedBall 0 1 := fun z hz => hz.1
  refine ⟨inclusion hsub ∘ h.symm, (IsEmbedding.inclusion hsub).comp h.symm.isEmbedding, ?_, ?_⟩
  · rw [range_comp, h.symm.range_coe, image_univ, range_inclusion]
    rfl
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hh (h.symm w)).2 (by rwa [h.apply_symm_apply])
    · intro hz
      have hz' : (z : ℂ) ∈ D.cellSection i V 0 := hc.isClosed.frontier_subset hz
      exact ⟨h ⟨z, hz'⟩, (hh _).1 hz, Subtype.ext (by simp)⟩

/-- **The edges of a cell in their order.** -/
theorem exists_cellCycle (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) :
    ∃ v : ℤ → Σ i, Fin (D.sides i), v 0 = s ∧ (∀ n, v n ∈ V) ∧
      (∀ n, v (n + 1) = D.cellNext V (v n)) ∧
      (∀ n n', v n = v n' ↔ (V.ncard : ℤ) ∣ n' - n) ∧ ∀ x ∈ V, ∃ n, v n = x := by
  classical
  let perm : Equiv.Perm V := Equiv.ofBijective
    (fun t => ⟨D.cellNext V t, (cellNext_spec hD hV t.1).1⟩)
    (Finite.injective_iff_bijective.1 fun a c e => Subtype.ext
      (cellNext_injOn hD hV a.2 c.2 (congrArg Subtype.val e)))
  have hperm : ∀ t : V, (perm t : Σ i, Fin (D.sides i)) = D.cellNext V t := fun t => rfl
  let o : V := ⟨s, hs⟩
  let v : ℤ → V := fun n => (perm ^ n) o
  have hstep : ∀ n, v (n + 1) = perm (v n) := fun n => by
    simp only [v, add_comm n 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  -- the cycle through `s` is the cell
  have hall : ∀ t : V, ∃ n, v n = t := by
    by_contra! hno
    obtain ⟨⟨x, hx⟩, hxn⟩ := hno
    obtain ⟨⟨e, he⟩, ⟨n, hn⟩, hmin⟩ := exists_min_image (range v)
      (fun t => D.slotSteps t.1 x) (toFinite _) ⟨v 0, mem_range_self 0⟩
    have hne : e ≠ x := fun h => hxn n (hn.trans (Subtype.ext h))
    have hnext : D.cellNext V e ≠ x := fun h =>
      hxn (n + 1) ((hstep n).trans (Subtype.ext (by rw [hperm, hn]; exact h)))
    have hmem := hmin ⟨_, (cellNext_spec hD hV e).1⟩ ⟨n + 1, (hstep n).trans (Subtype.ext (by
      rw [hperm, hn]))⟩
    obtain ⟨hy, hye, hya⟩ := cellNext_spec hD hV e
    have hle := firstStep_le hx (s := e) hne.symm
    have hxe : x.1 = e.1 := fst_eq_of_mem_cells hV hx he
    have hlt : D.firstStep V e < D.slotSteps e x :=
      hle.lt_of_ne fun h => hnext (eq_cellNext hD hV he hxe h.symm).symm
    simp only at hmem
    generalize D.cellNext V e = y at hy hye hya hmem hnext
    obtain ⟨j, f⟩ := e
    obtain ⟨j', g⟩ := x
    obtain rfl : j' = j := hxe
    obtain ⟨j'', y⟩ := y
    obtain rfl : j'' = j' := fst_eq_of_mem_cells hV hy he
    have hpos := slotSteps_pos (D := D) (f := f) (g := y) fun h => hye (h ▸ rfl)
    rw [slotSteps_sub f y g, if_pos (by omega)] at hmem
    omega
  have hcyc : perm.IsCycleOn (univ : Set V) := by
    refine ⟨perm.bijective.bijOn_univ, fun a _ c _ => ?_⟩
    obtain ⟨n, rfl⟩ := hall a
    obtain ⟨n', rfl⟩ := hall c
    exact ⟨n' - n, by simp only [v, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]⟩
  refine ⟨fun n => v n, by simp [v, o], fun n => (v n).2, fun n => by simp only [hstep, hperm],
    fun n n' => ?_, fun x hx => ?_⟩
  · have := Fintype.ofFinite V
    have hc : (Finset.univ : Finset V).card = V.ncard := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hcyc' : perm.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hcyc
    rw [← hc, ← Int.modEq_iff_dvd, ← hcyc'.zpow_apply_eq_zpow_apply (Finset.mem_univ o)]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · obtain ⟨n, hn⟩ := hall ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩

/-- The angle of the point `a` of the piece `j` of a polygon of `k` edges, the even pieces at
the edges and the middle of the piece `0` at the angle zero. -/
def pieceAngle (k : ℕ) (j : ℤ) (a : ℝ) : ℝ :=
  2 * π * ((j : ℝ) + a - 1 / 2) / (2 * k : ℕ)

/-- **The section of a cell as a polygon.**  In the order of the edges from the first one the
pieces follow each other in equal steps on the circle. -/
theorem exists_cellPolygon (hX : IsPared P) (hD : D.IsPrime) (hV : V ∈ D.cellsOn i)
    {v : ℤ → Σ i, Fin (D.sides i)} (hv : ∀ n, v n ∈ V) (hv1 : ∀ n, v (n + 1) = D.cellNext V (v n))
    (hvi : ∀ n n', v n = v n' ↔ (V.ncard : ℤ) ∣ n' - n) :
    ∃ pc : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1), IsEmbedding pc ∧
      range pc = (↑) ⁻¹' D.cellSection i V 0 ∧
      (∀ z, (pc z : ℂ) ∈ frontier (D.cellSection i V 0) ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ (n : ℤ) (a : I) (z : closedBall (0 : ℂ) 1),
        ((z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n) a) → pc z = D.edgeInterval V (v n) a) ∧
        ((z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n + 1) a) → pc z = D.gapPiece V (v n) a)) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        ∃ (n : ℤ) (a : I), (z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n) a) ∨
          (z : ℂ) = Circle.exp (pieceAngle V.ncard (2 * n + 1) a) := by
  classical
  set k := V.ncard with hk
  have hk2 : 2 ≤ k := two_le_ncard_of_mem_cells hD hV.1
  let c : ℤ → C(I, closedBall (0 : ℂ) 1) := fun j =>
    if Even j then D.edgeInterval V (v (j / 2)) else D.gapPiece V (v (j / 2))
  have hce : ∀ n, c (2 * n) = D.edgeInterval V (v n) := fun n => by
    simp only [c, even_two_mul, if_true, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  have hcg : ∀ n, c (2 * n + 1) = D.gapPiece V (v n) := fun n => by
    simp only [c, if_neg (Int.not_even_iff_odd.2 ⟨n, rfl⟩)]
    rw [show (2 * n + 1) / 2 = n by omega]
  have hcase : ∀ j : ℤ, ∃ n, j = 2 * n ∨ j = 2 * n + 1 := fun j => ⟨j / 2, by omega⟩
  have hper : ∀ n, v (n + (k : ℤ)) = v n := fun n => ((hvi _ _).2 ⟨-1, by ring⟩)
  obtain ⟨γ, hγ, hγi, hγc, hγr⟩ := exists_circle_of_cycle (n := 2 * k) (by omega) c
    (fun j => by
      obtain ⟨n, rfl | rfl⟩ := hcase j
      · rw [show 2 * n + ((2 * k : ℕ) : ℤ) = 2 * (n + k) by push_cast; ring, hce, hce, hper]
      · rw [show 2 * n + 1 + ((2 * k : ℕ) : ℤ) = 2 * (n + k) + 1 by push_cast; ring, hcg, hcg,
          hper])
    (fun j => by
      obtain ⟨n, rfl | rfl⟩ := hcase j
      · rw [hce, hcg, edgeInterval_one]
      · rw [hcg, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, hce, hv1,
          gapPiece_one hD hV.1 (hv n)])
    (fun i' j a b e => by
      obtain ⟨n, rfl | rfl⟩ := hcase i' <;> obtain ⟨n', rfl | rfl⟩ := hcase j <;>
        simp only [hce, hcg] at e
      · obtain ⟨h, rfl⟩ := edgeInterval_inj hD hV.1 (hv n) (hv n') e
        obtain ⟨l, hl⟩ := (hvi _ _).1 h
        exact Or.inl ⟨⟨l, by push_cast; linarith⟩, rfl⟩
      · rcases edgeInterval_eq_gapPiece hD hV.1 (hv n) (hv n') e with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
        · obtain ⟨l, hl⟩ := (hvi _ _).1 h
          exact Or.inr (Or.inl ⟨⟨l, by push_cast; linarith⟩, rfl, rfl⟩)
        · obtain ⟨l, hl⟩ := (hvi _ _).1 (h.trans (hv1 n').symm)
          exact Or.inr (Or.inr ⟨⟨-l, by push_cast; linarith⟩, rfl, rfl⟩)
      · rcases edgeInterval_eq_gapPiece hD hV.1 (hv n') (hv n) e.symm with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
        · obtain ⟨l, hl⟩ := (hvi _ _).1 h
          exact Or.inr (Or.inr ⟨⟨l, by push_cast; linarith⟩, rfl, rfl⟩)
        · obtain ⟨l, hl⟩ := (hvi _ _).1 (h.trans (hv1 n).symm)
          exact Or.inr (Or.inl ⟨⟨-l, by push_cast; linarith⟩, rfl, rfl⟩)
      · obtain ⟨h, rfl⟩ := gapPiece_inj hD hV.1 (hv n) (hv n') e
        obtain ⟨l, hl⟩ := (hvi _ _).1 h
        exact Or.inl ⟨⟨l, by push_cast; linarith⟩, rfl⟩)
  obtain ⟨e, he, her, herim⟩ := exists_sectionChart hD hV
  obtain ⟨q, hq, hqr, hqγ, hqb, -⟩ := exists_disc_of_rim he hγ hγi fun u => by
    rw [herim]
    obtain ⟨j, a, h⟩ := mem_iUnion.1 (hγr.subset (mem_range_self u))
    rw [← h]
    obtain ⟨n, rfl | rfl⟩ := hcase j
    · rw [hce]; exact (pieces_subset_frontier hX hD hV (hv n) a).1
    · rw [hcg]; exact (pieces_subset_frontier hX hD hV (hv n) a).2
  refine ⟨⟨q, hq.continuous⟩, hq, hqr.trans her, fun z => ?_,
    fun n a z => ⟨fun hz => ?_, fun hz => ?_⟩, fun z hz => ?_⟩
  · rw [← hqb z, herim]
    rfl
  · exact (hqγ z _ hz.symm).trans ((hγc (2 * n) a).trans (by rw [hce]))
  · exact (hqγ z _ hz.symm).trans ((hγc (2 * n + 1) a).trans (by rw [hcg]))
  · obtain ⟨j, a, h⟩ := mem_iUnion.1 (hγr.subset
      (mem_range_self (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle)))
    rw [← hγc j a] at h
    have h' : (z : ℂ) = Circle.exp (pieceAngle k j a) := congrArg Subtype.val (hγi h).symm
    obtain ⟨n, rfl | rfl⟩ := hcase j
    exacts [⟨n, a, Or.inl h'⟩, ⟨n, a, Or.inr h'⟩]

/-- **The pieces make up the frontier of the section.** -/
theorem mem_pieces_of_mem_frontier (hX : IsPared P) (hD : D.IsPrime) (hV : V ∈ D.cellsOn i)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ frontier (D.cellSection i V 0)) :
    ∃ x ∈ V, ∃ u, z = D.edgeInterval V x u ∨ z = D.gapPiece V x u := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V)
    (by have := two_le_ncard_of_mem_cells hD hV.1; omega)
  obtain ⟨v, -, hv, hv1, hvi, -⟩ := exists_cellCycle hD hV.1 hs
  obtain ⟨pc, -, hr, hf, hpc, hcov⟩ := exists_cellPolygon hX hD hV hv hv1 hvi
  obtain ⟨w, rfl⟩ := hr.symm.subset
    ((isCompact_cellSection (i := i) (t := 0) V).1.isClosed.frontier_subset hz)
  obtain ⟨n, a, h | h⟩ := hcov w ((hf w).1 hz)
  · exact ⟨v n, hv n, a, Or.inl ((hpc n a w).1 h)⟩
  · exact ⟨v n, hv n, a, Or.inr ((hpc n a w).2 h)⟩

/-- **A point of an edge in the section is on one of the arcs at the edges.** -/
theorem exists_edgeInterval_eq (hX : IsPared P) (hD : D.IsPrime) (hV : V ∈ D.cellsOn i)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ D.cellSection i V 0) (he : z ∈ D.edges i) :
    ∃ x ∈ V, ∃ u, z = D.edgeInterval V x u := by
  have hc := (isCompact_cellSection (i := i) (t := 0) V).1.isClosed
  have hfr : (z : ℂ) ∈ frontier (D.cellSection i V 0) := by
    refine hc.frontier_eq ▸ ⟨hz, fun hi => ?_⟩
    have := interior_mono (show D.cellSection i V 0 ⊆ closedBall 0 1 from fun z hz => hz.1) hi
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    exact this.ne he.1
  obtain ⟨x, hx, u, rfl | rfl⟩ := mem_pieces_of_mem_frontier hX hD hV hfr
  · exact ⟨x, hx, u, rfl⟩
  · rw [← hV.2 x hx, gapPiece_mem_edges_iff hD hV.1 hx] at he
    rcases he with rfl | rfl
    · exact ⟨x, hx, 1, (edgeInterval_one).symm⟩
    · exact ⟨_, (cellNext_spec hD hV.1 x).1, 0, gapPiece_one hD hV.1 hx⟩

/-- **The section of a cell with two edges as a square**, the edges being its lower and upper
side. -/
theorem exists_cellSquare (hX : IsPared P) (hD : D.IsPrime) (hV : V ∈ D.cellsOn i)
    (h2 : V.ncard = 2) (hs : s ∈ V) :
    ∃ q : C(I × I, closedBall (0 : ℂ) 1), IsEmbedding q ∧
      range q = (↑) ⁻¹' D.cellSection i V 0 ∧
      (∀ p, q p ∈ D.edges i ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ p, (q p : ℂ) ∈ frontier (D.cellSection i V 0) ↔
        p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ u, q (0, u) = D.gapPiece V (D.cellNext V s) (unitInterval.symm u)) ∧
      (∀ u, q (1, u) = D.gapPiece V s u) ∧
      (∀ a, q (a, 0) = D.edgeInterval V s a) ∧
      ∀ a, q (a, 1) = D.edgeInterval V (D.cellNext V s) (unitInterval.symm a) := by
  obtain ⟨hy, hye, -⟩ := cellNext_spec hD hV.1 s
  have hV' : ∀ x ∈ V, x = s ∨ x = D.cellNext V s := by
    have : {s, D.cellNext V s} = V := eq_of_subset_of_ncard_le (pair_subset hs hy)
      (by rw [ncard_pair hye.symm, h2]) (toFinite _)
    intro x hx
    rw [← this] at hx
    exact hx
  have hys : D.cellNext V (D.cellNext V s) = s :=
    (hV' _ (cellNext_spec hD hV.1 _).1).resolve_right (cellNext_spec hD hV.1 _).2.1
  obtain ⟨e, he, her, herim⟩ := exists_sectionChart hD hV
  let sy : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  let f : Bool → C(I, closedBall (0 : ℂ) 1) := fun a =>
    bif a then D.gapPiece V s else (D.gapPiece V (D.cellNext V s)).comp sy
  let g : Bool → C(I, closedBall (0 : ℂ) 1) := fun a =>
    bif a then (D.edgeInterval V (D.cellNext V s)).comp sy else D.edgeInterval V s
  have hgap : ∀ x ∈ V, Function.Injective (D.gapPiece V x) :=
    fun x hx u v h => (gapPiece_inj hD hV.1 hx hx h).2
  have hedge : ∀ x ∈ V, Function.Injective (D.edgeInterval V x) :=
    fun x hx u v h => (edgeInterval_inj hD hV.1 hx hx h).2
  obtain ⟨q, hq, hqr, hqf, hqg, hqb⟩ := exists_square_onto he f g
    (fun a => by
      cases a
      exacts [(hgap _ hy).comp unitInterval.symm_bijective.injective, hgap _ hs])
    (fun a => by
      cases a
      exacts [hedge _ hs, (hedge _ hy).comp unitInterval.symm_bijective.injective])
    (fun a b => by
      cases a <;> cases b <;> simp [f, g, sy, endPoint, edgeInterval_one,
        gapPiece_one hD hV.1 hy, hys, gapPiece_one hD hV.1 hs, edgeInterval_one])
    (fun u v h => hye (gapPiece_inj hD hV.1 hy hs h).1)
    (fun u v h => hye (edgeInterval_inj hD hV.1 hs hy h).1.symm)
    (fun a b u v h => by
      cases a <;> cases b
      · rcases edgeInterval_eq_gapPiece hD hV.1 hs hy h.symm with ⟨e, -, -⟩ | ⟨-, h₁, h₂⟩
        exacts [absurd e.symm hye, ⟨unitInterval.symm_eq_one.1 h₂, h₁⟩]
      · rcases edgeInterval_eq_gapPiece hD hV.1 hy hy h.symm with ⟨-, h₁, h₂⟩ | ⟨e, -, -⟩
        exacts [⟨unitInterval.symm_eq_zero.1 h₂, unitInterval.symm_eq_one.1 h₁⟩,
          absurd (e.trans hys) hye]
      · rcases edgeInterval_eq_gapPiece hD hV.1 hs hs h.symm with ⟨-, h₁, h₂⟩ | ⟨e, -, -⟩
        exacts [⟨h₂, h₁⟩, absurd e.symm hye]
      · rcases edgeInterval_eq_gapPiece hD hV.1 hy hs h.symm with ⟨e, -, -⟩ | ⟨-, h₁, h₂⟩
        exacts [absurd e hye, ⟨h₂, unitInterval.symm_eq_zero.1 h₁⟩])
    (fun a u => by
      rw [herim]
      cases a
      exacts [(pieces_subset_frontier hX hD hV hy _).2, (pieces_subset_frontier hX hD hV hs _).2])
    (fun a u => by
      rw [herim]
      cases a
      exacts [(pieces_subset_frontier hX hD hV hs _).1, (pieces_subset_frontier hX hD hV hy _).1])
  have hfr : ∀ p, (q p : ℂ) ∈ frontier (D.cellSection i V 0) ↔
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := fun p => by
    rw [← hqb p, herim]
    rfl
  refine ⟨q, hq, hqr.trans her, fun p => ⟨fun hp => ?_, ?_⟩, hfr, hqf false, hqf true, hqg false,
    hqg true⟩
  · obtain ⟨x, hx, u, hu⟩ := exists_edgeInterval_eq hX hD hV
      ((hqr.trans her).subset (mem_range_self p)) hp
    rcases hV' x hx with rfl | rfl
    · exact Or.inl (congrArg Prod.snd (hq.injective (hu.trans (hqg false u).symm)))
    · refine Or.inr (congrArg Prod.snd (hq.injective (hu.trans ?_ :
        q p = q (unitInterval.symm u, 1))))
      rw [show q (unitInterval.symm u, 1) = g true (unitInterval.symm u) from hqg true _]
      simp [g, sy]
  · obtain ⟨a, u⟩ := p
    rintro (rfl | rfl)
    · rw [show q (a, 0) = g false a from hqg false a, ← hV.2 s hs]
      exact edgeInterval_mem_edges hD hV.1 hs a
    · rw [show q (a, 1) = g true a from hqg true a, ← hV.2 _ hy]
      exact edgeInterval_mem_edges hD hV.1 hy _

end SkeinStructure.Guts.DiscSystem

end
