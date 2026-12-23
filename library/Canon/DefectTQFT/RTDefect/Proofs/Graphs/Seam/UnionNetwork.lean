/-
The network of a glued sheet made of pieces and bubbles.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamPieces

/-!
# The network of a glued sheet

Over every common circle a bubble is put, from which two segments run to the fields of the two
sides.  With the parts of the pieces this is a network of the whole sheet, which nearly follows the
prescription: the coupons over the common circles are its waiting squares.

## Main definitions

* `FieldTheoryResults.RTDefect.SeamFill`: bubbles and segments over the common circles.
* `FieldTheoryResults.RTDefect.SeamFill.gluing`: the glued network.

## Main results

* `FieldTheoryResults.RTDefect.SeamFill.trace_eq`: its points.
* `FieldTheoryResults.RTDefect.SeamFill.trace_iff`: outside the open strips they are those of the pieces.
-/

open Set Function CategoryTheory MonoidalCategory
open DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare outward)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

/-- The slot of a bubble towards a side. -/
def sideSlot (s : Bool) : Fin 2 := bif s then 1 else 0

/-- The two sides have different slots. -/
theorem sideSlot_injective : Function.Injective sideSlot := by
  decide

/-- Every slot is that of a side. -/
theorem exists_sideSlot (j : Fin 2) : ∃ s, sideSlot s = j := by
  revert j
  decide

namespace SeamPieces

/-- The open strips of a common circle in the sheet. -/
def openStrip (S : SeamPieces Y) (l : S.Seam) : Set Y.carrier :=
  ⋃ s, S.union.map _ '' {x | x ∈ S.union.strip l s ∧ S.union.depth _ x < 1}

end SeamPieces

open scoped Manifold ContDiff

/-- Bubbles and segments over the common circles. -/
structure SeamFill (S : SeamPieces Y) where
  /-- The slots of the bubbles. -/
  bubblePt : S.Seam → Fin 2 → Y.carrier
  /-- Their directions. -/
  bubbleVec : S.Seam → Fin 2 → EuclideanSpace ℝ (Fin 2)
  /-- The bubbles. -/
  bubble : ∀ l, LocalPart Y 2 (bubblePt l) (bubbleVec l) (fun _ => true) (fun _ => A)
  /-- They are made of vertices and edges. -/
  bubble_shape : ∀ l c,
    ((bubble l).kind c = .vertex ∧ (bubble l).legs c false = [] ∧
        ((bubble l).legs c true).length = 3 ∧ (bubble l).morph c = Arrow.mk (vertexMorphism A)) ∨
      ((bubble l).kind c = .edge ∧ ((bubble l).legs c false).length = 2 ∧
        (bubble l).legs c true = [] ∧ (bubble l).morph c = Arrow.mk (edgeMorphism A))
  /-- Their ribbons carry `A`. -/
  bubble_colour : ∀ l r, (bubble l).colour r = A
  /-- Their inner ribbons run from vertices into edges. -/
  bubble_inner : ∀ l r, (∃ c, Sum.inl r ∈ (bubble l).legs c true) ∧
    ∃ c, (bubble l).kind c = .edge ∧ Sum.inl r ∈ (bubble l).legs c false
  /-- They are connected. -/
  bubble_connected : ∀ l, IsPreconnected (bubble l).image
  /-- They lie in the strips. -/
  bubble_strip : ∀ l, (bubble l).image ⊆ S.openStrip l
  /-- They avoid the pieces. -/
  bubble_side : ∀ l i, Disjoint (bubble l).image (S.side i).image
  /-- The segments. -/
  seg : S.Seam → Bool → ℝ → Y.carrier
  /-- They are smooth. -/
  seg_smooth : ∀ l s, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (seg l s) (Icc 0 1)
  /-- They are regular. -/
  seg_regular : ∀ l s, ∀ u ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg l s) (Icc 0 1) u 1 ≠ 0
  /-- They lie in the strips. -/
  seg_strip : ∀ l s, ∀ u ∈ Icc (0 : ℝ) 1, seg l s u ∈ S.openStrip l
  /-- The two of a circle are embedded and apart. -/
  seg_injective : ∀ l s s', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
    seg l s u = seg l s' u' → s = s' ∧ u = u'
  /-- They begin at the bubble. -/
  seg_zero : ∀ l s, seg l s 0 = bubblePt l (sideSlot s)
  /-- They begin in the direction of the slot. -/
  seg_velocity_zero : ∀ l s, ∃ c > (0 : ℝ),
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg l s) (Icc 0 1) 0 1 : EuclideanSpace ℝ (Fin 2)) =
      c • bubbleVec l (sideSlot s)
  /-- They end where the legs end. -/
  seg_one : ∀ l s, seg l s 1 = S.union.map _ ((S.net _).strand (S.leg l s) 1).1
  /-- They end in the direction of the legs. -/
  seg_velocity_one : ∀ l s, ∃ c > (0 : ℝ),
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg l s) (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2)) =
      c • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (fun u => S.union.map _ ((S.net _).strand (S.leg l s) u).1) (Icc 0 1) 1 1 :
          EuclideanSpace ℝ (Fin 2))
  /-- They leave the bubble at once. -/
  seg_bubble : ∀ l s, ∀ u ∈ Icc (0 : ℝ) 1, seg l s u ∈ (bubble l).image → u = 0
  /-- They meet a piece only at their ends. -/
  seg_side : ∀ l s i, ∀ u ∈ Icc (0 : ℝ) 1, seg l s u ∈ (S.side i).image →
    i = S.union.own l s ∧ u = 1

namespace SeamPieces

variable (S : SeamPieces Y)

/-- The circle and side of a slot of a piece. -/
theorem exists_slotSeam (i : S.Index) (j : Fin (S.slotCount i)) :
    ∃ p : S.Seam × Bool,
      (⟨S.union.own p.1 p.2, S.leg p.1 p.2⟩ : Σ i, Fin (S.net i).graph.ribbons) =
        ⟨i, S.slotRibbon i j⟩ := by
  obtain ⟨l, s, e⟩ := S.mem_range_slotRibbon.1 (mem_range_self j)
  exact ⟨(l, s), e⟩

/-- The circle and side of a slot of a piece. -/
def slotSeam (i : S.Index) (j : Fin (S.slotCount i)) : S.Seam × Bool :=
  (S.exists_slotSeam i j).choose

/-- Its leg is at the slot. -/
theorem leg_slotSeam (i : S.Index) (j : Fin (S.slotCount i)) :
    (⟨S.union.own (S.slotSeam i j).1 (S.slotSeam i j).2,
      S.leg (S.slotSeam i j).1 (S.slotSeam i j).2⟩ : Σ i, Fin (S.net i).graph.ribbons) =
      ⟨i, S.slotRibbon i j⟩ :=
  (S.exists_slotSeam i j).choose_spec

/-- The legs of different circles and sides are different. -/
theorem leg_injective {l l' : S.Seam} {s s' : Bool}
    (h : (⟨S.union.own l s, S.leg l s⟩ : Σ i, Fin (S.net i).graph.ribbons) =
      ⟨S.union.own l' s', S.leg l' s'⟩) : l = l' ∧ s = s' := by
  have key : ∀ {i i' : S.Index} {b : (S.sheet i).Bdry} {b' : (S.sheet i').Bdry}
      {r : Fin (S.net i).graph.ribbons} {r' : Fin (S.net i').graph.ribbons},
      (⟨i, r⟩ : Σ i, Fin (S.net i).graph.ribbons) = ⟨i', r'⟩ → (S.net i).IsBoundaryLeg b r →
      (S.net i').IsBoundaryLeg b' r' → (⟨i, b⟩ : Σ i, (S.sheet i).Bdry) = ⟨i', b'⟩ := by
    intro i i' b b' r r' e hb hb'
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    rw [(S.boundaryLeg_unique hb hb').2 rfl]
  exact S.port_injective (key h (S.isBoundaryLeg_leg l s) (S.isBoundaryLeg_leg l' s'))

/-- Every side of a circle has a slot. -/
theorem exists_slot (l : S.Seam) (s : Bool) :
    ∃ j, S.slotRibbon (S.union.own l s) j = S.leg l s ∧
      S.slotSeam (S.union.own l s) j = (l, s) := by
  obtain ⟨j, hj⟩ := S.mem_range_slotRibbon (i := S.union.own l s) |>.2 ⟨l, s, rfl⟩
  refine ⟨j, hj, ?_⟩
  have h := S.leg_slotSeam (S.union.own l s) j
  rw [hj] at h
  obtain ⟨h1, h2⟩ := S.leg_injective h
  exact Prod.ext h1 h2

/-- A leg carries `A`. -/
theorem colour_leg (l : S.Seam) (s : Bool) :
    (S.net _).colouring.ribbon (S.leg l s) = A := by
  obtain ⟨c, hc, hr⟩ := S.isBoundaryLeg_leg l s
  have h := (S.net _).bottom_getElem? ((S.isFRS _).1.1 c) hr
  rw [hc] at h
  simp only [CouponKind.bottom, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h
  rw [← h, (S.wall _).colour_eq]

/-- Strips of different circles are apart. -/
theorem openStrip_disjoint {l l' : S.Seam} (h : l ≠ l') :
    Disjoint (S.openStrip l) (S.openStrip l') := disjoint_left.2 fun y hy hy' => by
  obtain ⟨s, x, ⟨hx, -⟩, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨s', x', ⟨hx', -⟩, e⟩ := mem_iUnion.1 hy'
  rcases S.union.eq_cases ⟨_, x'⟩ ⟨_, x⟩ e with e' | ⟨m, r, z, e', e''⟩
  · exact h (S.union.strip_unique hx' hx e').1.symm
  · exact h ((S.union.strip_unique hx (S.union.rim_mem_strip m (!r) z) e'').1.trans
      (S.union.strip_unique hx' (S.union.rim_mem_strip m r z) e').1.symm)

end SeamPieces

namespace SeamFill

variable {S : SeamPieces Y} (F : SeamFill S)

/-- The number of slots at a place. -/
abbrev size : S.Index ⊕ S.Seam → ℕ
  | .inl i => S.slotCount i
  | .inr _ => 2

/-- The slot points. -/
def pt : ∀ P : S.Index ⊕ S.Seam, Fin (size P) → Y.carrier
  | .inl i => S.slotPt i
  | .inr l => F.bubblePt l

/-- The directions at the slots. -/
def vec : ∀ P : S.Index ⊕ S.Seam, Fin (size P) → EuclideanSpace ℝ (Fin 2)
  | .inl i => fun j => slotVec (S.net i) (S.union.map i) (S.slotRibbon i j)
  | .inr l => F.bubbleVec l

/-- The bases at the slots. -/
def out : ∀ P : S.Index ⊕ S.Seam, Fin (size P) → Bool
  | .inl _ => fun _ => false
  | .inr _ => fun _ => true

/-- The colours at the slots. -/
def col : ∀ P : S.Index ⊕ S.Seam, Fin (size P) → C
  | .inl i => fun j => (S.net i).colouring.ribbon (S.slotRibbon i j)
  | .inr _ => fun _ => A

/-- The parts. -/
def part : ∀ P : S.Index ⊕ S.Seam, LocalPart Y (size P) (F.pt P) (F.vec P) (out P) (col P)
  | .inl i => S.side i
  | .inr l => F.bubble l

/-- The segment at a slot. -/
def slot : ∀ P : S.Index ⊕ S.Seam, Fin (size P) → S.Seam × Bool
  | .inl i => S.slotSeam i
  | .inr l => fun j => (l, (exists_sideSlot j).choose)

/-- **The glued network.** -/
def gluing : Gluing Y where
  Place := S.Index ⊕ S.Seam
  fintypePlace := Fintype.ofFinite _
  size := size
  pt := F.pt
  vec := F.vec
  out := out
  col := col
  part := F.part
  Seg := S.Seam × Bool
  fintypeSeg := Fintype.ofFinite _
  seg p := F.seg p.1 p.2
  segColour _ := A
  slot := slot
  slot_unique P P' j j' h ho := by
    rcases P with i | l <;> rcases P' with i' | l' <;> simp only [out, Bool.false_eq_true,
      Bool.true_eq_false] at ho
    · have e := ((S.leg_slotSeam i j).symm.trans (show _ = _ from congrArg
        (fun p : S.Seam × Bool =>
          (⟨S.union.own p.1 p.2, S.leg p.1 p.2⟩ : Σ i, Fin (S.net i).graph.ribbons)) h)).trans
        (S.leg_slotSeam i' j')
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
      rw [S.slotRibbon_injective i (eq_of_heq e)]
    · obtain ⟨rfl, hs⟩ := Prod.mk.inj h
      rw [← (exists_sideSlot j).choose_spec, ← (exists_sideSlot j').choose_spec, hs]
  slot_point P j := by
    rcases P with i | l
    · show F.seg (S.slotSeam i j).1 (S.slotSeam i j).2 (level true) = _
      rw [show level true = (1 : ℝ) from rfl, F.seg_one]
      exact congrArg (fun p : Σ i, Fin (S.net i).graph.ribbons =>
        S.union.map p.1 ((S.net p.1).strand p.2 1).1) (S.leg_slotSeam i j)
    · show F.seg l _ (level false) = _
      rw [show level false = (0 : ℝ) from rfl, F.seg_zero]
      exact congrArg (F.bubblePt l) (exists_sideSlot j).choose_spec
  slot_velocity P j := by
    rcases P with i | l
    · obtain ⟨c, hc, h⟩ := F.seg_velocity_one (S.slotSeam i j).1 (S.slotSeam i j).2
      refine ⟨c, hc, ?_⟩
      show -outward true • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (F.seg (S.slotSeam i j).1 (S.slotSeam i j).2) (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2)) = _
      refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => -outward true • w) h).trans ?_
      refine ((smul_smul (-outward true) c _).trans ((congrArg (fun a : ℝ => a • _)
        (mul_comm (-outward true) c)).trans (smul_smul c (-outward true) _).symm)).trans ?_
      refine congrArg (fun w : EuclideanSpace ℝ (Fin 2) => c • w)
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => -outward true • w) ?_)
      exact congrArg (fun p : Σ i, Fin (S.net i).graph.ribbons =>
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => S.union.map p.1 ((S.net p.1).strand p.2 u).1)
          (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2))) (S.leg_slotSeam i j)
    · obtain ⟨c, hc, h⟩ := F.seg_velocity_zero l (exists_sideSlot j).choose
      refine ⟨c, hc, ?_⟩
      show -outward false • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (F.seg l (exists_sideSlot j).choose) (Icc 0 1) 0 1 : EuclideanSpace ℝ (Fin 2)) = _
      rw [h]
      show -outward false • c • F.bubbleVec l (sideSlot _) = c • F.bubbleVec l j
      rw [(exists_sideSlot j).choose_spec]
      simp [outward]
  slot_colour P j := by
    rcases P with i | l
    · show A = (S.net i).colouring.ribbon (S.slotRibbon i j)
      refine (S.colour_leg (S.slotSeam i j).1 (S.slotSeam i j).2).symm.trans ?_
      exact congrArg (fun p : Σ i, Fin (S.net i).graph.ribbons =>
        (S.net p.1).colouring.ribbon p.2) (S.leg_slotSeam i j)
    · rfl
  seg_smooth p := F.seg_smooth p.1 p.2
  seg_regular p := F.seg_regular p.1 p.2
  seg_injective p p' u hu u' hu' h := by
    obtain ⟨l, s⟩ := p
    obtain ⟨l', s'⟩ := p'
    obtain rfl : l = l' := by
      by_contra hne
      exact (S.openStrip_disjoint hne).notMem_of_mem_left (F.seg_strip l s u hu)
        (h ▸ F.seg_strip l' s' u' hu')
    obtain ⟨rfl, rfl⟩ := F.seg_injective l s s' u hu u' hu' h
    exact ⟨rfl, rfl⟩
  apart P P' hne := by
    rcases P with i | l <;> rcases P' with i' | l'
    · refine disjoint_left.2 fun y hy hy' => hne ?_
      change y ∈ (S.side i).image at hy
      change y ∈ (S.side i').image at hy'
      rw [S.image_side] at hy hy'
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨x', hx', e⟩ := hy'
      exact congrArg (fun p : Σ i, (S.sheet i).carrier => (Sum.inl p.1 : S.Index ⊕ S.Seam))
        (S.eq_of_map_core hx e.symm)
    · exact (F.bubble_side l' i).symm
    · exact F.bubble_side l i'
    · exact (S.openStrip_disjoint fun e => hne (congrArg Sum.inr e)).mono
        (F.bubble_strip l) (F.bubble_strip l')
  seg_part P p u hu h := by
    obtain ⟨l, s⟩ := p
    rcases P with i | l'
    · obtain ⟨rfl, rfl⟩ := F.seg_side l s i u hu h
      obtain ⟨j, -, hj⟩ := S.exists_slot l s
      exact ⟨j, hj, rfl⟩
    · obtain rfl : l' = l := by
        by_contra hne
        exact (S.openStrip_disjoint hne).notMem_of_mem_left (F.bubble_strip l' h)
          (F.seg_strip l s u hu)
      obtain rfl := F.seg_bubble l' s u hu h
      exact ⟨sideSlot s, Prod.ext rfl (sideSlot_injective (exists_sideSlot _).choose_spec), rfl⟩

/-- The glued network. -/
abbrev network : Network Y := F.gluing.network

/-- **The points of the glued network.** -/
theorem trace_eq : F.network.trace = (⋃ i, S.union.map i '' S.core i) ∪
    ((⋃ l, (F.bubble l).image) ∪ ⋃ p : S.Seam × Bool, F.seg p.1 p.2 '' Icc 0 1) := by
  show F.gluing.network.trace = _
  rw [Gluing.trace_network]
  show (⋃ P : S.Index ⊕ S.Seam, (F.part P).image) ∪
    ⋃ p : S.Seam × Bool, F.seg p.1 p.2 '' Icc 0 1 = _
  rw [iUnion_sum, union_assoc]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) rfl
  exact S.image_side i

/-- A point of the bubble or of a segment is in an open strip. -/
theorem mem_openStrip {y : Y.carrier}
    (hy : y ∈ (⋃ l, (F.bubble l).image) ∪ ⋃ p : S.Seam × Bool, F.seg p.1 p.2 '' Icc 0 1) :
    ∃ l, y ∈ S.openStrip l := by
  rcases hy with hy | hy
  · obtain ⟨l, hy⟩ := mem_iUnion.1 hy
    exact ⟨l, F.bubble_strip l hy⟩
  · obtain ⟨⟨l, s⟩, u, hu, rfl⟩ := mem_iUnion.1 hy
    exact ⟨l, F.seg_strip l s u hu⟩

/-- A point of an open strip is the image of no point of depth `1` or more and of none over a kept
part. -/
theorem notMem_of_openStrip {l : S.Seam} {i : S.Index} {x : (S.sheet i).carrier}
    (h : S.union.map i x ∈ S.openStrip l) :
    S.union.depth i x < 1 ∧
      x ∉ collarOver (S.union.depth i) (S.union.proj i) (S.union.kept i) := by
  obtain ⟨s, y, ⟨hy, hd⟩, e⟩ := mem_iUnion.1 h
  rcases S.union.eq_cases ⟨_, y⟩ ⟨i, x⟩ e with e' | ⟨m, r, z, -, e'⟩
  · obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e'
    obtain rfl := eq_of_heq e'
    exact ⟨hd, fun hx => S.union.notMem_strip hx hy⟩
  · obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e'
    obtain rfl := eq_of_heq e'
    refine ⟨?_, fun hx => S.union.notMem_strip hx (S.union.rim_mem_strip m (!r) z)⟩
    rw [((S.union.isCollar _).1.eq_zero_iff _).2 (S.union.rim_mem_boundary m (!r) z)]
    exact one_pos

/-- **Outside the open strips the points are those of the pieces.** -/
theorem trace_iff {i : S.Index} {x : (S.sheet i).carrier}
    (hx : 1 ≤ S.union.depth i x ∨
      x ∈ collarOver (S.union.depth i) (S.union.proj i) (S.union.kept i)) :
    S.union.map i x ∈ F.network.trace ↔ x ∈ S.core i := by
  rw [F.trace_eq]
  refine ⟨fun h => ?_, fun h => Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩)⟩
  rcases h with h | h
  · obtain ⟨j, y, hy, e⟩ := mem_iUnion.1 h
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (S.eq_of_map_core hy e)
    exact eq_of_heq e' ▸ hy
  · obtain ⟨l, hl⟩ := F.mem_openStrip h
    obtain ⟨h1, h2⟩ := notMem_of_openStrip hl
    exact absurd hx (not_or.2 ⟨not_le.2 h1, h2⟩)

end SeamFill

end FieldTheoryResults.RTDefect

end
