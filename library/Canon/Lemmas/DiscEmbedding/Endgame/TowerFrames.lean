/-
The cells of the supplier of pieces in the coordinates of their frames.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.TowerPieces

/-!
# Frames of the cells of a tower of pieces

The frame of a torus of a word `u` and a branch `x` is its long handle composed with the isotopy
that places the block of the piece. It is the long handle on the attaching side, and the cells of
the children are the long children of the piece seen in it. So a point of the frame is in the
model of `x :: u` exactly when its coordinates are in the model of the piece.

## Main definitions

* `DiscEmbedding.frame`, `DiscEmbedding.rootFrame`: the frames.

## Main results

* `DiscEmbedding.cellMap_cons_eq`, `DiscEmbedding.cellMap_nil_eq`: the children in the frames.
* `DiscEmbedding.frame_mem_dom_iff`: the models in the frames.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

noncomputable section

attribute [local instance] PlacedFamily.finite ChartedPattern.finite BingWhitehead.Tower.finite
  LevelTori.finite

theorem IsLong.norm_snd_le {R t : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ} {g : C(SolidTorus ℂ, SolidTorus ℂ)}
    (h : IsLong R Φ g) (hR : R ≤ t) {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) :
    (‖(Φ z).2‖ ≤ t ↔ ‖z.2‖ ≤ t) := by
  rcases lt_or_ge ‖z.2‖ R with h2 | h2
  · exact iff_of_true ((h.norm_lt z h1 h2).le.trans hR) (h2.le.trans hR)
  · rw [h.norm_eq h1 h2]

theorem IsLong.norm_snd_lt {R t : ℝ} {Φ : ℂ × ℂ → ℂ × ℂ} {g : C(SolidTorus ℂ, SolidTorus ℂ)}
    (h : IsLong R Φ g) (hR : R ≤ t) {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) :
    (‖(Φ z).2‖ < t ↔ ‖z.2‖ < t) := by
  rcases lt_or_ge ‖z.2‖ R with h2 | h2
  · exact iff_of_true ((h.norm_lt z h1 h2).trans_le hR) (h2.trans_le hR)
  · rw [h.norm_eq h1 h2]

section Isotopy

variable (G : DecompositionSpace.SupportedIsotopy (SolidTorus ℂ) (torusInterior ℂ)) {R : ℝ}

/-- A placed long handle is the long handle on the attaching side. -/
theorem longMap_isotopyHandle_of_norm_fst_eq_one (hR : 0 < R) {z : ℂ × ℂ} (h : ‖z.1‖ = 1) :
    longMap R (isotopyHandle G) z = z := by
  have hi : isotopyHandle G (intoHandle R z) = intoHandle R z :=
    isotopyHandle_of_norm_fst_eq_one G h
  show ((isotopyHandle G (intoHandle R z)).1, max R ‖z.2‖ • (isotopyHandle G (intoHandle R z)).2) = z
  rw [hi]
  exact Prod.ext rfl (smul_inv_smul₀ (lt_max_of_lt_left hR).ne' _)

/-- A placed long handle fills the long handle. -/
theorem exists_longMap_isotopyHandle_eq (hR : 0 < R) {y : ℂ × ℂ} (h : ‖y.1‖ ≤ 1) :
    ∃ z : ℂ × ℂ, ‖z.1‖ ≤ 1 ∧ longMap R (isotopyHandle G) z = y ∧ (‖y.1‖ < 1 → ‖z.1‖ < 1) := by
  obtain ⟨v, hv, he⟩ := exists_isotopyHandle_eq G (intoHandle_mem hR h)
  obtain ⟨z, hz, hzy⟩ := (isHandleMap_isotopyHandle G).exists_longMap_eq hR hv he
  have hz1 : ‖z.1‖ ≤ 1 := hz ▸ (handle_bound hv).1
  refine ⟨z, hz1, hzy, fun hlt => lt_of_le_of_ne hz1 fun e => ?_⟩
  rw [longMap_isotopyHandle_of_norm_fst_eq_one G hR e] at hzy
  rw [← hzy, e] at hlt
  exact lt_irrefl _ hlt

end Isotopy

variable (G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop) (R : ∀ k, RootPiece k)

/-- The tori of a word. -/
abbrev PieceTorus (w : List Bool) : Type := (placedFamily (pieceSupplier G R) w).Index

/-- The node of a torus. -/
def torusNode (w : List Bool) (i : PieceTorus G R w) : TowerNode :=
  ((placedFamily (pieceSupplier G R) w).torus i).node

/-- The chambers of the torus of a word. -/
def torusChambers (u : List Bool) (i : PieceTorus G R u) : ℕ :=
  chamberCount ((placedFamily (pieceSupplier G R) u).torus i).emb
    (show (0 : ℝ) < 1 / (u.length + 1) by positivity)

/-- The piece of a torus and a branch. -/
def torusPiece (x : Bool) (u : List Bool) (i : PieceTorus G R u) :
    BlockPiece (ℂ × ℂ) (torusChambers G R u i) :=
  nodePiece G R (torusNode G R u i) x _

/-- The room of a torus for a branch. -/
def torusRoom (x : Bool) (u : List Bool) (i : PieceTorus G R u) : Set (ℂ × ℂ) :=
  branchRoom G R (torusNode G R u i) x (torusChambers G R u i)

/-- The long handles of the tori. -/
abbrev pieceCell (w : List Bool) (i : PieceTorus G R w) : ℂ × ℂ → ℂ × ℂ :=
  cellMap (pieceSupplier G R) (startHandles G R) (branchHandles G R) w i

/-- The cells of the tori. -/
abbrev pieceCells : TreeCells (prunedTori (pieceSupplier G R)) :=
  towerCells (pieceSupplier G R) (startHandles G R) (branchHandles G R)

/-- The isotopy placing the piece of a torus and a branch. -/
def torusIsotopy (x : Bool) (u : List Bool) (i : PieceTorus G R u) :
    DecompositionSpace.SupportedIsotopy (SolidTorus ℂ) (torusInterior ℂ) :=
  blockIsotopy (show (0 : ℝ) < 1 / (u.length + 1) by positivity)
    (((placedFamily (pieceSupplier G R) u).torus i).block x (by positivity))

/-- The frame of a torus and a branch. -/
def frame (x : Bool) (u : List Bool) (i : PieceTorus G R u) : ℂ × ℂ → ℂ × ℂ :=
  pieceCell G R u i ∘ longMap (cellRadius (x :: u)) (isotopyHandle (torusIsotopy G R x u i))

/-- The number of chambers of the root. -/
def rootChambers : ℕ := chamberCount (ContinuousMap.id (SolidTorus ℂ)) three_pos

/-- The first block needs no chambers: the regions of its children may be big. -/
theorem rootChambers_eq_zero : rootChambers = 0 := by
  refine chamberCount_eq_zero three_pos (lt_of_le_of_lt
    (diam_le_of_forall_dist_le (C := 2) two_pos.le ?_) (by norm_num))
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  rw [Prod.dist_eq, Subtype.dist_eq]
  refine max_le ((dist_le_norm_add_norm _ _).trans ?_) ?_
  · simp only [ContinuousMap.id_apply]
    linarith [BingWhitehead.norm_fst_le p, BingWhitehead.norm_fst_le q]
  · rw [dist_eq_norm]
    exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)

/-- The isotopy placing the first block. -/
def rootIsotopy : DecompositionSpace.SupportedIsotopy (SolidTorus ℂ) (torusInterior ℂ) :=
  blockIsotopy (e := ContinuousMap.id (SolidTorus ℂ)) three_pos
    ((pieceSupplier G R).start rootChambers)

/-- The frame of the root: half the disc, placed. -/
def rootFrame : ℂ × ℂ → ℂ × ℂ :=
  longMap (cellRadius []) (halfHandle ∘ isotopyHandle (rootIsotopy G R))

theorem exists_isLong_rootFrame : ∃ g, IsLong (cellRadius []) (rootFrame G R) g :=
  ⟨_, (isHandleMap_halfHandle.comp (isHandleMap_isotopyHandle _)).isLong (cellRadius_pos [])⟩

theorem exists_isLong_frame (x : Bool) (u : List Bool) (i : PieceTorus G R u) :
    ∃ g, IsLong (cellRadius (x :: u)) (frame G R x u i) g :=
  ⟨_, (isLong_cellMap _ _ _ u i).comp ((isHandleMap_isotopyHandle _).isLong (cellRadius_pos _))
    (cellRadius_le_cons x u)⟩

theorem frame_of_norm_fst_eq_one (x : Bool) (u : List Bool) (i : PieceTorus G R u) {z : ℂ × ℂ}
    (h : ‖z.1‖ = 1) : frame G R x u i z = pieceCell G R u i z :=
  congrArg (pieceCell G R u i)
    (longMap_isotopyHandle_of_norm_fst_eq_one _ (cellRadius_pos _) h)

theorem exists_frame_eq (x : Bool) (u : List Bool) (i : PieceTorus G R u) {y : ℂ × ℂ}
    (h : ‖y.1‖ ≤ 1) : ∃ z : ℂ × ℂ, ‖z.1‖ ≤ 1 ∧ frame G R x u i z = pieceCell G R u i y ∧
      (‖y.1‖ < 1 → ‖z.1‖ < 1) := by
  obtain ⟨z, hz, he, hz'⟩ :=
    exists_longMap_isotopyHandle_eq (torusIsotopy G R x u i) (cellRadius_pos (x :: u)) h
  exact ⟨z, hz, congrArg _ he, hz'⟩

theorem frame_mem_cell (x : Bool) (u : List Bool) (i : PieceTorus G R u) {z : ℂ × ℂ}
    (h : ‖z.1‖ ≤ 1) : frame G R x u i z ∈ pieceCell G R u i '' {y | ‖y.1‖ ≤ 1} :=
  ⟨_, ((isHandleMap_isotopyHandle _).isLong (cellRadius_pos _)).mapsTo h, rfl⟩

theorem frame_mem_openCell (x : Bool) (u : List Bool) (i : PieceTorus G R u) {z : ℂ × ℂ}
    (h : ‖z.1‖ < 1) : frame G R x u i z ∈ pieceCell G R u i '' {y | ‖y.1‖ < 1} :=
  ⟨_, ((isHandleMap_isotopyHandle _).isLong (cellRadius_pos _)).mapsTo_open h, rfl⟩

/-- A child in the frame of its parent. -/
theorem cellMap_cons_eq (x : Bool) (u : List Bool) (c : PieceTorus G R (x :: u)) {z : ℂ × ℂ}
    (h : ‖z.1‖ ≤ 1) : pieceCell G R (x :: u) c z = frame G R x u c.1
      (longMap (cellRadius (x :: u)) ((torusPiece G R x u c.1).handles.map c.2) z) :=
  congrArg (pieceCell G R u c.1) (((torusPiece G R x u c.1).handles.isHandleMap c.2).longMap_comp
    (cellRadius_pos (x :: u)) (isotopyHandle (torusIsotopy G R x u c.1)) h)

/-- A first torus in the frame of the root. -/
theorem cellMap_nil_eq (c : PieceTorus G R []) {z : ℂ × ℂ} (h : ‖z.1‖ ≤ 1) :
    pieceCell G R [] c z =
      rootFrame G R (longMap (cellRadius []) ((R rootChambers).handles.map c) z) :=
  ((R rootChambers).handles.isHandleMap c).longMap_comp (cellRadius_pos [])
    (halfHandle ∘ isotopyHandle (rootIsotopy G R)) h

theorem rootFrame_of_norm_fst_eq_one {z : ℂ × ℂ} (h : ‖z.1‖ = 1) :
    rootFrame G R z = ((1 / 2 : ℝ) • z.1, z.2) := by
  have hi : isotopyHandle (rootIsotopy G R) (intoHandle (cellRadius []) z) =
      intoHandle (cellRadius []) z := isotopyHandle_of_norm_fst_eq_one _ h
  show (((halfHandle ∘ isotopyHandle (rootIsotopy G R)) (intoHandle (cellRadius []) z)).1,
    max (cellRadius []) ‖z.2‖ •
      ((halfHandle ∘ isotopyHandle (rootIsotopy G R)) (intoHandle (cellRadius []) z)).2) = _
  rw [comp_apply, hi]
  exact Prod.ext rfl (smul_inv_smul₀ (lt_max_of_lt_left (cellRadius_pos [])).ne' _)

theorem norm_rootFrame_fst_le {z : ℂ × ℂ} (h : ‖z.1‖ ≤ 1) : ‖(rootFrame G R z).1‖ ≤ 1 / 2 := by
  show ‖(1 / 2 : ℝ) • (isotopyHandle (rootIsotopy G R) (intoHandle (cellRadius []) z)).1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [(handle_bound ((isHandleMap_isotopyHandle (rootIsotopy G R)).mapsTo
    (intoHandle_mem (cellRadius_pos []) h))).1]

/-- The root frame fills half the long handle. -/
theorem exists_rootFrame_eq {y : ℂ × ℂ} (h : ‖y.1‖ ≤ 1 / 2) :
    ∃ z : ℂ × ℂ, ‖z.1‖ ≤ 1 ∧ rootFrame G R z = y := by
  set r := cellRadius [] with hr
  have hr0 : 0 < r := cellRadius_pos []
  have h2 : ((2 : ℝ) • (intoHandle r y).1, (intoHandle r y).2) ∈ closedBall (0 : ℂ × ℂ) 1 := by
    refine mem_handle ?_ (handle_bound (intoHandle_mem hr0 (h.trans (by norm_num)))).2
    rw [norm_smul, Real.norm_two]
    linarith [show ‖(intoHandle r y).1‖ = ‖y.1‖ from rfl]
  obtain ⟨v, hv, he⟩ := exists_isotopyHandle_eq (rootIsotopy G R) h2
  have hF := isHandleMap_halfHandle.comp (isHandleMap_isotopyHandle (rootIsotopy G R))
  obtain ⟨z, hz, hzy⟩ := hF.exists_longMap_eq hr0 hv (y := y) (by
    rw [comp_apply, he, halfHandle, smul_smul]
    norm_num)
  exact ⟨z, hz ▸ (handle_bound hv).1, hzy⟩

variable {G R}

theorem mem_dom_iff {w : List Bool} {z : ℂ × ℂ} : z ∈ (pieceCells G R).dom w ↔
    ‖z.1‖ ≤ 2 ∧ ‖z.2‖ ≤ topRadius w ∧ ∀ i : PieceTorus G R w,
      w.getLast? ≠ some true → z ∉ pieceCell G R w i '' {y | ‖y.1‖ < 1} := by
  refine ⟨fun h => ⟨mem_closedBall_zero_iff.1 h.1.1, mem_closedBall_zero_iff.1 h.1.2,
    fun i hw hm => h.2 (mem_iUnion.2 ⟨⟨i, hw⟩, hm⟩)⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩, fun hm => ?_⟩⟩
  obtain ⟨⟨i, hw⟩, hi⟩ := mem_iUnion.1 hm
  exact h3 i hw hi

theorem mem_lowDom_iff {w : List Bool} {z : ℂ × ℂ} : z ∈ (pieceCells G R).lowDom w ↔
    ‖z.1‖ ≤ 2 ∧ ‖z.2‖ < bottomRadius w ∧ ∀ i : PieceTorus G R w,
      w.getLast? ≠ some true → z ∉ pieceCell G R w i '' {y | ‖y.1‖ ≤ 1} := by
  refine ⟨fun h => ⟨mem_closedBall_zero_iff.1 h.1.1, mem_ball_zero_iff.1 h.1.2,
    fun i hw hm => h.2 (mem_iUnion.2 ⟨⟨i, hw⟩, hm⟩)⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨⟨mem_closedBall_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩, fun hm => ?_⟩⟩
  obtain ⟨⟨i, hw⟩, hi⟩ := mem_iUnion.1 hm
  exact h3 i hw hi

theorem norm_pieceCell_fst_le (w : List Bool) (i : PieceTorus G R w) {z : ℂ × ℂ}
    (h : ‖z.1‖ ≤ 1) : ‖(pieceCell G R w i z).1‖ ≤ 1 :=
  (isLong_cellMap _ _ _ w i).mapsTo h

/-- A point of a frame in a child cell is one of that child. -/
theorem exists_child_of_frame_eq {x : Bool} {u : List Bool} {i : PieceTorus G R u}
    {c : PieceTorus G R (x :: u)} {y q : ℂ × ℂ} (hy : ‖y.1‖ ≤ 1) (hq : ‖q.1‖ ≤ 1)
    (he : pieceCell G R (x :: u) c q = frame G R x u i y) :
    ∃ d, longMap (cellRadius (x :: u)) ((torusPiece G R x u i).handles.map d) q = y := by
  obtain ⟨j, c⟩ := c
  set F := (torusPiece G R x u j).handles
  have hL := (F.isHandleMap c).isLong (cellRadius_pos (x :: u))
  rw [cellMap_cons_eq G R x u ⟨j, c⟩ hq] at he
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (disjoint_cellMap _ _ _ u hne) (frame_mem_cell G R x u j (hL.mapsTo hq))
      (he ▸ frame_mem_cell G R x u i hy)
  obtain ⟨g, hg⟩ := exists_isLong_frame G R x u j
  exact ⟨c, hg.injOn (hL.mapsTo hq) hy he⟩

/-- The model of a word in a frame is the model of the piece. -/
theorem frame_mem_dom_iff {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true)
    (i : PieceTorus G R u) {y : ℂ × ℂ} (hy : ‖y.1‖ ≤ 1) :
    frame G R x u i y ∈ (pieceCells G R).dom (x :: u) ↔ y ∈ blockDom (cellRadius (x :: u))
      (topRadius (x :: u)) (torusPiece G R x u i).handles.map := by
  obtain ⟨g, hg⟩ := exists_isLong_frame G R x u i
  rw [mem_dom_iff]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨⟨hy, (hg.norm_snd_le (cellRadius_lt_topRadius _).le hy).1 h2⟩, fun hm => ?_⟩
    obtain ⟨c, q, hq, hqy⟩ := mem_iUnion.1 hm
    refine h3 ⟨i, c⟩ hv ⟨q, hq, ?_⟩
    rw [cellMap_cons_eq G R x u ⟨i, c⟩ (le_of_lt (α := ℝ) hq), hqy]
  · rintro ⟨⟨-, h2⟩, h3⟩
    refine ⟨(hg.mapsTo hy).trans one_le_two,
      (hg.norm_snd_le (cellRadius_lt_topRadius _).le hy).2 h2, fun c _ hm => ?_⟩
    obtain ⟨q, hq, he⟩ := hm
    obtain ⟨d, hd⟩ := exists_child_of_frame_eq hy (le_of_lt (α := ℝ) hq) he
    exact h3 (mem_iUnion.2 ⟨d, q, hq, hd⟩)

/-- What is below the levels of the piece is below the levels of the word. -/
theorem frame_mem_lowDom {x : Bool} {u : List Bool} (i : PieceTorus G R u) {y : ℂ × ℂ}
    (hy : y ∈ blockLow (cellRadius (x :: u)) (bottomRadius (x :: u))
      (torusPiece G R x u i).handles.map) :
    frame G R x u i y ∈ (pieceCells G R).lowDom (x :: u) := by
  obtain ⟨g, hg⟩ := exists_isLong_frame G R x u i
  have hy1 := hy.1.1.le
  refine mem_lowDom_iff.2 ⟨(hg.mapsTo hy1).trans one_le_two,
    (hg.norm_snd_lt (cellRadius_lt _).le hy1).2 hy.1.2, fun c _ hm => ?_⟩
  obtain ⟨q, hq, he⟩ := hm
  obtain ⟨d, hd⟩ := exists_child_of_frame_eq hy1 hq he
  exact hy.2 (mem_iUnion.2 ⟨d, q, hq, hd⟩)

end

end DiscEmbedding
