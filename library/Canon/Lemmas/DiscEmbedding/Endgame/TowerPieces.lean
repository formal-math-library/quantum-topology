/-
The pieces of towers along the tree of words, from an extension step.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.DiscEmbedding.Endgame.TowerCells

/-!
# Pieces of towers along the tree of words

A piece of a tower for a word `v` is a block of model handles for a torus, an embedding of the long
handle up to the top radius of `v` less the open children, a small region for each child and in it
an open room, off the piece, where that child is to be extended. An extension step says: whenever
an attaching map with a room is good, there are pieces for the upper branch, for every number of
chambers and as fine as any open cover of the room, which are good at all children and have, in
their part below the levels off the regions of their children, such pieces for the lower branch; at
the empty word, whose upper branch is pruned, the pieces are for the lower branch. The space in
which the pieces are mapped is arbitrary; from a good first block and a step in `ℂ × ℂ` we get the
supplier of blocks whose states are these attaching maps and rooms, good along the pruned tree.

## Main definitions

* `DiscEmbedding.BlockPiece`, `DiscEmbedding.BlockPiece.IsExtension`: pieces.
* `DiscEmbedding.IsExtensionStep`: the step.
* `DiscEmbedding.pieceSupplier`: the supplier.

## Main results

* `DiscEmbedding.isExtensionFor_piece`: every piece of the supplier extends.
* `DiscEmbedding.placedFamily_pieceSupplier`: every torus of a word carries a good node of the
  word.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

noncomputable section

attribute [local instance] PlacedFamily.finite ChartedPattern.finite BingWhitehead.Tower.finite

/-- The side of the long handle up to a radius. -/
def edge (t : ℝ) : Set (ℂ × ℂ) := {z | ‖z.1‖ = 1 ∧ ‖z.2‖ ≤ t}

/-- The long handle up to a radius less the open long children. -/
def blockDom {C : Type*} (r t : ℝ) (F : C → ℂ × ℂ → ℂ × ℂ) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ t} \ ⋃ c, longMap r (F c) '' {z | ‖z.1‖ < 1}

/-- The open long handle below a radius less the closed long children. -/
def blockLow {C : Type*} (r t : ℝ) (F : C → ℂ × ℂ → ℂ × ℂ) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < t} \ ⋃ c, longMap r (F c) '' {z | ‖z.1‖ ≤ 1}

theorem edge_mono {s t : ℝ} (h : s ≤ t) : edge s ⊆ edge t := fun _ hz => ⟨hz.1, hz.2.trans h⟩

theorem blockLow_subset_blockDom {C : Type*} {r s t : ℝ} (h : s ≤ t) (F : C → ℂ × ℂ → ℂ × ℂ) :
    blockLow r s F ⊆ blockDom r t F :=
  sdiff_subset_sdiff (fun _ hz => ⟨hz.1.le, hz.2.le.trans h⟩)
    (iUnion_mono fun _ => image_mono fun _ hz => le_of_lt (α := ℝ) hz)

theorem cellRadius_lt_topRadius (w : List Bool) : cellRadius w < topRadius w :=
  (cellRadius_lt w).trans (bottomRadius_lt_topRadius w)

/-- The same block with other states. -/
def Block.relabel {Node Node' : Type*} {k : ℕ} (B : Block Node k)
    (next : ∀ j, (B.pattern j).Index → Node') : Block Node' k where
  tower := B.tower
  root := B.root
  length := B.length
  count_eq_zero := B.count_eq_zero
  pattern := B.pattern
  next := next

/-- The handles of a block with other states. -/
def Block.Handles.relabel {Node Node' : Type*} {k : ℕ} {B : Block Node k} (h : B.Handles)
    (next : ∀ j, (B.pattern j).Index → Node') : (B.relabel next).Handles where
  map := h.map
  isHandleMap := h.isHandleMap
  norm_fst_lt := h.norm_fst_lt
  disjoint := h.disjoint

/-- The attaching edge of a long child lies in the model of its block. -/
theorem Block.Handles.longMap_mem_blockDom {Node : Type*} {k : ℕ} {B : Block Node k}
    (h : B.Handles) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (c : Σ j, (B.pattern j).Index)
    {z : ℂ × ℂ} (hz : z ∈ edge t) : longMap r (h.map c) z ∈ blockDom r t h.map := by
  have hF := h.isHandleMap
  have hL := fun d => (hF d).isLong hr
  refine ⟨⟨(hL c).mapsTo hz.1.le, ?_⟩, fun hm => ?_⟩
  · rcases lt_or_ge ‖z.2‖ r with h' | h'
    · exact (((hL c).norm_lt z hz.1.le h').trans_le hrt).le
    · exact ((hL c).norm_eq hz.1.le h').trans_le hz.2
  obtain ⟨d, q, hq, he⟩ := mem_iUnion.1 hm
  by_cases hcd : d = c
  · subst hcd
    rw [(hL d).injOn (le_of_lt (α := ℝ) hq) hz.1.le he] at hq
    exact (ne_of_lt (α := ℝ) hq) hz.1
  · exact disjoint_left.1 ((hF d).disjoint_longMap hr (hF c) (h.disjoint hcd))
      ⟨q, le_of_lt (α := ℝ) hq, he⟩ ⟨z, hz.1.le, rfl⟩

/-- The components at the end of a block. -/
abbrev Block.Child {Node : Type*} {k : ℕ} (B : Block Node k) : Type :=
  Σ j, (B.pattern j).Index

/-- A piece of a tower: a block with handles, a map of its model, and regions and rooms for the
children. -/
structure BlockPiece (X : Type*) (k : ℕ) where
  /-- The block. -/
  block : Block Unit k
  /-- The handles of its last components. -/
  handles : block.Handles
  /-- The map of the model. -/
  map : ℂ × ℂ → X
  /-- The region of a child. -/
  region : block.Child → Set X
  /-- The room for a child. -/
  room : block.Child → Set X

namespace BlockPiece

variable {X : Type*} {k : ℕ} (P : BlockPiece X k)

/-- The attaching map of a child, for the word of the piece. -/
def attach (v : List Bool) (c : P.block.Child) (z : ℂ × ℂ) : X :=
  P.map (longMap (cellRadius v) (P.handles.map c) z)

/-- The part of a piece below the levels of its word, off the regions of its children. -/
def lowRoom (v : List Bool) : Set X :=
  P.map '' blockLow (cellRadius v) (bottomRadius v) P.handles.map \ ⋃ c, P.region c

/-- A piece for the word `v` extends the attaching map `α` into the room `V`, with the regions of
children as fine as the family `𝒰`. -/
structure IsExtension [TopologicalSpace X] (v : List Bool) (α : ℂ × ℂ → X) (V : Set X)
    (𝒰 : Set (Set X)) : Prop where
  continuousOn : ContinuousOn P.map (blockDom (cellRadius v) (topRadius v) P.handles.map)
  injOn : InjOn P.map (blockDom (cellRadius v) (topRadius v) P.handles.map)
  eqOn_edge : EqOn P.map α (edge (topRadius v))
  mapsTo_room : MapsTo P.map
    (blockDom (cellRadius v) (topRadius v) P.handles.map ∩ {z | ‖z.1‖ < 1}) V
  isCompact_region : ∀ c, IsCompact (P.region c)
  region_subset : ∀ c, P.region c ⊆ V
  exists_region_subset : ∀ c, ∃ U ∈ 𝒰, P.region c ⊆ U
  mapsTo_region : ∀ c, MapsTo (P.attach v c) (edge (topRadius v)) (P.region c)
  disjoint_region : Pairwise (Disjoint on P.region)
  isOpen_room : ∀ c, IsOpen (P.room c)
  room_subset : ∀ c, P.room c ⊆ P.region c
  disjoint_room : ∀ c, Disjoint (P.room c)
    (P.map '' blockDom (cellRadius v) (topRadius v) P.handles.map)

theorem blockLow_isOpen {C : Type*} [Finite C] {r t : ℝ} (hr : 0 < r) {F : C → ℂ × ℂ → ℂ × ℂ}
    {g : C → C(SolidTorus ℂ, SolidTorus ℂ)} (hF : ∀ c, IsHandleMap (F c) (g c)) :
    IsOpen (blockLow r t F) :=
  ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)).sdiff
      (isClosed_iUnion_of_finite fun c => ((hF c).isLong hr).isClosed_image
        (isClosed_le continuous_fst.norm continuous_const) Subset.rfl)

variable {P}

theorem IsExtension.isOpen_lowRoom {P : BlockPiece (ℂ × ℂ) k} {v : List Bool}
    {α : ℂ × ℂ → ℂ × ℂ} {V : Set (ℂ × ℂ)} {𝒰 : Set (Set (ℂ × ℂ))}
    (h : P.IsExtension v α V 𝒰) : IsOpen (P.lowRoom v) := by
  have hsub := blockLow_subset_blockDom (r := cellRadius v) (bottomRadius_lt_topRadius v).le
    P.handles.map
  exact (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
    (blockLow_isOpen (cellRadius_pos v) P.handles.isHandleMap) (h.continuousOn.mono hsub)
    (h.injOn.mono hsub)).sdiff
      (isClosed_iUnion_of_finite fun c => (h.isCompact_region c).isClosed)

theorem IsExtension.lowRoom_subset [TopologicalSpace X] {v : List Bool} {α : ℂ × ℂ → X}
    {V : Set X} {𝒰 : Set (Set X)} (h : P.IsExtension v α V 𝒰) : P.lowRoom v ⊆ V := by
  rintro _ ⟨⟨q, hq, rfl⟩, -⟩
  exact h.mapsTo_room
    ⟨blockLow_subset_blockDom (bottomRadius_lt_topRadius v).le _ hq, hq.1.1⟩

end BlockPiece

/-- A family of open sets covering a set. -/
def IsOpenCover {X : Type*} [TopologicalSpace X] (V : Set X) (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ V ⊆ ⋃₀ 𝒰

/-- The balls of diameter less than `ε`. -/
def smallBalls (ε : ℝ) : Set (Set (ℂ × ℂ)) := range fun z => ball z (ε / 3)

theorem isOpenCover_smallBalls {ε : ℝ} (hε : 0 < ε) (V : Set (ℂ × ℂ)) :
    IsOpenCover V (smallBalls ε) :=
  ⟨by rintro _ ⟨z, rfl⟩; exact isOpen_ball,
    fun z _ => ⟨_, ⟨z, rfl⟩, mem_ball_self (div_pos hε three_pos)⟩⟩

theorem BlockPiece.IsExtension.diam_region {k : ℕ} {P : BlockPiece (ℂ × ℂ) k} {v : List Bool}
    {α : ℂ × ℂ → ℂ × ℂ} {V : Set (ℂ × ℂ)} {ε : ℝ} (h : P.IsExtension v α V (smallBalls ε))
    (hε : 0 < ε) (c : P.block.Child) : diam (P.region c) < ε := by
  obtain ⟨_, ⟨z, rfl⟩, hsub⟩ := h.exists_region_subset c
  calc diam (P.region c) ≤ diam (ball z (ε / 3)) := diam_mono hsub isBounded_ball
    _ ≤ 2 * (ε / 3) := diam_ball (by linarith)
    _ < ε := by linarith

variable {X : Type*} [TopologicalSpace X] (G : List Bool → (ℂ × ℂ → X) → Set X → Prop)

/-- A piece for the branch `x` of an attaching map of the word `u` in the room `V` whose children
are good and which, for the upper branch, leaves room for pieces of the lower branch with good
children below its levels. -/
def IsGoodPiece {k : ℕ} (P : BlockPiece X k) (x : Bool) (u : List Bool) (α : ℂ × ℂ → X)
    (V : Set X) (𝒰 : Set (Set X)) : Prop :=
  P.IsExtension (x :: u) α V 𝒰 ∧ (∀ c, G (x :: u) (P.attach (x :: u) c) (P.room c)) ∧
    (x = true → ∀ (k : ℕ) (𝒱 : Set (Set X)), IsOpenCover (P.lowRoom (true :: u)) 𝒱 →
      ∃ Q : BlockPiece X k, Q.IsExtension (false :: u) α (P.lowRoom (true :: u)) 𝒱 ∧
        ∀ c, G (false :: u) (Q.attach (false :: u) c) (Q.room c))

/-- **An extension step**: a good attaching map with an open room has, for any number of chambers
and children as fine as wished, good pieces: for the lower branch at the empty word, and at the
other words without a torus of the pruned tree above them for the upper branch, which then takes
care of the lower one. -/
def IsExtensionStep : Prop :=
  ∀ u α V, G u α V → IsOpen V → ∀ x : Bool, (x :: u).getLast? ≠ some true →
    (u = [] ∨ x = true) → ∀ (k : ℕ) (𝒰 : Set (Set X)), IsOpenCover V 𝒰 →
      ∃ P : BlockPiece X k, IsGoodPiece G P x u α V 𝒰

/-- A first block with rooms for its children. -/
structure RootPiece (k : ℕ) where
  /-- The block. -/
  block : Block Unit k
  /-- The handles of its last components. -/
  handles : block.Handles
  /-- The room for a child. -/
  room : block.Child → Set (ℂ × ℂ)

namespace RootPiece

variable (G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop) {k : ℕ} (R : RootPiece k)

/-- The rooms of a first block are open, in the children below the upper branch, and good. -/
structure IsGood : Prop where
  isOpen_room : ∀ c, IsOpen (R.room c)
  room_subset : ∀ c, R.room c ⊆
    longMap (cellRadius []) (R.handles.map c) '' {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < bottomRadius [true]}
  good : ∀ c, G [] (longMap (cellRadius []) (R.handles.map c)) (R.room c)

end RootPiece

/-- A node of the tree: an attaching map for a torus of a word, its region and its room. -/
structure TowerNode where
  /-- The word. -/
  word : List Bool
  /-- The attaching map. -/
  attach : ℂ × ℂ → ℂ × ℂ
  /-- The region. -/
  region : Set (ℂ × ℂ)
  /-- The room. -/
  room : Set (ℂ × ℂ)

/-- The handle up to the top level. -/
def handleBlock : Set (ℂ × ℂ) := {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 3 / 4}

theorem isCompact_handleBlock : IsCompact handleBlock :=
  ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) (3 / 4))).of_isClosed_subset
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))
    fun _ hz => ⟨mem_closedBall_zero_iff.2 hz.1, mem_closedBall_zero_iff.2 hz.2⟩

namespace TowerNode

variable (G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop) (n : TowerNode)

/-- A good node: its room is open, inside its compact region and off the attaching circle. -/
structure IsValid : Prop where
  good : G n.word n.attach n.room
  isOpen_room : IsOpen n.room
  room_subset : n.room ⊆ n.region
  room_subset_open : n.room ⊆ {z | ‖z.1‖ < 1}
  isCompact_region : IsCompact n.region
  region_subset : n.region ⊆ handleBlock
  mapsTo_edge : MapsTo n.attach (edge (topRadius n.word)) n.region
  disjoint_edge : Disjoint (n.attach '' edge (topRadius n.word)) n.room

end TowerNode

variable (G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop) (R : ∀ k, RootPiece k)

open scoped Classical in
/-- A good piece in a room if there is one. -/
def choosePiece (x : Bool) (u : List Bool) (α : ℂ × ℂ → ℂ × ℂ) (V : Set (ℂ × ℂ)) (k : ℕ) :
    BlockPiece (ℂ × ℂ) k :=
  if h : ∃ P : BlockPiece (ℂ × ℂ) k,
      IsGoodPiece G P x u α V (smallBalls (1 / (u.length + 1))) then h.choose
  else ⟨(R k).block, (R k).handles, id, fun _ => ∅, fun _ => ∅⟩

theorem isGoodPiece_choosePiece {x : Bool} {u : List Bool} {α : ℂ × ℂ → ℂ × ℂ} {V : Set (ℂ × ℂ)}
    {k : ℕ} (h : ∃ P : BlockPiece (ℂ × ℂ) k,
      IsGoodPiece G P x u α V (smallBalls (1 / (u.length + 1)))) :
    IsGoodPiece G (choosePiece G R x u α V k) x u α V (smallBalls (1 / (u.length + 1))) := by
  rw [choosePiece, dif_pos h]
  exact h.choose_spec

/-- The room of a branch: the room of the node for the upper branch and for the root, else the
low room of the upper piece. -/
def branchRoom (n : TowerNode) (x : Bool) (k : ℕ) : Set (ℂ × ℂ) :=
  if x = true ∨ n.word = [] then n.room
  else (choosePiece G R true n.word n.attach n.room k).lowRoom (true :: n.word)

/-- The piece of a node and a branch. -/
def nodePiece (n : TowerNode) (x : Bool) (k : ℕ) : BlockPiece (ℂ × ℂ) k :=
  choosePiece G R x n.word n.attach (branchRoom G R n x k) k

/-- The node of a child of a piece. -/
def childNode (n : TowerNode) (x : Bool) (k : ℕ) (c : (nodePiece G R n x k).block.Child) :
    TowerNode where
  word := x :: n.word
  attach := (nodePiece G R n x k).attach (x :: n.word) c
  region := (nodePiece G R n x k).region c
  room := (nodePiece G R n x k).room c

/-- The node of a child of the first block. -/
def rootNode (k : ℕ) (c : (R k).block.Child) : TowerNode where
  word := []
  attach := longMap (cellRadius []) ((R k).handles.map c)
  region := longMap (cellRadius []) ((R k).handles.map c) '' handleBlock
  room := (R k).room c

/-- **The supplier of blocks of the pieces.** -/
def pieceSupplier : BlockSupplier where
  Node := TowerNode
  start k := (R k).block.relabel fun j i => rootNode R k ⟨j, i⟩
  branch n x k := (nodePiece G R n x k).block.relabel fun j i => childNode G R n x k ⟨j, i⟩

/-- The handles of the first blocks of the supplier. -/
def startHandles (k : ℕ) : ((pieceSupplier G R).start k).Handles :=
  (R k).handles.relabel fun j i => rootNode R k ⟨j, i⟩

/-- The handles of the branch blocks of the supplier. -/
def branchHandles (n : TowerNode) (x : Bool) (k : ℕ) :
    ((pieceSupplier G R).branch n x k).Handles :=
  (nodePiece G R n x k).handles.relabel fun j i => childNode G R n x k ⟨j, i⟩

variable {G R} (hG : IsExtensionStep G) (hR : ∀ k, (R k).IsGood G)
include hG

theorem isGoodPiece_nodePiece {n : TowerNode} (hn : n.IsValid G) {x : Bool}
    (hv : (x :: n.word).getLast? ≠ some true) (k : ℕ) :
    IsGoodPiece G (nodePiece G R n x k) x n.word n.attach (branchRoom G R n x k)
        (smallBalls (1 / (n.word.length + 1))) ∧ branchRoom G R n x k ⊆ n.room := by
  have hε : (0 : ℝ) < 1 / (n.word.length + 1) := Nat.one_div_pos_of_nat
  rw [nodePiece, branchRoom]
  split_ifs with h
  · exact ⟨isGoodPiece_choosePiece G R
      (hG _ _ _ hn.good hn.isOpen_room x hv h.symm k _ (isOpenCover_smallBalls hε _)), subset_rfl⟩
  · push Not at h
    obtain ⟨hx, hw⟩ := h
    obtain rfl : x = false := Bool.eq_false_of_not_eq_true hx
    have hv' : (true :: n.word).getLast? ≠ some true := by
      obtain ⟨y, l, he⟩ := List.exists_cons_of_ne_nil hw
      rw [he, List.getLast?_cons_cons] at hv ⊢
      exact hv
    obtain ⟨hP, -, hlow⟩ :=
      isGoodPiece_choosePiece G R (hG _ _ _ hn.good hn.isOpen_room true hv'
        (Or.inr rfl) k _ (isOpenCover_smallBalls hε _))
    obtain ⟨Q, hQ, hQc⟩ := hlow rfl k _ (isOpenCover_smallBalls hε _)
    exact ⟨isGoodPiece_choosePiece G R ⟨Q, hQ, hQc, fun e => Bool.noConfusion e⟩,
      hP.lowRoom_subset⟩

/-- **Every piece of a good node extends it.** -/
theorem isExtensionFor_piece {n : TowerNode} (hn : n.IsValid G) {x : Bool}
    (hv : (x :: n.word).getLast? ≠ some true) (k : ℕ) :
    (nodePiece G R n x k).IsExtension (x :: n.word) n.attach (branchRoom G R n x k)
        (smallBalls (1 / (n.word.length + 1))) ∧
      ∀ c, (childNode G R n x k c).IsValid G := by
  obtain ⟨⟨hP, hc, -⟩, hsub⟩ := isGoodPiece_nodePiece (R := R) hG hn hv k
  refine ⟨hP, fun c => ?_⟩
  have hregion : (nodePiece G R n x k).region c ⊆ n.room := (hP.region_subset c).trans hsub
  exact
    { good := hc c
      isOpen_room := hP.isOpen_room c
      room_subset := hP.room_subset c
      room_subset_open := (hP.room_subset c).trans (hregion.trans hn.room_subset_open)
      isCompact_region := hP.isCompact_region c
      region_subset := hregion.trans (hn.room_subset.trans hn.region_subset)
      mapsTo_edge := hP.mapsTo_region c
      disjoint_edge := by
        refine ((hP.disjoint_room c).mono_right ?_).symm
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨_, (nodePiece G R n x k).handles.longMap_mem_blockDom (cellRadius_pos _)
          (cellRadius_lt_topRadius _).le c hz, rfl⟩ }

omit hG in
include hR in
theorem isValid_rootNode (k : ℕ) (c : (R k).block.Child) : (rootNode R k c).IsValid G := by
  have hL := ((R k).handles.isHandleMap c).isLong (cellRadius_pos [])
  have htop : topRadius [] = 3 / 4 := by norm_num [topRadius, sheetRadius, levelAt]
  have hb := (bottomRadius_lt_topRadius [true]).le.trans (topRadius_le_three_quarters [true])
  exact
    { good := (hR k).good c
      isOpen_room := (hR k).isOpen_room c
      room_subset := ((hR k).room_subset c).trans (image_mono fun z hz =>
        ⟨le_of_lt (α := ℝ) hz.1, hz.2.le.trans hb⟩)
      room_subset_open := ((hR k).room_subset c).trans
        (image_subset_iff.2 fun z hz => hL.mapsTo_open hz.1)
      isCompact_region :=
        isCompact_handleBlock.image_of_continuousOn (hL.continuousOn.mono fun z hz => hz.1)
      region_subset := by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨hL.mapsTo hz.1, ?_⟩
        rcases lt_or_ge ‖z.2‖ (cellRadius []) with h | h
        · exact (((hL.norm_lt z hz.1 h).trans (cellRadius_lt_topRadius [])).le).trans_eq htop
        · exact (hL.norm_eq hz.1 h).trans_le hz.2
      mapsTo_edge := fun z hz => ⟨z, ⟨hz.1.le, hz.2.trans_eq htop⟩, rfl⟩
      disjoint_edge := disjoint_left.2 fun y hy hy' => by
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨q, hq, he⟩ := (hR k).room_subset c hy'
        rw [hL.injOn (le_of_lt (α := ℝ) hq.1) hz.1.le he] at hq
        exact hq.1.ne hz.1 }

omit hG in
/-- A torus of a word carries a node of the word. -/
theorem word_placedFamily_pieceSupplier : ∀ (w : List Bool)
    (i : (placedFamily (pieceSupplier G R) w).Index),
    TowerNode.word ((placedFamily (pieceSupplier G R) w).torus i).node = w
  | [], _ => rfl
  | x :: w, c => congrArg (x :: ·) (word_placedFamily_pieceSupplier w c.1)

include hR in
/-- **Every torus of a word of the pruned tree carries a good node.** -/
theorem placedFamily_pieceSupplier : ∀ {w : List Bool}, w.getLast? ≠ some true →
    ∀ i : (placedFamily (pieceSupplier G R) w).Index,
      TowerNode.IsValid G ((placedFamily (pieceSupplier G R) w).torus i).node
  | [], _, c => isValid_rootNode hR _ c
  | x :: w, hv, c => by
    have hn := placedFamily_pieceSupplier (getLast?_cons_ne hv) c.1
    refine (isExtensionFor_piece hG hn ?_ _).2 c.2
    rwa [word_placedFamily_pieceSupplier]

end

end DiscEmbedding
