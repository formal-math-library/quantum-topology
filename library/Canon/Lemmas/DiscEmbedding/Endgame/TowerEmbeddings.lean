/-
The embeddings of the models of all words from the pieces of towers.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.TowerFrames

/-!
# The embeddings of the models of the words

The pieces of a good first block and an extension step are glued along the words: the model of
`x :: u` is mapped as that of `u` off the cells over the tori of `u` and by the pieces inside
them, everything composed with the root frame. The rooms at the end of a word are off its image,
and the regions of the tori of one word are disjoint.

## Main definitions

* `DiscEmbedding.treeEmb`, `DiscEmbedding.treeRegion`: the embeddings and the regions.

## Main results

* `DiscEmbedding.treeEmb_frame`, `DiscEmbedding.treeEmb_eq_parent`: the two parts.
* `DiscEmbedding.injOn_treeEmb`, `DiscEmbedding.continuousOn_treeEmb`.
* `DiscEmbedding.disjoint_room_sheet`: rooms are off the image of their word.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

noncomputable section

attribute [local instance] PlacedFamily.finite ChartedPattern.finite BingWhitehead.Tower.finite
  LevelTori.finite

/-- An inverse of a map injective on a set, after a map continuous on a compact part. -/
theorem continuousOn_comp_invFunOn {X Y Z : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {f : X → Y} {g : X → Z} {K A : Set X}
    (hK : IsCompact K) (hKA : K ⊆ A) (hf : ContinuousOn f K) (hi : InjOn f A)
    (hg : ContinuousOn g K) : ContinuousOn (fun y => g (invFunOn f A y)) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨s, hs, hse⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨f '' (K ∩ g ⁻¹' t), ?_, ?_⟩
  · rw [inter_comm K, hse]
    exact ((hK.inter_left hs).image_of_continuousOn (hf.mono inter_subset_right)).isClosed
  · ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, x, hx, rfl⟩
      simpa only [mem_preimage, hi.leftInvOn_invFunOn (hKA hx)] using hy
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
      exact ⟨by simpa only [mem_preimage, hi.leftInvOn_invFunOn (hKA hx)] using hxt, x, hx, rfl⟩

variable (G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop) (R : ∀ k, RootPiece k)

open scoped Classical in
/-- The map of the model of a word: the pieces in the cells, the map of the parent elsewhere. -/
def treeEmb : List Bool → ℂ × ℂ → ℂ × ℂ
  | [] => id
  | x :: u => fun z =>
    if h : (x :: u).getLast? ≠ some true ∧
        ∃ i, z ∈ pieceCell G R u i '' {y : ℂ × ℂ | ‖y.1‖ ≤ 1} then
      rootFrame G R ((torusPiece G R x u h.2.choose).map
        (invFunOn (frame G R x u h.2.choose) {y : ℂ × ℂ | ‖y.1‖ ≤ 1} z))
    else treeEmb u z

/-- The region over a torus. -/
def treeRegion (w : List Bool) (i : PieceTorus G R w) : Set (ℂ × ℂ) :=
  rootFrame G R '' (torusNode G R w i).region

variable {G R}

/-- In a cell the map is that of the piece. -/
theorem treeEmb_frame {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true)
    (i : PieceTorus G R u) {y : ℂ × ℂ} (hy : ‖y.1‖ ≤ 1) :
    treeEmb G R (x :: u) (frame G R x u i y) = rootFrame G R ((torusPiece G R x u i).map y) := by
  have hex : ∃ j, frame G R x u i y ∈ pieceCell G R u j '' {z : ℂ × ℂ | ‖z.1‖ ≤ 1} :=
    ⟨i, frame_mem_cell G R x u i hy⟩
  have hi : hex.choose = i := by
    by_contra hne
    exact disjoint_left.1 (disjoint_cellMap _ _ _ u hne) hex.choose_spec
      (frame_mem_cell G R x u i hy)
  obtain ⟨g, hg⟩ := exists_isLong_frame G R x u i
  rw [show treeEmb G R (x :: u) (frame G R x u i y) = _ from dif_pos ⟨hv, hex⟩]
  show rootFrame G R ((torusPiece G R x u hex.choose).map
    (invFunOn (frame G R x u hex.choose) _ _)) = _
  rw [hi, hg.injOn.leftInvOn_invFunOn (show y ∈ {z : ℂ × ℂ | ‖z.1‖ ≤ 1} from hy)]

theorem treeEmb_of_getLast? : ∀ {w : List Bool}, w.getLast? = some true → treeEmb G R w = id
  | [x], h => by
    funext z
    rw [show treeEmb G R [x] z = treeEmb G R [] z from dif_neg fun e => e.1 h]
    rfl
  | x :: y :: u, h => by
    funext z
    rw [show treeEmb G R (x :: y :: u) z = treeEmb G R (y :: u) z from dif_neg fun e => e.1 h]
    exact congrFun (treeEmb_of_getLast? (by rwa [List.getLast?_cons_cons] at h)) z

variable (hG : IsExtensionStep G) (hR : ∀ k, (R k).IsGood G)
include hG hR

theorem isValid_torusNode {w : List Bool} (hw : w.getLast? ≠ some true) (i : PieceTorus G R w) :
    (torusNode G R w i).IsValid G :=
  placedFamily_pieceSupplier hG hR hw i

omit hG hR in
theorem word_torusNode (w : List Bool) (i : PieceTorus G R w) : (torusNode G R w i).word = w :=
  word_placedFamily_pieceSupplier w i

omit hG hR in
/-- On the attaching side of a torus the map is the attaching map of its node. -/
theorem treeEmb_pieceCell : ∀ {w : List Bool}, w.getLast? ≠ some true →
    ∀ (i : PieceTorus G R w) {y : ℂ × ℂ}, ‖y.1‖ ≤ 1 →
      treeEmb G R w (pieceCell G R w i y) = rootFrame G R ((torusNode G R w i).attach y)
  | [], _, i, y, hy => cellMap_nil_eq G R i hy
  | x :: u, hw, c, y, hy => by
    have hL := ((torusPiece G R x u c.1).handles.isHandleMap c.2).isLong
      (cellRadius_pos (x :: u))
    rw [cellMap_cons_eq G R x u c hy, treeEmb_frame hw c.1 (hL.mapsTo hy)]
    show _ = rootFrame G R ((torusPiece G R x u c.1).attach (x :: (torusNode G R u c.1).word) c.2 y)
    rw [word_torusNode u c.1]
    rfl

theorem isExtension_torusPiece {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true)
    (i : PieceTorus G R u) :
    (torusPiece G R x u i).IsExtension (x :: u) (torusNode G R u i).attach
      (torusRoom G R x u i) (smallBalls (1 / (u.length + 1))) := by
  have h := (isExtensionFor_piece (R := R) hG
    (isValid_torusNode hG hR (getLast?_cons_ne hv) i) (x := x)
    (by rwa [word_torusNode u i]) (torusChambers G R u i)).1
  rwa [word_torusNode u i] at h

theorem torusRoom_subset {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true)
    (i : PieceTorus G R u) :
    torusRoom G R x u i ⊆ (torusNode G R u i).room :=
  (isGoodPiece_nodePiece hG (isValid_torusNode hG hR (getLast?_cons_ne hv) i) (x := x)
    (by rwa [word_torusNode u i]) _).2

/-- A child region lies in the room of the branch. -/
theorem region_child_subset {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true)
    (c : PieceTorus G R (x :: u)) :
    (torusNode G R (x :: u) c).region ⊆ torusRoom G R x u c.1 :=
  (isExtension_torusPiece hG hR hv c.1).region_subset c.2

theorem mapsTo_torusPiece {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true)
    (i : PieceTorus G R u) :
    MapsTo (torusPiece G R x u i).map (blockDom (cellRadius (x :: u)) (topRadius (x :: u))
      (torusPiece G R x u i).handles.map) (torusNode G R u i).region := fun y hy => by
  have hP := isExtension_torusPiece hG hR hv i
  have hn := isValid_torusNode hG hR (getLast?_cons_ne hv) i
  rcases hy.1.1.lt_or_eq with h | h
  · exact hn.room_subset (torusRoom_subset hG hR hv i (hP.mapsTo_room ⟨hy, h⟩))
  · rw [hP.eqOn_edge ⟨h, hy.1.2⟩]
    refine hn.mapsTo_edge ⟨h, hy.1.2.trans ?_⟩
    rw [word_torusNode u i]
    exact topRadius_cons_le x u

/-- The regions of the tori of one word are disjoint. -/
theorem disjoint_region_torusNode : ∀ {w : List Bool}, w.getLast? ≠ some true →
    Pairwise (Disjoint on fun i : PieceTorus G R w => (torusNode G R w i).region)
  | [], _ => fun c d hcd => by
    exact (((R rootChambers).handles.isHandleMap c).disjoint_longMap (cellRadius_pos [])
      ((R rootChambers).handles.isHandleMap d) ((R rootChambers).handles.disjoint hcd)).mono
        (image_mono fun z hz => hz.1) (image_mono fun z hz => hz.1)
  | x :: u, hv => by
    rintro ⟨i, c⟩ ⟨j, d⟩ h
    by_cases hij : i = j
    · subst hij
      exact (isExtension_torusPiece hG hR hv i).disjoint_region fun e => h (congrArg (Sigma.mk i) e)
    · refine (disjoint_region_torusNode (getLast?_cons_ne hv) hij).mono ?_ ?_ <;>
        exact (region_child_subset hG hR hv _).trans ((torusRoom_subset hG hR hv _).trans
          (isValid_torusNode hG hR (getLast?_cons_ne hv) _).room_subset)

omit hG hR in
theorem injOn_rootFrame : InjOn (rootFrame G R) handleBlock := by
  obtain ⟨g, hg⟩ := exists_isLong_rootFrame G R
  exact hg.injOn.mono fun _ hz => hz.1

theorem disjoint_treeRegion {w : List Bool} (hw : w.getLast? ≠ some true) :
    Pairwise (Disjoint on fun i : PieceTorus G R w => treeRegion G R w i) := fun i j h =>
  disjoint_image_of_injOn injOn_rootFrame (isValid_torusNode hG hR hw i).region_subset
    (isValid_torusNode hG hR hw j).region_subset (disjoint_region_torusNode hG hR hw h)

/-- Off the cells of the parent the map is that of the parent. -/
theorem treeEmb_eq_parent {x : Bool} {u : List Bool} {z : ℂ × ℂ}
    (hz : z ∈ (pieceCells G R).dom u) (ht : ‖z.2‖ ≤ topRadius (x :: u)) :
    treeEmb G R (x :: u) z = treeEmb G R u z := by
  by_cases h : (x :: u).getLast? ≠ some true ∧
      ∃ i, z ∈ pieceCell G R u i '' {y : ℂ × ℂ | ‖y.1‖ ≤ 1}
  swap
  · simp only [treeEmb, dif_neg h]
  obtain ⟨hv, i, y, hy, rfl⟩ := h
  have hu := getLast?_cons_ne hv
  have hy1 : ‖y.1‖ = 1 := le_antisymm hy (not_lt.1 fun hlt =>
    (mem_dom_iff.1 hz).2.2 i hu ⟨y, hlt, rfl⟩)
  have hyt : ‖y.2‖ ≤ topRadius (x :: u) := ((isLong_cellMap _ _ _ u i).norm_snd_le
    ((cellRadius_le_cons x u).trans (cellRadius_lt_topRadius _).le) hy).1 ht
  rw [treeEmb_pieceCell hu i hy, ← frame_of_norm_fst_eq_one G R x u i hy1, treeEmb_frame hv i hy,
    (isExtension_torusPiece hG hR hv i).eqOn_edge ⟨hy1, hyt⟩]

omit hG hR in
/-- The two parts of the model of a word. -/
theorem dom_cases {x : Bool} {u : List Bool} (hv : (x :: u).getLast? ≠ some true) {z : ℂ × ℂ}
    (hz : z ∈ (pieceCells G R).dom (x :: u)) :
    (z ∈ (pieceCells G R).dom u ∧ ‖z.2‖ ≤ topRadius (x :: u)) ∨
      ∃ i, ∃ y : ℂ × ℂ, ‖y.1‖ < 1 ∧ z = frame G R x u i y ∧
        y ∈ blockDom (cellRadius (x :: u)) (topRadius (x :: u))
          (torusPiece G R x u i).handles.map := by
  obtain ⟨h1, h2, -⟩ := mem_dom_iff.1 hz
  by_cases h : ∃ i, z ∈ pieceCell G R u i '' {y : ℂ × ℂ | ‖y.1‖ < 1}
  · obtain ⟨i, y', hy', rfl⟩ := h
    obtain ⟨y, hy, he, hlt⟩ := exists_frame_eq G R x u i (le_of_lt (α := ℝ) hy')
    exact Or.inr ⟨i, y, hlt hy', he.symm, (frame_mem_dom_iff hv i hy).1 (by rwa [he])⟩
  · push Not at h
    exact Or.inl ⟨mem_dom_iff.2 ⟨h1, h2.trans (topRadius_cons_le x u), fun i _ => h i⟩, h2⟩

/-- The room of a torus is off the image of the model of its word. -/
theorem disjoint_room_sheet : ∀ {w : List Bool}, w.getLast? ≠ some true →
    ∀ i : PieceTorus G R w, Disjoint (rootFrame G R '' (torusNode G R w i).room)
      (treeEmb G R w '' (pieceCells G R).dom w)
  | [], hw, i => by
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨z, hz, he⟩
    obtain ⟨y, hy, rfl⟩ := (hR rootChambers).room_subset i hq
    refine (mem_dom_iff.1 hz).2.2 i hw ⟨y, hy.1, ?_⟩
    rw [show z = rootFrame G R _ from he]
    exact cellMap_nil_eq G R i hy.1.le
  | x :: u, hv, c => by
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨z, hz, he⟩
    have hn := isValid_torusNode hG hR hv c
    have hqr := torusRoom_subset hG hR hv c.1
      (region_child_subset hG hR hv c (hn.room_subset hq))
    rcases dom_cases hv hz with ⟨hzu, ht⟩ | ⟨j, y, hy, rfl, hyd⟩
    · rw [treeEmb_eq_parent hG hR hzu ht] at he
      exact disjoint_left.1 (disjoint_room_sheet (getLast?_cons_ne hv) c.1)
        (mem_image_of_mem _ hqr) ⟨z, hzu, he⟩
    · rw [treeEmb_frame hv j hy.le] at he
      have hmem := mapsTo_torusPiece hG hR hv j hyd
      have heq := injOn_rootFrame
        ((isValid_torusNode hG hR (getLast?_cons_ne hv) j).region_subset hmem)
        (hn.region_subset (hn.room_subset hq)) he
      by_cases hj : j = c.1
      · subst hj
        exact disjoint_left.1 ((isExtension_torusPiece hG hR hv c.1).disjoint_room c.2) hq
          ⟨y, hyd, heq⟩
      · exact disjoint_left.1 (disjoint_region_torusNode hG hR (getLast?_cons_ne hv) hj) hmem
          (heq ▸ (isValid_torusNode hG hR (getLast?_cons_ne hv) c.1).room_subset hqr)

theorem injOn_treeEmb : ∀ w, InjOn (treeEmb G R w) ((pieceCells G R).dom w)
  | [] => injOn_id _
  | x :: u => by
    by_cases hv : (x :: u).getLast? = some true
    · rw [treeEmb_of_getLast? hv]
      exact injOn_id _
    have hmix : ∀ {z : ℂ × ℂ} {i} {y : ℂ × ℂ}, z ∈ (pieceCells G R).dom u →
        ‖z.2‖ ≤ topRadius (x :: u) → ‖y.1‖ < 1 →
        y ∈ blockDom (cellRadius (x :: u)) (topRadius (x :: u))
          (torusPiece G R x u i).handles.map →
        treeEmb G R (x :: u) z ≠ treeEmb G R (x :: u) (frame G R x u i y) := by
      intro z i y hz ht hy hyd he
      rw [treeEmb_eq_parent hG hR hz ht, treeEmb_frame hv i hy.le] at he
      exact disjoint_left.1 (disjoint_room_sheet hG hR (getLast?_cons_ne hv) i)
        (mem_image_of_mem _ (torusRoom_subset hG hR hv i
          ((isExtension_torusPiece hG hR hv i).mapsTo_room ⟨hyd, hy⟩))) ⟨z, hz, he⟩
    intro z hz z' hz' he
    rcases dom_cases hv hz with ⟨h, ht⟩ | ⟨i, y, hy, rfl, hyd⟩ <;>
      rcases dom_cases hv hz' with ⟨h', ht'⟩ | ⟨j, y', hy', rfl, hyd'⟩
    · rw [treeEmb_eq_parent hG hR h ht, treeEmb_eq_parent hG hR h' ht'] at he
      exact injOn_treeEmb u h h' he
    · exact absurd he (hmix h ht hy' hyd')
    · exact absurd he.symm (hmix h' ht' hy hyd)
    · rw [treeEmb_frame hv i hy.le, treeEmb_frame hv j hy'.le] at he
      have hm := mapsTo_torusPiece hG hR hv i hyd
      have hm' := mapsTo_torusPiece hG hR hv j hyd'
      have he' := injOn_rootFrame
        ((isValid_torusNode hG hR (getLast?_cons_ne hv) i).region_subset hm)
        ((isValid_torusNode hG hR (getLast?_cons_ne hv) j).region_subset hm') he
      by_cases hij : i = j
      · subst hij
        rw [(isExtension_torusPiece hG hR hv i).injOn hyd hyd' he']
      · exact absurd (he' ▸ hm')
          (disjoint_left.1 (disjoint_region_torusNode hG hR (getLast?_cons_ne hv) hij) hm)

theorem continuousOn_treeEmb : ∀ w, ContinuousOn (treeEmb G R w) ((pieceCells G R).dom w)
  | [] => continuousOn_id
  | x :: u => by
    by_cases hv : (x :: u).getLast? = some true
    · rw [treeEmb_of_getLast? hv]
      exact continuousOn_id
    let A : Option (PieceTorus G R u) → Set (ℂ × ℂ) := fun o =>
      o.elim ((pieceCells G R).dom u ∩ {z | ‖z.2‖ ≤ topRadius (x :: u)}) fun i =>
        frame G R x u i '' blockDom (cellRadius (x :: u)) (topRadius (x :: u))
          (torusPiece G R x u i).handles.map
    have hK : ∀ i : PieceTorus G R u, IsCompact (blockDom (cellRadius (x :: u))
        (topRadius (x :: u)) (torusPiece G R x u i).handles.map) := fun i =>
      (((isCompact_closedBall (0 : ℂ) 1).prod
        (isCompact_closedBall (0 : ℂ) (topRadius (x :: u)))).of_isClosed_subset
          ((isClosed_le continuous_fst.norm continuous_const).inter
            (isClosed_le continuous_snd.norm continuous_const))
          fun _ h => ⟨mem_closedBall_zero_iff.2 h.1, mem_closedBall_zero_iff.2 h.2⟩).diff
        (isOpen_iUnion fun c => (((torusPiece G R x u i).handles.isHandleMap c).isLong
          (cellRadius_pos _)).isOpen)
    refine ((locallyFinite_of_finite A).continuousOn_iUnion ?_ ?_).mono fun z hz => ?_
    · rintro (_ | i)
      · exact ((pieceCells G R).isCompact_dom u).isClosed.inter
          (isClosed_le continuous_snd.norm continuous_const)
      · obtain ⟨g, hg⟩ := exists_isLong_frame G R x u i
        exact ((hK i).image_of_continuousOn (hg.continuousOn.mono fun _ h => h.1.1)).isClosed
    · rintro (_ | i)
      · exact ((continuousOn_treeEmb u).mono inter_subset_left).congr
          fun z hz => treeEmb_eq_parent hG hR hz.1 hz.2
      · obtain ⟨g, hg⟩ := exists_isLong_frame G R x u i
        obtain ⟨g', hg'⟩ := exists_isLong_rootFrame G R
        refine (continuousOn_comp_invFunOn
          (g := fun y => rootFrame G R ((torusPiece G R x u i).map y)) (hK i) (fun _ h => h.1.1)
          (hg.continuousOn.mono fun _ h => h.1.1) hg.injOn
          (hg'.continuousOn.comp (isExtension_torusPiece hG hR hv i).continuousOn fun y hy =>
            ((isValid_torusNode hG hR (getLast?_cons_ne hv) i).region_subset
              (mapsTo_torusPiece hG hR hv i hy)).1)).congr ?_
        rintro _ ⟨y, hy, rfl⟩
        show treeEmb G R (x :: u) (frame G R x u i y) = _
        rw [treeEmb_frame hv i hy.1.1]
        exact congrArg (fun q => rootFrame G R ((torusPiece G R x u i).map q))
          (hg.injOn.leftInvOn_invFunOn hy.1.1).symm
    · rcases dom_cases hv hz with h | ⟨i, y, -, rfl, hyd⟩
      · exact mem_iUnion.2 ⟨none, h⟩
      · exact mem_iUnion.2 ⟨some i, y, hyd, rfl⟩

end

end DiscEmbedding
