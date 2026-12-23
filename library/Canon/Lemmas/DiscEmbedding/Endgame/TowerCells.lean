/-
The cells over the tori of a tower of blocks.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.LongHandle
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperTree
import Canon.Lemmas.DiscEmbedding.HandleModel.StageChart

/-!
# The cells of a tower of blocks

From a supplier of blocks we take the level tori, shrunk to half the disc and without the words
which begin on the upper side. When the last components of every block are the backs of disjoint
child handles, placing the child handles along with the blocks gives the cells: the long handle
of a torus is that of its parent composed with the long handle of the child. Beyond a radius just
below the levels of its word the cell is the torus.

## Main definitions

* `DiscEmbedding.Block.Handles`: disjoint child handles with the last components as backs.
* `DiscEmbedding.prunedTori`: the tori.
* `DiscEmbedding.towerCells`: the cells.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)
open StageHandle (halfTorus halfTorus_injective norm_halfTorus)

noncomputable section

attribute [local instance] PlacedFamily.finite ChartedPattern.finite BingWhitehead.Tower.finite

/-- Disjoint parts of a set on which a map is injective have disjoint images. -/
theorem disjoint_image_of_injOn {α β : Type*} {f : α → β} {u s t : Set α} (hf : InjOn f u)
    (hs : s ⊆ u) (ht : t ⊆ u) (h : Disjoint s t) : Disjoint (f '' s) (f '' t) := by
  rw [disjoint_iff_inter_eq_empty, ← hf.image_inter hs ht, h.inter_eq, image_empty]

/-- Disjoint handle maps over the open disc whose backs are the last components of a block. -/
structure Block.Handles {Node : Type*} {k : ℕ} (B : Block Node k) where
  /-- The handle map of a component. -/
  map : (Σ j, (B.pattern j).Index) → ℂ × ℂ → ℂ × ℂ
  isHandleMap : ∀ c, IsHandleMap (map c)
    ((B.tower.rel B.length c.1).comp ((B.pattern c.1).map c.2))
  norm_fst_lt : ∀ c, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(map c z).1‖ < 1
  disjoint : Pairwise (Disjoint on fun c => map c '' closedBall 0 1)

/-- Half the disc times the fibre. -/
def halfHandle (z : ℂ × ℂ) : ℂ × ℂ := ((1 / 2 : ℝ) • z.1, z.2)

theorem isHandleMap_halfHandle : IsHandleMap halfHandle halfTorus where
  continuousOn := ((continuous_fst.const_smul (1 / 2 : ℝ)).prodMk continuous_snd).continuousOn
  injOn _ _ _ _ h := Prod.ext (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  mapsTo z hz := by
    refine mem_handle ?_ (handle_bound hz).2
    rw [halfHandle, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [(handle_bound hz).1]
  norm_fst_lt z _ h := by
    rw [halfHandle, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  norm_snd_eq_one_iff _ _ := Iff.rfl
  back _ := rfl
  exists_isOpen := by
    refine ⟨{z | ‖z.1‖ < 1 / 2}, isOpen_lt continuous_fst.norm continuous_const, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy⟩
      refine ⟨((2 : ℝ) • y.1, y.2), ⟨mem_handle ?_ (handle_bound hy).2, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith [show ‖y.1‖ < 1 / 2 from hy1]
      · show ‖(2 : ℝ) • y.1‖ < 1
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith [show ‖y.1‖ < 1 / 2 from hy1]
      · exact Prod.ext (by rw [halfHandle, smul_smul]; norm_num) rfl
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      have h : ‖(halfHandle z).1‖ = ‖z.1‖ / 2 := by
        rw [halfHandle, norm_smul, Real.norm_of_nonneg (by norm_num)]
        ring
      refine ⟨show ‖(halfHandle z).1‖ < 1 / 2 by rw [h]; linarith [show ‖z.1‖ < 1 from hz1],
        mem_handle ?_ (handle_bound hz).2⟩
      rw [h]
      linarith [(handle_bound hz).1, norm_nonneg z.1]

/-- The child handles of a block, placed by its isotopy. -/
def placeHandle {Node : Type*} {e : C(SolidTorus ℂ, SolidTorus ℂ)} {ε : ℝ} (hε : 0 < ε)
    (B : Block Node (chamberCount e hε)) (hB : B.Handles) (c : Σ j, (B.pattern j).Index) :
    ℂ × ℂ → ℂ × ℂ :=
  isotopyHandle (blockIsotopy hε B) ∘ hB.map c

section Place

variable {Node : Type*} {e : C(SolidTorus ℂ, SolidTorus ℂ)} {ε : ℝ} (hε : 0 < ε)
  (B : Block Node (chamberCount e hε)) (hB : B.Handles)

theorem isHandleMap_placeHandle (c : Σ j, (B.pattern j).Index) :
    IsHandleMap (placeHandle hε B hB c)
      (((blockIsotopy hε B).slice 1 : C(SolidTorus ℂ, SolidTorus ℂ)).comp
        ((B.tower.rel B.length c.1).comp ((B.pattern c.1).map c.2))) :=
  (isHandleMap_isotopyHandle _).comp (hB.isHandleMap c)

theorem norm_placeHandle_fst_lt (c : Σ j, (B.pattern j).Index) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) : ‖(placeHandle hε B hB c z).1‖ < 1 :=
  (norm_isotopyHandle_fst_lt_iff _ (hB.norm_fst_lt c z hz).le).2 (hB.norm_fst_lt c z hz)

theorem disjoint_placeHandle :
    Pairwise (Disjoint on fun c => placeHandle hε B hB c '' closedBall 0 1) := fun c d hcd => by
  show Disjoint ((_ ∘ hB.map c) '' _) ((_ ∘ hB.map d) '' _)
  rw [image_comp, image_comp]
  exact disjoint_image_of_injOn (isHandleMap_isotopyHandle (blockIsotopy hε B)).injOn
    (hB.isHandleMap c).mapsTo.image_subset (hB.isHandleMap d).mapsTo.image_subset
      (hB.disjoint hcd)

end Place

/-- The radius beyond which the cell of a word is the torus: just below its levels. -/
def cellRadius (w : List Bool) : ℝ := bottomRadius w - (1 / 3) ^ w.length / 16

theorem cellRadius_pos (w : List Bool) : 0 < cellRadius w := by
  have h1 : (1 / 3 : ℝ) ^ w.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have := quarter_le_bottomRadius w
  rw [cellRadius]
  linarith

theorem cellRadius_lt (w : List Bool) : cellRadius w < bottomRadius w := by
  rw [cellRadius]
  linarith [pow_pos (show (0 : ℝ) < 1 / 3 by norm_num) w.length]

theorem cellRadius_le_cons (x : Bool) (w : List Bool) : cellRadius w ≤ cellRadius (x :: w) := by
  have h : bottomRadius w ≤ bottomRadius (x :: w) := bottomRadius_le_append [x] w
  rw [cellRadius, cellRadius, List.length_cons, pow_succ]
  linarith [pow_pos (show (0 : ℝ) < 1 / 3 by norm_num) w.length]

variable (S : BlockSupplier)

theorem placedFamily_chart_mem_interior : ∀ (w : List Bool) (i : (placedFamily S w).Index)
    (q : ℂ × ℝ), ((placedFamily S w).torus i).chart q ∈ torusInterior ℂ
  | [], i, q => by
    obtain ⟨p, hp, he⟩ := blockTorus_interior_subset (S := S) (e := ContinuousMap.id _) three_pos
      (S.start _) i.1 ⟨_, ((S.start _).pattern i.1).chart_mem_interior i.2 q, rfl⟩
    exact (show ((placedFamily S []).torus i).chart q = p from he.symm) ▸ hp
  | x :: w, c, q => by
    set P := (placedFamily S w).torus c.1
    obtain ⟨r, -, hr⟩ := P.image_emb.subset (blockTorus_interior_subset (S := S) (e := P.emb)
      (show (0 : ℝ) < 1 / (w.length + 1) by positivity) _ c.2.1
      ⟨_, ((P.block x _).pattern c.2.1).chart_mem_interior c.2.2 q, rfl⟩)
    exact (show ((placedFamily S (x :: w)).torus c).chart q = P.chart r from hr.symm) ▸
      placedFamily_chart_mem_interior w c.1 r

theorem getLast?_cons_ne {x : Bool} {w : List Bool} (h : (x :: w).getLast? ≠ some true) :
    w.getLast? ≠ some true := by
  cases w with
  | nil => simp
  | cons y w => rwa [List.getLast?_cons_cons] at h

/-- The tori of the tower shrunk to half the disc, none for a word beginning on the upper
side. -/
def prunedTori : LevelTori ℂ (SolidTorus ℂ) where
  Index w := {_i : (placedFamily S w).Index // w.getLast? ≠ some true}
  finite w := Subtype.finite
  chart w i := halfTorus ∘ ((placedFamily S w).torus i.1).chart
  isOpenEmbedding w i := by
    have h := ((placedFamily S w).torus i.1).isOpenEmbedding
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (halfTorus.continuous.comp h.continuous) (halfTorus_injective.comp h.injective) fun U hU => ?_
    set V := ((placedFamily S w).torus i.1).chart '' U
    have hV : ∀ p ∈ V, p ∈ torusInterior ℂ := by
      rintro _ ⟨q, -, rfl⟩
      exact placedFamily_chart_mem_interior S w i.1 q
    obtain ⟨O, hO, hOV⟩ := (halfTorus.continuous.isClosedEmbedding
      halfTorus_injective).isInducing.isOpen_iff.1 (h.isOpenMap U hU)
    have he : halfTorus '' V = O ∩ {p | ‖(p.1 : ℂ)‖ < 1 / 2} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨hOV.symm.subset hp, ?_⟩
        show ‖((halfTorus p).1 : ℂ)‖ < 1 / 2
        rw [norm_halfTorus]
        linarith [show ‖(p.1 : ℂ)‖ < 1 from hV p hp]
      · rintro ⟨hyO, hy⟩
        let p : SolidTorus ℂ := (⟨(2 : ℝ) • (y.1 : ℂ), mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          linarith [show ‖(y.1 : ℂ)‖ < 1 / 2 from hy])⟩, y.2)
        have hp : halfTorus p = y := Prod.ext (Subtype.ext (by
          show (1 / 2 : ℝ) • (2 : ℝ) • (y.1 : ℂ) = y.1
          rw [smul_smul]; norm_num)) rfl
        exact ⟨p, hOV.subset (show halfTorus p ∈ O from hp.symm ▸ hyO), hp⟩
    rw [image_comp, he]
    exact hO.inter (isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const)
  thick w i := ((placedFamily S w).torus i.1).thick
  width w i := ((placedFamily S w).torus i.1).width
  thick_pos w i := ((placedFamily S w).torus i.1).thick_pos
  thick_lt_one w i := ((placedFamily S w).torus i.1).thick_lt_one
  width_pos w i := ((placedFamily S w).torus i.1).width_pos
  side w i := ((placedFamily S w).torus i.1).side
  disjoint_torus w i j h := by
    rw [image_comp, image_comp]
    exact disjoint_image_of_injective halfTorus_injective
      ((towerLevelTori S).disjoint_torus w i.1 j.1 fun e => h (Subtype.ext e))
  disjoint_disc w i j h hs := by
    rw [image_comp, image_comp]
    exact disjoint_image_of_injective halfTorus_injective
      ((towerLevelTori S).disjoint_disc w i.1 j.1 (fun e => h (Subtype.ext e)) hs)
  nested w x i := by
    obtain ⟨j, hj⟩ := (towerLevelTori S).nested w x i.1
    refine ⟨⟨j, getLast?_cons_ne i.2⟩, ?_⟩
    rw [range_comp, image_comp]
    exact image_mono hj
  small ε hε := by
    obtain ⟨n, hn⟩ := (towerLevelTori S).small ε hε
    refine ⟨n, fun w hw i p q => le_trans ?_ (hn w hw i.1 p q)⟩
    show dist (halfTorus _) (halfTorus _) ≤ _
    simp only [Prod.dist_eq, Subtype.dist_eq]
    refine max_le_max ?_ le_rfl
    show dist ((1 / 2 : ℝ) • (_ : ℂ)) ((1 / 2 : ℝ) • _) ≤ _
    rw [dist_smul₀, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_left dist_nonneg (by norm_num)

theorem isEmpty_prunedTori_true : IsEmpty ((prunedTori S).Index [true]) :=
  ⟨fun i => i.2 rfl⟩

theorem norm_prunedTori_chart_lt (j : (prunedTori S).Index []) :
    range ((prunedTori S).chart [] j) ⊆ {y | ‖(y.1 : ℂ)‖ < 1 / 2} := by
  rintro _ ⟨q, rfl⟩
  show ‖((halfTorus _).1 : ℂ)‖ < 1 / 2
  rw [norm_halfTorus]
  linarith [show ‖((((placedFamily S []).torus j.1).chart q).1 : ℂ)‖ < 1 from
    placedFamily_chart_mem_interior S [] j.1 q]

variable (hs : ∀ k, (S.start k).Handles) (hb : ∀ n x k, (S.branch n x k).Handles)

/-- The long handle of a torus. -/
def cellMap : ∀ w, (placedFamily S w).Index → ℂ × ℂ → ℂ × ℂ
  | [], c => longMap (cellRadius [])
      (halfHandle ∘ placeHandle (e := ContinuousMap.id (SolidTorus ℂ)) three_pos _ (hs _) c)
  | x :: w, c => cellMap w c.1 ∘ longMap (cellRadius (x :: w))
      (placeHandle (e := ((placedFamily S w).torus c.1).emb)
        (show (0 : ℝ) < 1 / (w.length + 1) by positivity) _
        (hb ((placedFamily S w).torus c.1).node x _) c.2)

theorem isLong_cellMap : ∀ w (c : (placedFamily S w).Index),
    IsLong (cellRadius w) (cellMap S hs hb w c) (halfTorus.comp ((placedFamily S w).torus c).emb)
  | [], c =>
    (isHandleMap_halfHandle.comp (isHandleMap_placeHandle (e := ContinuousMap.id _) three_pos _
      (hs _) c)).isLong (cellRadius_pos _)
  | x :: w, c =>
    (isLong_cellMap w c.1).comp ((isHandleMap_placeHandle
      (e := ((placedFamily S w).torus c.1).emb) _ _ _ c.2).isLong (cellRadius_pos _))
      (cellRadius_le_cons x w)

theorem cellMap_nil_fst_lt (c : (placedFamily S []).Index) {z : ℂ × ℂ} (hz : ‖z.1‖ ≤ 1) :
    ‖(cellMap S hs hb [] c z).1‖ < 1 / 2 := by
  show ‖(halfHandle (placeHandle (e := ContinuousMap.id _) three_pos _ (hs _) c
    (intoHandle (cellRadius []) z))).1‖ < 1 / 2
  rw [halfHandle, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_placeHandle_fst_lt (e := ContinuousMap.id _) three_pos _ (hs _) c
    (intoHandle_mem (cellRadius_pos []) hz)]

/-- A long handle lies in the open long handle of its parent. -/
theorem cellMap_image_subset (x : Bool) (w : List Bool) (c : (placedFamily S (x :: w)).Index) :
    cellMap S hs hb (x :: w) c '' {z | ‖z.1‖ ≤ 1} ⊆
      cellMap S hs hb w c.1 '' {z | ‖z.1‖ < 1} := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨longMap (cellRadius (x :: w)) (placeHandle (e := ((placedFamily S w).torus c.1).emb)
    (show (0 : ℝ) < 1 / (w.length + 1) by positivity) _
    (hb ((placedFamily S w).torus c.1).node x _) c.2) z, ?_, rfl⟩
  exact norm_placeHandle_fst_lt _ _ _ c.2 (intoHandle_mem (cellRadius_pos _) hz)

theorem disjoint_cellMap : ∀ w,
    Pairwise (Disjoint on fun c => cellMap S hs hb w c '' {z | ‖z.1‖ ≤ 1})
  | [] => fun c d h => by
    have hp := fun c => isHandleMap_placeHandle (e := ContinuousMap.id _) three_pos _ (hs _) c
    refine (isHandleMap_halfHandle.comp (hp c)).disjoint_longMap (cellRadius_pos _)
      (isHandleMap_halfHandle.comp (hp d)) ?_
    rw [image_comp, image_comp]
    exact disjoint_image_of_injOn isHandleMap_halfHandle.injOn (hp c).mapsTo.image_subset
      (hp d).mapsTo.image_subset
        (disjoint_placeHandle (e := ContinuousMap.id _) three_pos _ (hs _) h)
  | x :: w => by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h
    by_cases hi : i = i'
    · subst hi
      have hp := fun c => isHandleMap_placeHandle (e := ((placedFamily S w).torus i).emb)
        (show (0 : ℝ) < 1 / (w.length + 1) by positivity) _
        (hb ((placedFamily S w).torus i).node x _) c
      have hm := fun c => ((hp c).isLong (cellRadius_pos (x :: w))).mapsTo.image_subset
      show Disjoint ((_ ∘ _) '' _) ((_ ∘ _) '' _)
      rw [image_comp, image_comp]
      exact disjoint_image_of_injOn (isLong_cellMap S hs hb w i).injOn (hm c) (hm c')
        ((hp c).disjoint_longMap (cellRadius_pos _) (hp c')
          (disjoint_placeHandle _ _ _ fun e => h (by subst e; rfl)))
    · refine (disjoint_cellMap w hi).mono ?_ ?_ <;>
        exact (cellMap_image_subset S hs hb x w _).trans
          (image_mono fun z (hz : ‖z.1‖ < 1) => (le_of_lt hz : ‖z.1‖ ≤ 1))

/-- **The cells of a tower of blocks.** -/
def towerCells : TreeCells (prunedTori S) where
  cell w i := cellMap S hs hb w i.1 '' {z | ‖z.1‖ ≤ 1}
  openCell w i := cellMap S hs hb w i.1 '' {z | ‖z.1‖ < 1}
  isClosed_cell w i := (isLong_cellMap S hs hb w i.1).isClosed_image
    (isClosed_le continuous_fst.norm continuous_const) Subset.rfl
  isOpen_openCell w i := (isLong_cellMap S hs hb w i.1).isOpen
  openCell_subset w i := image_mono fun z (hz : ‖z.1‖ < 1) => (le_of_lt hz : ‖z.1‖ ≤ 1)
  disjoint_cell w i j h := disjoint_cellMap S hs hb w fun e => h (Subtype.ext e)
  norm_fst_cell i := by
    rintro _ ⟨z, hz, rfl⟩
    exact cellMap_nil_fst_lt S hs hb i.1 hz
  cell_level w i x hx := by
    rw [polar_eq_atRadius, ((isLong_cellMap S hs hb w i.1).atRadius_mem_image_iff ?_).1,
      ContinuousMap.coe_comp, range_comp, PlacedTorus.range_emb, ← image_comp]
    · rfl
    · refine (cellRadius_lt w).le.trans ?_
      simp only [bottomRadius, sheetRadius]
      linarith [hx.1]
  openCell_level w i x hx := by
    rw [polar_eq_atRadius, ((isLong_cellMap S hs hb w i.1).atRadius_mem_image_iff ?_).2,
      ContinuousMap.coe_comp, image_comp, PlacedTorus.image_emb, ← image_comp]
    · rfl
    · refine (cellRadius_lt w).le.trans ?_
      simp only [bottomRadius, sheetRadius]
      linarith [hx.1]

end

end DiscEmbedding
