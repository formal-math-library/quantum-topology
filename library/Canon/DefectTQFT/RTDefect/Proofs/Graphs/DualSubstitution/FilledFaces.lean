/-
The faces of a filled dual graph are discs.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.FilledGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Sites
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.StarFaces
import Canon.Lemmas.Triangulation.SurfaceStar

/-!
# The faces of a filled dual graph

The squares and curves of a filling of the sites of a dual drawing miss the vertices and meet
every edge once.  If in each site the rectangles are joined to one of them by ribbons, they meet
every triangle in a connected set: the part in the site and the three halves of curves which end
there.  So the faces are discs.

## Main definitions

* `FieldTheoryResults.RTDefect.StraightData.traceSet`: the rectangles and ribbons in a widened column.

## Main results

* `FieldTheoryResults.RTDefect.LegSystem.Filling.nonempty_face_homeomorph`: the faces are discs.

This file is a lemma library.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT.RTDefect TriangulationB
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsDualGraphDrawing)
open RibbonGraphB (level unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- In a triangulated surface every simplex is in a triangle. -/
theorem exists_coface_card_eq_three {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (T : TriangulationB X)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    ∃ t ∈ T.faces, s ⊆ t ∧ t.card = 3 := by
  have hpair : ∀ v w, v ≠ w → ({v, w} : Finset _) ∈ T.faces →
      ∃ t ∈ T.faces, ({v, w} : Finset _) ⊆ t ∧ t.card = 3 := fun v w hvw he => by
    obtain ⟨a, _, -, h⟩ := T.exists_two_cofaces hvw he
    obtain ⟨h1, h2, h3⟩ := (h a).2 (Or.inl rfl)
    exact ⟨_, h3, Finset.subset_insert _ _, Finset.card_eq_three.2 ⟨a, v, w, h1, h2, hvw, rfl⟩⟩
  have hle := T.card_le_of_chartedSpace (n := 2) hs
  have hpos := Finset.card_pos.2 (T.nonempty_of_mem s hs)
  rcases (show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with h | h | h
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨w, hvw, hw⟩ : ∃ w, v ≠ w ∧ ({v, w} : Finset _) ∈ T.faces := by
      by_contra hne
      simp only [not_exists, not_and] at hne
      have hU : IsOpen {x | 0 < T.coord x v} := isOpen_lt continuous_const (T.continuous_coord v)
      set m := T.toHomeomorph ⟨Pi.single v 1, mem_iUnion₂.2 ⟨_, hs,
        AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_singleton_self v)⟩⟩
      have hUm : {x | 0 < T.coord x v} = {m} := by
        refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
        · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
          have hvt : v ∈ t :=
            AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxt (ne_of_gt hx)
          have htv : ∀ i ∈ t, i = v := fun i hi => by_contra fun hiv =>
            hne i (Ne.symm hiv) (T.down_closed t ht _ (by simp [Finset.insert_subset_iff, hvt, hi])
              (by simp))
          have hzero : ∀ i, i ≠ v → (T.toHomeomorph.symm x).1 i = 0 := fun i hi =>
            hxt.2 i fun h => hi (htv i h)
          have hone : (T.toHomeomorph.symm x).1 v = 1 :=
            (Fintype.sum_eq_single v hzero).symm.trans hxt.1.2
          refine (T.toHomeomorph.apply_symm_apply x).symm.trans (congrArg _ (Subtype.ext ?_))
          funext i
          rcases eq_or_ne i v with rfl | hi
          · simpa using hone
          · simp [hzero i hi, Pi.single_eq_of_ne hi]
        · rintro rfl
          simp [m, TriangulationB.coord]
      rw [hUm] at hU
      have hφ := (chartAt (EuclideanSpace ℝ (Fin 2)) m).isOpen_image_of_subset_source hU
        (singleton_subset_iff.2 (mem_chart_source _ m))
      rw [image_singleton] at hφ
      have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 2))
        (chartAt (EuclideanSpace ℝ (Fin 2)) m m)
      exact not_isOpen_singleton _ hφ
    obtain ⟨t, ht, hsub, h3⟩ := hpair v w hvw hw
    exact ⟨t, ht, Finset.singleton_subset_iff.2 (hsub (Finset.mem_insert_self _ _)), h3⟩
  · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h
    exact hpair v w hvw hs
  · exact ⟨s, hs, Subset.rfl, h⟩

section Simplex

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}
  {s t : Finset (Fin T.numVertices)} {x : M}

/-- An open face lies in the closed simplices around it. -/
theorem mem_simplex_of_mem_openFace (h : x ∈ openFace T s) (hst : s ⊆ t) :
    x ∈ T.simplex t := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨u, -, hyu⟩ := mem_iUnion₂.1 y.2
  refine ⟨y, ⟨hyu.1, fun i hi => ?_⟩, rfl⟩
  exact le_antisymm (not_lt.1 fun h => hi (hst ((hy i).1 h))) (hyu.1.1 i)

/-- A closed simplex meets only its open faces. -/
theorem subset_of_mem_openFace_of_mem_simplex (h : x ∈ openFace T s) (h' : x ∈ T.simplex t) :
    s ⊆ t := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', e⟩ := h'
  obtain rfl := T.toHomeomorph.injective e
  exact fun i hi => by_contra fun hit => ((hy i).2 hi).ne' (hy'.2 i hit)

end Simplex

namespace StraightData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} (D : StraightData A)

/-- The points of the rectangles, and of the ribbons between the heights `-3 / 2` and `5 / 2`. -/
def traceSet : Set (ℝ × ℝ) :=
  (⋃ c, Icc (D.rect c).1.1 (D.rect c).1.2 ×ˢ Icc (D.rect c).2.1 (D.rect c).2.2) ∪
    ⋃ r, {D.place r} ×ˢ (Icc (D.levels r).1 (D.levels r).2 ∩ Icc (-(3 / 2) : ℝ) (5 / 2))

/-- Rectangles in the column joined to one of them by ribbons have a connected trace. -/
theorem isPreconnected_trace (hrect : ∀ c, 0 < (D.rect c).2.1 ∧ (D.rect c).2.2 < 1)
    (hleg : ∀ r, ∃ c, r ∈ D.below c ∨ r ∈ D.above c) (c₀ : D.Coupon)
    (hjoin : ∀ c, c = c₀ ∨
      ∃ r, (r ∈ D.below c₀ ∨ r ∈ D.above c₀) ∧ (r ∈ D.below c ∨ r ∈ D.above c)) :
    _root_.IsPreconnected D.traceSet := by
  set box : D.Coupon → Set (ℝ × ℝ) := fun c =>
    Icc (D.rect c).1.1 (D.rect c).1.2 ×ˢ Icc (D.rect c).2.1 (D.rect c).2.2
  set seg : D.Ribbon → Set (ℝ × ℝ) := fun r =>
    {D.place r} ×ˢ (Icc (D.levels r).1 (D.levels r).2 ∩ Icc (-(3 / 2) : ℝ) (5 / 2))
  have hboxc : ∀ c, _root_.IsPreconnected (box c) := fun c =>
    isPreconnected_Icc.prod isPreconnected_Icc
  have hsegc : ∀ r, _root_.IsPreconnected (seg r) := fun r => by
    simp only [seg, Icc_inter_Icc]
    exact isPreconnected_singleton.prod isPreconnected_Icc
  have hboxs : ∀ c, box c ⊆ D.traceSet := fun c => subset_union_of_subset_left
    (subset_iUnion box c) _
  have hsegs : ∀ r, seg r ⊆ D.traceSet := fun r => subset_union_of_subset_right
    (subset_iUnion seg r) _
  have hmeet : ∀ c r, r ∈ D.below c ∨ r ∈ D.above c → (box c ∩ seg r).Nonempty := by
    intro c r h
    have hl := D.levels_lt r
    obtain ⟨h0, h1, -, h3⟩ := D.rect_mem c
    obtain ⟨hb, ht⟩ := hrect c
    rcases h with h | h
    · obtain ⟨e1, e2⟩ := D.below_end c r h
      refine ⟨(D.place r, (D.rect c).2.1), ⟨Ioo_subset_Icc_self e2, le_rfl, h3.le⟩, rfl,
        ⟨?_, e1.ge⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨e1, e2⟩ := D.above_end c r h
      refine ⟨(D.place r, (D.rect c).2.2), ⟨Ioo_subset_Icc_self e2, h3.le, le_rfl⟩, rfl,
        ⟨e1.le, ?_⟩, ?_, ?_⟩ <;> linarith
  have p₀ : ((D.rect c₀).1.1, (D.rect c₀).2.1) ∈ box c₀ :=
    ⟨⟨le_rfl, (D.rect_mem c₀).2.1.le⟩, le_rfl, (D.rect_mem c₀).2.2.2.le⟩
  have hbox : ∀ c, ∃ t ⊆ D.traceSet, box c₀ ⊆ t ∧ box c ⊆ t ∧ _root_.IsPreconnected t := by
    intro c
    rcases hjoin c with rfl | ⟨r, hr₀, hr⟩
    · exact ⟨_, hboxs _, Subset.rfl, Subset.rfl, hboxc _⟩
    · refine ⟨box c₀ ∪ seg r ∪ box c, union_subset (union_subset (hboxs _) (hsegs _)) (hboxs _),
        subset_union_of_subset_left subset_union_left _, subset_union_right, ?_⟩
      refine ((hboxc c₀).union' (hmeet c₀ r hr₀) (hsegc r)).union' ?_ (hboxc c)
      obtain ⟨q, hq, hq'⟩ := hmeet c r hr
      exact ⟨q, Or.inr hq', hq⟩
  refine isPreconnected_of_forall ((D.rect c₀).1.1, (D.rect c₀).2.1) fun y hy => ?_
  rcases hy with hy | hy
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    obtain ⟨t, hsub, h₀, hct, ht⟩ := hbox c
    exact ⟨t, hsub, h₀ p₀, hct hc, ht⟩
  · obtain ⟨r, hr⟩ := mem_iUnion.1 hy
    obtain ⟨c, hc⟩ := hleg r
    obtain ⟨t, hsub, h₀, hct, ht⟩ := hbox c
    refine ⟨t ∪ seg r, union_subset hsub (hsegs r), Or.inl (h₀ p₀), Or.inr hr,
      ht.union' ?_ (hsegc r)⟩
    obtain ⟨q, hq, hq'⟩ := hmeet c r hc
    exact ⟨q, hct hq, hq'⟩

end StraightData

namespace LegSystem.Filling

variable {F : BordismB.ClosedOrientedManifold 2} {E S : Type} {L : LegSystem F E S}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} (R : L.Filling A)

/-- The squares and curves of a filling. -/
def shadow : Set F.carrier :=
  (⋃ c : R.Block, R.blockSquare c '' unitSquare) ∪ ⋃ σ : R.Strand, R.curveOf σ '' Icc 0 1

/-- The trace of a site is in the shadow. -/
theorem site_mem_shadow (t : S) {q : ℝ × ℝ} (hq : q ∈ (R.data t).traceSet) :
    L.site t q ∈ R.shadow := by
  rcases hq with hq | hq
  · obtain ⟨c, ⟨x0, x1⟩, y0, y1⟩ := mem_iUnion.1 hq
    obtain ⟨-, hlr, -, hbt⟩ := (R.data t).rect_mem c
    set l := ((R.data t).rect c).1.1
    set r := ((R.data t).rect c).1.2
    set b := ((R.data t).rect c).2.1
    set h := ((R.data t).rect c).2.2
    refine Or.inl (mem_iUnion.2 ⟨⟨t, c⟩, ((q.1 - l) / (r - l), (q.2 - b) / (h - b)), ⟨⟨?_, ?_⟩,
      ?_, ?_⟩, congrArg (L.site t) (Prod.ext ?_ ?_)⟩)
    · exact div_nonneg (by linarith) (by linarith)
    · exact (div_le_one (by linarith)).2 (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
    · exact (div_le_one (by linarith)).2 (by linarith)
    · show l + (r - l) * ((q.1 - l) / (r - l)) = q.1
      rw [mul_div_cancel₀ _ (sub_pos.2 hlr).ne']; ring
    · show b + (h - b) * ((q.2 - b) / (h - b)) = q.2
      rw [mul_div_cancel₀ _ (sub_pos.2 hbt).ne']; ring
  · obtain ⟨r, hr, hu, hu'⟩ := mem_iUnion.1 hq
    obtain ⟨s, hs, hsu⟩ := R.exists_time ⟨t, r⟩ hu hu'
    refine Or.inr (mem_iUnion.2 ⟨R.strandOf ⟨t, r⟩, s, (R.time_mem hs).1, ?_⟩)
    rw [(R.curveOf_strandOf hs).1, hsu]
    exact congrArg (L.site t) (Prod.ext (Eq.symm hr) rfl)

/-- The middle parts of the curves are in the shadow. -/
theorem core_mem_shadow {e : E} {s : ℝ} (hs : s ∈ Icc (L.window e false) (L.window e true)) :
    L.core e s ∈ R.shadow :=
  Or.inr (mem_iUnion.2 ⟨.inl e, s, ⟨(L.window_mem e false).1.le.trans hs.1,
    hs.2.trans (L.window_mem e true).2.le⟩, (R.eventually_edgeCurve_core hs).self_of_nhds⟩)

/-- The points of the shadow are in a site or in the middle of a curve. -/
theorem shadow_cases {x : F.carrier} (hx : x ∈ R.shadow) :
    (∃ t, ∃ q ∈ (R.data t).traceSet, x = L.site t q) ∨
      ∃ e, ∃ s ∈ Icc (L.window e false) (L.window e true), x = L.core e s := by
  rcases hx with hx | hx
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact Or.inl ⟨c.1, _, Or.inl (mem_iUnion.2 ⟨c.2, R.blockSquare_coords c hq⟩), rfl⟩
  · obtain ⟨σ, s, hs, rfl⟩ := mem_iUnion.1 hx
    rcases R.point_cases σ hs with ⟨e, rfl, hm⟩ | ⟨p, rfl, hp, -⟩
    · exact Or.inr ⟨e, s, hm, (R.eventually_edgeCurve_core hm).self_of_nhds⟩
    · exact Or.inl ⟨p.1, (R.pieceX p, R.time p s),
        Or.inr (mem_iUnion.2 ⟨p.2, rfl, (R.time_mem hp).2⟩),
        (R.curveOf_strandOf hp).1⟩

/-- The shadow is closed. -/
theorem isClosed_shadow [Finite E] [Finite S] : IsClosed R.shadow :=
  ((isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
      (R.contMDiff_blockSquare c).continuous).union
    (isCompact_iUnion fun σ => isCompact_Icc.image (R.contMDiff_curveOf σ).continuous)).isClosed

/-- Every piece is a leg of a rectangle. -/
theorem exists_leg (t : S) (r : (R.data t).Ribbon) :
    ∃ c, r ∈ (R.data t).below c ∨ r ∈ (R.data t).above c := by
  have h : ((R.data t).levels r).1 ∈ Ioo (0 : ℝ) 1 ∨ ((R.data t).levels r).2 ∈ Ioo (0 : ℝ) 1 := by
    rcases R.piece_cases ⟨t, r⟩ with ⟨e, b, he⟩ | ⟨q, hq⟩
    · have hl := R.levels_line e b
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
      obtain rfl := eq_of_heq he
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hl
      exacts [Or.inl hl.1, Or.inr hl.2]
    · have h := R.levels_inner q.1 q.2
      rw [← hq] at h
      exact Or.inl h.1
  rcases h with h | h
  · exact (R.attached_start t r h).imp fun _ => Or.inr
  · exact (R.attached_finish t r h).imp fun _ => Or.inl

/-- The flat graph of a filling has its squares and curves. -/
theorem shadow_eq [Finite E] [Finite S] [RightRigidCategory C] :
    R.shadow =
      (⋃ c, R.flatGraph.square c '' unitSquare) ∪ ⋃ r, R.flatGraph.curve r '' Icc 0 1 :=
  (congrArg₂ (· ∪ ·)
    (R.blockNo.symm.surjective.iUnion_comp fun c => R.blockSquare c '' unitSquare)
    (R.strandNo.symm.surjective.iUnion_comp fun σ => R.curveOf σ '' Icc (0 : ℝ) 1)).symm

end LegSystem.Filling

section Drawing

variable {F : BordismB.ClosedOrientedManifold 2} {T : TriangulationB F.carrier}
  {square : Fin T.numVertices → Fin T.numVertices → Fin T.numVertices → ℝ × ℝ → F.carrier}
  {core : Fin T.numVertices → Fin T.numVertices → ℝ → F.carrier}
  {L : LegSystem F (OrderedEdge T) (OrderedTriangle T)}

/-- A triangle has three vertices. -/
theorem OrderedTriangle.card_vertices (t : OrderedTriangle T) : t.vertices.card = 3 :=
  Finset.card_eq_three.2 ⟨_, _, _, t.2.1.ne_ab, t.2.1.ne_ac, t.2.1.ne_bc, rfl⟩

/-- The end of a curve is in the triangle of its site. -/
theorem core_level_mem_openFace (hface : ∀ t q, L.site t q ∈ openFace T t.vertices)
    (e : OrderedEdge T) (b : Bool) :
    L.core e (level b) ∈ openFace T (L.siteOf e b).vertices := by
  rw [L.straight e b (level b) right_mem_uIcc]
  exact hface _ _

/-- The middle time lies between the windows. -/
theorem half_mem_windows (hdr : IsDualGraphDrawing T square core)
    (hcore : ∀ e, L.core e = core e.1.1 e.1.2)
    (hface : ∀ t q, L.site t q ∈ openFace T t.vertices) (e : OrderedEdge T) :
    (1 / 2 : ℝ) ∈ Icc (L.window e false) (L.window e true) := by
  have key : ∀ b, (1 / 2 : ℝ) ∉ uIcc (L.window e b) (level b) := fun b h => by
    have h2 : core e.1.1 e.1.2 (1 / 2) ∈ openFace T (L.siteOf e b).vertices := by
      rw [← hcore, L.straight e b _ h]; exact hface _ _
    have hcard := OrderedTriangle.card_vertices (L.siteOf e b)
    rw [eq_of_mem_openFace h2 (hdr.2.1 _ _ e.2.1 e.2.2).2.2.2.1,
      Finset.card_pair e.2.1.ne] at hcard
    omega
  constructor <;> by_contra h <;> rw [not_le] at h
  · exact key false (Icc_subset_uIcc' ⟨by norm_num [level], h.le⟩)
  · exact key true (Icc_subset_uIcc ⟨h.le, by norm_num [level]⟩)

/-- Each half of a curve runs in the triangle at its end. -/
theorem core_mem_openFace (hT : T.IsOfClass (𝓡 2) 1) (hdr : IsDualGraphDrawing T square core)
    (hcore : ∀ e, L.core e = core e.1.1 e.1.2)
    (hface : ∀ t q, L.site t q ∈ openFace T t.vertices) (e : OrderedEdge T) (b : Bool) :
    ({e.1.1, e.1.2} : Finset _) ⊆ (L.siteOf e b).vertices ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (if b then 1 / 2 < s else s < 1 / 2) →
        L.core e s ∈ openFace T (L.siteOf e b).vertices := by
  set V := (L.siteOf e b).vertices
  obtain ⟨hsm, -, -, -, hoff⟩ := hdr.2.1 _ _ e.2.1 e.2.2
  have hend : core e.1.1 e.1.2 (level b) ∈ openFace T V :=
    hcore e ▸ core_level_mem_openFace hface e b
  refine ⟨?_, fun s hs hsb => ?_⟩
  · obtain ⟨t, -, -, hi, hj, ht⟩ := hoff (level b) (by cases b <;> simp [level])
      (by cases b <;> norm_num [level])
    simp [Finset.insert_subset_iff, V, eq_of_mem_openFace hend ht, hi, hj]
  let W : Finset (Fin T.numVertices) → Set F.carrier := fun t => {x | ∀ i ∈ t, 0 < T.coord x i}
  have hW : ∀ t, IsOpen (W t) := fun t => by
    simp only [W, ofPred_forall]
    exact t.finite_toSet.isOpen_biInter fun i _ =>
      isOpen_lt continuous_const (T.continuous_coord i)
  have hWmem : ∀ t : Finset _, t.card = 3 → ∀ x ∈ W t, x ∈ openFace T t := by
    intro t h3 x hx
    obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := Finset.card_eq_three.1 h3
    exact (mem_openFace_triangle hT hij hil hjl (hx i (by simp)) (hx j (by simp))
      (hx l (by simp))).2
  have hmemW : ∀ t, ∀ x ∈ openFace T t, x ∈ W t := fun t x hx i hi =>
    (coord_pos_iff_of_mem_openFace hx i).2 hi
  set I : Set ℝ := if b then Ioc (1 / 2) 1 else Ico 0 (1 / 2) with hI
  have hIc : _root_.IsPreconnected I := by
    cases b <;> simp only [hI, Bool.false_eq_true, if_false, if_true]
    exacts [isPreconnected_Ico, isPreconnected_Ioc]
  have hIs : s ∈ I := by
    cases b <;> simp only [hI, Bool.false_eq_true, if_false, if_true] at hsb ⊢
    exacts [⟨hs.1, hsb⟩, ⟨hsb, hs.2⟩]
  have hIb : level b ∈ I := by cases b <;> norm_num [hI, level]
  have hI01 : ∀ r ∈ I, r ∈ Icc (0 : ℝ) 1 ∧ r ≠ 1 / 2 := by
    intro r hr
    cases b <;> simp only [hI, Bool.false_eq_true, if_false, if_true] at hr
    · exact ⟨⟨hr.1, by linarith [hr.2]⟩, hr.2.ne⟩
    · exact ⟨⟨by linarith [hr.1], hr.2⟩, hr.1.ne'⟩
  set φ := core e.1.1 e.1.2
  set u := φ ⁻¹' W V
  set w := φ ⁻¹' ⋃ t ∈ {t : Finset _ | t.card = 3 ∧ t ≠ V}, W t
  have hcov : I ⊆ u ∪ w := fun r hr => by
    obtain ⟨t, -, h3, -, -, ht⟩ := hoff r (hI01 r hr).1 (hI01 r hr).2
    rcases eq_or_ne t V with rfl | hne
    · exact Or.inl (hmemW _ _ ht)
    · exact Or.inr (mem_iUnion₂.2 ⟨t, ⟨h3, hne⟩, hmemW _ _ ht⟩)
  have hdisj : I ∩ (u ∩ w) = ∅ := eq_empty_of_forall_notMem fun r ⟨_, h1, h2⟩ => by
    obtain ⟨t, ⟨h3, hne⟩, ht⟩ := mem_iUnion₂.1 h2
    exact hne (eq_of_mem_openFace (hWmem t h3 _ ht)
      (hWmem V (OrderedTriangle.card_vertices _) _ h1))
  rw [hcore]
  refine hWmem V (OrderedTriangle.card_vertices _) _ ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 hIc u w ((hW V).preimage hsm.continuous)
    ((isOpen_biUnion fun t _ => hW t).preimage hsm.continuous) hcov hdisj with h | h
  · exact h hIs
  · exact absurd ⟨hIb, hmemW _ _ hend, h hIb⟩ (hdisj ▸ notMem_empty (level b))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} (R : L.Filling A)

/-- The open faces of the points of the shadow. -/
theorem LegSystem.Filling.openFace_cases (hT : T.IsOfClass (𝓡 2) 1)
    (hdr : IsDualGraphDrawing T square core) (hcore : ∀ e, L.core e = core e.1.1 e.1.2)
    (hface : ∀ t q, L.site t q ∈ openFace T t.vertices) {x : F.carrier} (hx : x ∈ R.shadow) :
    (∃ t, (∃ q ∈ (R.data t).traceSet, x = L.site t q) ∧ x ∈ openFace T t.vertices) ∨
      (∃ e b, x ∈ L.core e '' uIcc (L.window e b) (1 / 2) ∧
        x ∈ openFace T (L.siteOf e b).vertices) ∨
      ∃ e : OrderedEdge T, x = L.core e (1 / 2) ∧ x ∈ openFace T {e.1.1, e.1.2} := by
  rcases R.shadow_cases hx with ⟨t, q, hq, rfl⟩ | ⟨e, s, hs, rfl⟩
  · exact Or.inl ⟨t, ⟨q, hq, rfl⟩, hface t q⟩
  have hI : s ∈ Icc (0 : ℝ) 1 :=
    ⟨(L.window_mem e false).1.le.trans hs.1, hs.2.trans (L.window_mem e true).2.le⟩
  rcases lt_trichotomy s (1 / 2) with h | rfl | h
  · exact Or.inr (Or.inl ⟨e, false, mem_image_of_mem _ (Icc_subset_uIcc ⟨hs.1, h.le⟩),
      (core_mem_openFace hT hdr hcore hface e false).2 s hI (by simpa using h)⟩)
  · exact Or.inr (Or.inr ⟨e, rfl, hcore e ▸ (hdr.2.1 _ _ e.2.1 e.2.2).2.2.2.1⟩)
  · exact Or.inr (Or.inl ⟨e, true, mem_image_of_mem _ (Icc_subset_uIcc' ⟨h.le, hs.2⟩),
      (core_mem_openFace hT hdr hcore hface e true).2 s hI (by simpa using h)⟩)

/-- The sides of a triangle are its edges. -/
theorem exists_sideEdge_eq (t : OrderedTriangle T) {e : OrderedEdge T}
    (h : ({e.1.1, e.1.2} : Finset _) ⊆ t.vertices) : ∃ i, sideEdge t i = e := by
  have h1 := t.2.2.1
  have h2 := t.2.2.2
  have h3 := e.2.1
  simp only [OrderedTriangle.vertices, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_insert, Finset.mem_singleton] at h
  obtain ⟨ha | ha | ha, hb | hb | hb⟩ := h <;> rw [ha, hb] at h3 <;> first
    | (exfalso; order)
    | exact ⟨2, Subtype.ext (Prod.ext ha.symm hb.symm)⟩
    | exact ⟨1, Subtype.ext (Prod.ext ha.symm hb.symm)⟩
    | exact ⟨0, Subtype.ext (Prod.ext ha.symm hb.symm)⟩

/-- **The faces of a filled dual graph are discs.** -/
theorem LegSystem.Filling.nonempty_face_homeomorph (hT : T.IsOfClass (𝓡 2) 1)
    (hdr : IsDualGraphDrawing T square core) (hcore : ∀ e, L.core e = core e.1.1 e.1.2)
    (hface : ∀ t q, L.site t q ∈ openFace T t.vertices)
    (hsides : ∀ t i, ∃ b, L.siteOf (sideEdge t i) b = t)
    (hjoin : ∀ t, ∃ c₀, ∀ c, c = c₀ ∨ ∃ r, (r ∈ (R.data t).below c₀ ∨ r ∈ (R.data t).above c₀) ∧
      (r ∈ (R.data t).below c ∨ r ∈ (R.data t).above c)) :
    ∀ x ∉ R.shadow, Nonempty (connectedComponentIn R.shadowᶜ x ≃ₜ ℝ × ℝ) := by
  intro x hx
  refine FurtherNotions.RTDefect.nonempty_connectedComponentIn_compl_homeomorph T
    (fun s hs => exists_coface_card_eq_three T hs) R.isClosed_shadow (fun v => ?_)
    (fun s hs h2 => ?_) (fun τ hτ h3 => ?_) hx
  · refine disjoint_left.2 fun y hy hy' => ?_
    have key : ∀ s : Finset (Fin T.numVertices), y ∈ openFace T s → s.card ≤ 1 := fun s h =>
      (Finset.card_le_card (subset_of_mem_openFace_of_mem_simplex h hy')).trans
        (Finset.card_singleton v).le
    rcases R.openFace_cases hT hdr hcore hface hy with ⟨t, -, h⟩ | ⟨e, b, -, h⟩ | ⟨e, -, h⟩ <;>
      have hle := key _ h
    · rw [OrderedTriangle.card_vertices] at hle; omega
    · rw [OrderedTriangle.card_vertices] at hle; omega
    · rw [Finset.card_pair e.2.1.ne] at hle; omega
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨e, he⟩ : ∃ e : OrderedEdge T, ({e.1.1, e.1.2} : Finset _) = {i, j} := by
      rcases lt_or_gt_of_ne hij with h | h
      exacts [⟨⟨(i, j), h, hs⟩, rfl⟩,
        ⟨⟨(j, i), h, Finset.pair_comm i j ▸ hs⟩, Finset.pair_comm j i⟩]
    rw [← he]
    have hmid : L.core e (1 / 2) ∈ openFace T {e.1.1, e.1.2} :=
      hcore e ▸ (hdr.2.1 _ _ e.2.1 e.2.2).2.2.2.1
    refine ⟨_, ⟨R.core_mem_shadow (half_mem_windows hdr hcore hface e),
      mem_simplex_of_mem_openFace hmid Subset.rfl⟩, fun y hy => ?_⟩
    have key : ∀ s : Finset (Fin T.numVertices), y ∈ openFace T s →
        s ⊆ {e.1.1, e.1.2} := fun s h => subset_of_mem_openFace_of_mem_simplex h hy.2
    rcases R.openFace_cases hT hdr hcore hface hy.1 with ⟨t, -, h⟩ | ⟨e', b, -, h⟩ | ⟨e', rfl, h⟩
    · have := Finset.card_le_card (key _ h)
      rw [OrderedTriangle.card_vertices, Finset.card_pair e.2.1.ne] at this; omega
    · have := Finset.card_le_card (key _ h)
      rw [OrderedTriangle.card_vertices, Finset.card_pair e.2.1.ne] at this; omega
    · obtain ⟨h1, h2⟩ : (e'.1.1 = e.1.1 ∨ e'.1.1 = e.1.2) ∧ (e'.1.2 = e.1.1 ∨ e'.1.2 = e.1.2) := by
        simpa [Finset.insert_subset_iff] using key _ h
      obtain rfl : e' = e := by
        have a := e.2.1
        have a' := e'.2.1
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        exacts [absurd (h1.trans h2.symm) a'.ne, Subtype.ext (Prod.ext h1 h2),
          absurd (h1 ▸ h2 ▸ a') a.not_gt, absurd (h1.trans h2.symm) a'.ne]
      rfl
  · obtain ⟨t, rfl⟩ : ∃ t : OrderedTriangle T, t.vertices = τ := by
      set f := τ.orderEmbOfFin h3
      have himg : ({f 0, f 1, f 2} : Finset _) = τ := by
        refine Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, f, Finset.orderEmbOfFin_mem]) ?_
        rw [Finset.card_eq_three.2 ⟨f 0, f 1, f 2, f.injective.ne (by decide),
          f.injective.ne (by decide), f.injective.ne (by decide), rfl⟩, h3]
      have h01 : f 0 < f 1 := f.strictMono (by decide)
      have h12 : f 1 < f 2 := f.strictMono (by decide)
      exact ⟨⟨(f 0, f 1, f 2), ⟨h01.ne, (h01.trans h12).ne, h12.ne, himg.symm ▸ hτ⟩, h01, h12⟩,
        himg⟩
    obtain ⟨c₀, hc₀⟩ := hjoin t
    set Z := L.site t '' (R.data t).traceSet
    set K : {eb : OrderedEdge T × Bool // L.siteOf eb.1 eb.2 = t} → Set F.carrier := fun p =>
      L.core p.1.1 '' uIcc (L.window p.1.1 p.1.2) (1 / 2)
    have hmeet : ∀ p, (Z ∩ K p).Nonempty := by
      rintro ⟨⟨e, b⟩, rfl⟩
      refine ⟨_, ⟨(L.place e b, L.height e b (L.window e b)),
        Or.inr (mem_iUnion.2 ⟨R.line e b, (R.place_line e b).symm, ?_⟩),
        (L.straight e b _ left_mem_uIcc).symm⟩, mem_image_of_mem _ left_mem_uIcc⟩
      have hl := R.levels_line e b
      rw [L.height_window]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hl ⊢
      · exact ⟨⟨by linarith [hl.1.2], hl.2⟩, by norm_num, by norm_num⟩
      · exact ⟨⟨hl.1, by linarith [hl.2.1]⟩, by norm_num, by norm_num⟩
    have hcut : R.shadow ∩ T.simplex t.vertices = Z ∪ ⋃ p, K p := by
      refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ (iUnion_subset ?_))
      · have key : ∀ s : Finset (Fin T.numVertices), y ∈ openFace T s → s ⊆ t.vertices :=
          fun s h => subset_of_mem_openFace_of_mem_simplex h hy.2
        have eqt : ∀ t' : OrderedTriangle T, y ∈ openFace T t'.vertices → t' = t := fun t' h =>
          OrderedTriangle.ext_vertices (Finset.eq_of_subset_of_card_le (key _ h)
            (by rw [OrderedTriangle.card_vertices, OrderedTriangle.card_vertices]))
        rcases R.openFace_cases hT hdr hcore hface hy.1 with
          ⟨t', ⟨q, hq, rfl⟩, h⟩ | ⟨e, b, hye, h⟩ | ⟨e, rfl, h⟩
        · obtain rfl := eqt t' h
          exact Or.inl ⟨q, hq, rfl⟩
        · exact Or.inr (mem_iUnion.2 ⟨⟨(e, b), eqt _ h⟩, hye⟩)
        · obtain ⟨i, rfl⟩ := exists_sideEdge_eq t (key _ h)
          obtain ⟨b, hb⟩ := hsides t i
          exact Or.inr (mem_iUnion.2 ⟨⟨(_, b), hb⟩, mem_image_of_mem _ right_mem_uIcc⟩)
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨R.site_mem_shadow t hq, mem_simplex_of_mem_openFace (hface t q) Subset.rfl⟩
      · rintro ⟨⟨e, b⟩, rfl⟩ _ ⟨s, hs, rfl⟩
        have hh := half_mem_windows hdr hcore hface e
        obtain ⟨hsub, hhalf⟩ := core_mem_openFace hT hdr hcore hface e b
        have hsw : s ∈ Icc (L.window e false) (L.window e true) ∧
            (if b then 1 / 2 ≤ s else s ≤ 1 / 2) := by
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hs ⊢
          · rw [uIcc_of_le hh.1] at hs; exact ⟨⟨hs.1, hs.2.trans hh.2⟩, hs.2⟩
          · rw [uIcc_of_ge hh.2] at hs; exact ⟨⟨hh.1.trans hs.1, hs.2⟩, hs.1⟩
        refine ⟨R.core_mem_shadow hsw.1, ?_⟩
        rcases eq_or_ne s (1 / 2) with rfl | hne
        · exact mem_simplex_of_mem_openFace (hcore e ▸ (hdr.2.1 _ _ e.2.1 e.2.2).2.2.2.1) hsub
        · refine mem_simplex_of_mem_openFace (hhalf s ⟨(L.window_mem e false).1.le.trans hsw.1.1,
            hsw.1.2.trans (L.window_mem e true).2.le⟩ ?_) Subset.rfl
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hsw ⊢
          exacts [lt_of_le_of_ne hsw.2 hne, lt_of_le_of_ne hsw.2 hne.symm]
    rw [hcut]
    have hZ : _root_.IsPreconnected Z :=
      ((R.data t).isPreconnected_trace (R.rect_mem t) (R.exists_leg t) c₀ hc₀).image _
        (L.site_smooth t).continuous.continuousOn
    obtain ⟨z, hz⟩ : Z.Nonempty :=
      ⟨L.site t (((R.data t).rect c₀).1.1, ((R.data t).rect c₀).2.1), mem_image_of_mem _
        (Or.inl (mem_iUnion.2 ⟨c₀, ⟨le_rfl, ((R.data t).rect_mem c₀).2.1.le⟩, le_rfl,
          ((R.data t).rect_mem c₀).2.2.2.le⟩))⟩
    refine isPreconnected_of_forall z fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨Z, subset_union_left, hz, hy, hZ⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hy
      exact ⟨Z ∪ K p, union_subset_union_right _ (subset_iUnion K p), Or.inl hz, Or.inr hp,
        hZ.union' (hmeet p)
          (isPreconnected_uIcc.image _ (L.core_smooth _).continuous.continuousOn)⟩

end Drawing

end FieldTheoryResults.RTDefect

end
