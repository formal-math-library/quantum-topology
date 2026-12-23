/-
The regions of a frame hold straight balls.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.BallUpright
import Canon.Homfly.GraphBasis.Proofs.Spanning.CutState
import Canon.Homfly.GraphBasis.Proofs.Spanning.RegionPart

/-!
# The parts of figures in the regions of a frame

A figure in the neighbourhood of a spine that is one straight strand in the middle of every cut
has straight balls as its parts in the regions of the frame.

## Main results

* `SkeinStructure.GraphBasis.SpineFrame.exists_edgeCuts`,
  `SkeinStructure.GraphBasis.SpineFrame.isStraightBall_edge`.
* `SkeinStructure.GraphBasis.SpineFrame.coupon_split`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- A preconnected set covered by disjoint open sets lies in one of them. -/
theorem exists_subset_of_isPreconnected {X ι : Type*} [TopologicalSpace X] {O : ι → Set X}
    (hO : ∀ i, IsOpen (O i)) (hdisj : Pairwise fun i j => Disjoint (O i) (O j)) {A : Set X}
    (hA : _root_.IsPreconnected A) (hne : A.Nonempty) (hsub : A ⊆ ⋃ i, O i) : ∃ i, A ⊆ O i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, hA.subset_left_of_subset_union (v := ⋃ j ∈ ({i}ᶜ : Set ι), O j) (hO i)
    (isOpen_biUnion fun j _ => hO j) (disjoint_iUnion₂_right.2 fun j hj => hdisj (Ne.symm hj))
    (fun y hy => ?_) ⟨x, hx, hi⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
  rcases eq_or_ne j i with rfl | h
  exacts [Or.inl hj, Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S} {G : Figure C}

variable (F : SpineFrame M)

/-- The middle of a cut is open. -/
theorem isOpen_image_cutCore (b : SpineCut M) : IsOpen (F.cut b '' cutCore M b) := by
  obtain ⟨hU, hsub, hs, hinj, -, -⟩ := F.cut_chart b
  have hI : IsOpen (cutInterval M b) := by
    unfold cutInterval
    split_ifs <;> exact isOpen_Ioo
  have hopen : IsOpen (cutCore M b) :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
      (by fun_prop)).inter (hI.preimage continuous_snd.snd)
  have hcU : cutCore M b ⊆ F.cutDom b :=
    ((cutCore_subset_cutWindow b).trans (cutWindow_subset_cutBox b)).trans hsub
  exact (Manifold.contDiffOn_invFunOn_of_bijective_fderiv hopen (hs.mono hcU) (hinj.mono hcU)
    fun p hp => (F.cut_chart b).bijective_fderiv (hcU hp)).1

/-- The middles are disjoint. -/
theorem pairwise_disjoint_cutCore :
    Pairwise fun b b' => Disjoint (F.cut b '' cutCore M b) (F.cut b' '' cutCore M b') :=
  fun _ _ h => (F.cut_disjoint h).mono
    (image_mono ((cutCore_subset_cutWindow _).trans (cutWindow_subset_cutBox _)))
    (image_mono ((cutCore_subset_cutWindow _).trans (cutWindow_subset_cutBox _)))

/-- The points of the spine are in its neighbourhood. -/
theorem SpineFrame.mem_V_of_mem_shape {col : Fin M.graph.diagram.graph.ribbons → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ shape M.graph.diagram col) :
    z.1 ∈ F.V := by
  obtain ⟨hc, r, s, hs, a, -, b, -, c, rfl⟩ := hz
  exact F.support_subset ⟨M.graph.diagram.strand_mem_support r hs, hc⟩

/-- **Straight strands are the spine.**  Where a figure is one straight strand of colour `a` in a
closed middle it is there the spine, coloured by `a`. -/
theorem IsStraightAt.mem_iff {b : SpineCut M} {a : C} (h : IsStraightAt F b a G)
    {col : Fin M.graph.diagram.graph.ribbons → C} (hcol : col b.1.1 = a)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∈ F.cut b '' cutWindow M b) :
    z ∈ G.1 ↔ z ∈ shape M.graph.diagram col := by
  subst hcol
  exact (h.1 z hz).trans (F.mem_shape_iff col b
    (union_subset_union_left _ (Icc_subset_Icc (by norm_num) (by norm_num))) hz).symm

/-- A point of the neighbourhood in a straight end of a region is in the middle of a cut. -/
theorem SpineFrame.exists_mem_core {R : SpineRegion M} {p : ℝ × ℝ × ℝ} (hp : p ∈ column)
    (hV : F.region R p ∈ F.V) (hz : p.2.2 ≤ F.δ ∨ 1 - F.δ ≤ p.2.2) :
    ∃ b, F.region R p ∈ F.cut b '' cutCore M b :=
  (F.region_capture R p hp hV).resolve_left fun h => hz.elim
    (fun h' => absurd h.2.1 (not_lt.2 h')) fun h' => absurd h.2.2 (not_lt.2 h')

/-- The axis of an edge is on the spine. -/
theorem SpineFrame.axis_mem_shape (r : Fin M.graph.diagram.graph.ribbons)
    (col : Fin M.graph.diagram.graph.ribbons → C) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    ∃ z ∈ shape M.graph.diagram col, z.1 = F.region (.inr r) (1 / 2, 1 / 2, t) := by
  have h : ((fun z => (F.region (.inr r) z.1, fderiv ℝ (F.region (.inr r)) z.1 z.2.1,
      fderiv ℝ (F.region (.inr r)) z.1 z.2.2.1, z.2.2.2))
        (((1 / 2, 1 / 2, t), (0, 0, 1), (1, 0, 0), col r) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) ∈
      {z ∈ shape M.graph.diagram col | z.1 ∈ F.region (.inr r) '' columnSlab} := by
    rw [F.edge_shape]
    refine mem_image_of_mem _ (mem_rowLines_straight.2 ⟨((1 / 2, 1 / 2), (1, 0), col r, true),
      rfl, t, ht, 1, one_pos, 1, one_pos, 0, ?_⟩)
    simp [outward]
  exact ⟨_, h.1, rfl⟩

/-- The straight end `top` of an edge. -/
def edgeZone (δ : ℝ) (top : Bool) : Set ℝ :=
  if top then Ico (1 - δ) 2 else Ioc (-1) δ

/-- The heights of a straight end are heights of the column, outside of its middle. -/
theorem mem_edgeZone {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) {top : Bool} {t : ℝ}
    (ht : t ∈ edgeZone δ top) : t ∈ Ioo (-1 : ℝ) 2 ∧ (t ≤ δ ∨ 1 - δ ≤ t) := by
  cases top <;> simp only [edgeZone, Bool.false_eq_true, if_false, if_true] at ht
  · exact ⟨⟨ht.1, by linarith [ht.2]⟩, Or.inl ht.2⟩
  · exact ⟨⟨by linarith [ht.1], ht.2⟩, Or.inr ht.1⟩

/-- **The cuts at the ends of an edge.** -/
theorem SpineFrame.exists_edgeCuts (r : Fin M.graph.diagram.graph.ribbons) :
    ∃ b : Bool → SpineCut M, (∀ top, ∀ t ∈ edgeZone F.δ top,
      F.region (.inr r) (1 / 2, 1 / 2, t) ∈ F.cut (b top) '' cutCore M (b top)) ∧
      ∀ b' : SpineCut M, b'.1.1 = r → ∃ top, b' = b top := by
  have hU := F.region_chart (.inr r)
  have hcolm : ∀ t ∈ Ioo (-1 : ℝ) 2, ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ column := fun t ht =>
    ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, Ioo_subset_Icc_self ht⟩
  have key : ∀ top, ∃ b, ∀ t ∈ edgeZone F.δ top,
      F.region (.inr r) (1 / 2, 1 / 2, t) ∈ F.cut b '' cutCore M b := fun top => by
    have hI : _root_.IsPreconnected ((fun t : ℝ => F.region (.inr r) (1 / 2, 1 / 2, t)) ''
        edgeZone F.δ top) := by
      refine (show _root_.IsPreconnected (edgeZone F.δ top) by
        cases top <;> simp only [edgeZone, Bool.false_eq_true, if_false, if_true]
        exacts [isPreconnected_Ioc, isPreconnected_Ico]).image _ ?_
      refine hU.2.2.1.continuousOn.comp (by fun_prop) fun t ht => hU.2.1 (hcolm t ?_)
      exact (mem_edgeZone F.δ_pos F.δ_lt ht).1
    have hne : ((fun t : ℝ => F.region (.inr r) (1 / 2, 1 / 2, t)) ''
        edgeZone F.δ top).Nonempty := by
      refine Nonempty.image _ ?_
      cases top <;> simp only [edgeZone, Bool.false_eq_true, if_false, if_true, nonempty_Ioc,
        nonempty_Ico] <;> linarith [F.δ_pos]
    obtain ⟨b, hb⟩ := exists_subset_of_isPreconnected (isOpen_image_cutCore F)
      (pairwise_disjoint_cutCore F) hI hne (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨h1, h2⟩ := mem_edgeZone F.δ_pos F.δ_lt ht
        obtain ⟨z, hz, hze⟩ := F.axis_mem_shape r M.graph.diagram.colouring.ribbon h1
        exact mem_iUnion.2 (F.exists_mem_core (hcolm t h1) (hze ▸ F.mem_V_of_mem_shape hz) h2))
    exact ⟨b, fun t ht => hb (mem_image_of_mem _ ht)⟩
  choose b hb using key
  refine ⟨b, hb, fun b' hb' => ?_⟩
  obtain ⟨t, ht, z, hz, hzone, e⟩ := F.cut_meets b'
  obtain ⟨top, htop⟩ : ∃ top, z ∈ edgeZone F.δ top := by
    rcases hzone with h | h
    · exact ⟨false, by simp only [edgeZone, Bool.false_eq_true, if_false]; exact ⟨hz.1, h⟩⟩
    · exact ⟨true, by simp only [edgeZone, if_true]; exact ⟨h, hz.2⟩⟩
  refine ⟨top, by_contra fun hne => disjoint_left.1 (pairwise_disjoint_cutCore F hne) ?_
    (hb' ▸ hb top z htop)⟩
  rw [← e]
  refine mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  show t ∈ cutInterval M b'
  unfold cutInterval
  split_ifs <;> constructor <;> linarith [ht.1, ht.2]

/-- A coupon avoiding the middles is in or out of every region. -/
theorem SpineFrame.coupon_split (hG : IsInFrame F G)
    (hcore : ∀ w ∈ G.2, ∀ q, ∀ b, w.1 q ∉ F.cut b '' cutCore M b) (R : SpineRegion M) :
    ∀ w ∈ G.2, (∀ q, w.1 q ∈ F.region R '' column) ∨ ∀ q, w.1 q ∉ F.region R '' column :=
  fun w hw => mem_column_or_notMem (F.region_chart R) (isOpen_middleBox F.δ)
    (middleBox_subset_column F.δ F.δ_pos) (hG.shown.continuous_coupon hw) fun q ⟨p, hp, e⟩ =>
      ⟨p, (F.region_capture R p hp (e ▸ hG.coupons w hw q)).resolve_right fun ⟨b, hb⟩ =>
        hcore w hw q b (e ▸ hb), e⟩

/-- **An edge holds a straight ball.** -/
theorem SpineFrame.isStraightBall_edge (hG : IsInFrame F G) {a : SpineCut M → C}
    (ha : ∀ b, IsStraightAt F b (a b) G) (r : Fin M.graph.diagram.graph.ribbons)
    {b : Bool → SpineCut M} (hb : ∀ top, ∀ t ∈ edgeZone F.δ top,
      F.region (.inr r) (1 / 2, 1 / 2, t) ∈ F.cut (b top) '' cutCore M (b top)) :
    IsStraightBall (.of (a (b false), true)) (.of (a (b true), true)) F.δ
      (columnPart G (F.region (.inr r))) := by
  have hU := F.region_chart (.inr r)
  have hcore : ∀ w ∈ G.2, ∀ q, ∀ b, w.1 q ∉ F.cut b '' cutCore M b := fun w hw q b h =>
    (ha b).2 w hw q (image_mono (cutCore_subset_cutWindow b) h)
  -- the part of the figure at a straight end
  have hiff : ∀ top, ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z ∈ (columnPart G (F.region (.inr r))).1 ∧ z.1.2.2 ∈ edgeZone F.δ top ↔
        z ∈ rowLines (.of (a (b top), true)) (fun x _ => x) (edgeZone F.δ top) := by
    intro top z
    have hmem : ∀ col : Fin M.graph.diagram.graph.ribbons → C, z.1 ∈ columnSlab →
        ((fun z => (F.region (.inr r) z.1, fderiv ℝ (F.region (.inr r)) z.1 z.2.1,
          fderiv ℝ (F.region (.inr r)) z.1 z.2.2.1, z.2.2.2)) z ∈ shape M.graph.diagram col ↔
          z ∈ rowLines (.of (col r, true)) (fun x _ => x) (Ioo (-1) 2)) := by
      intro col hz
      constructor
      · intro h
        obtain ⟨z', hz', e⟩ := (F.edge_shape col r).subset ⟨h, mem_image_of_mem _ hz⟩
        have hz'c : z'.1 ∈ column := by
          obtain ⟨x, hx, t, ht, x', -, y, -, k, rfl⟩ := hz'
          exact ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self
            ((RibbonDiagramB.boundary _).mem_openSquare x hx).2⟩, Ioo_subset_Icc_self ht⟩
        rwa [← hU.eq_of_push_eq hz'c (columnSlab_subset_column hz) e]
      · intro h
        exact ((F.edge_shape col r).superset (mem_image_of_mem _ h)).1
    have hb' : ∀ {t : ℝ}, t ∈ edgeZone F.δ top → z.1 = (1 / 2, 1 / 2, t) →
        F.region (.inr r) z.1 ∈ F.cut (b top) '' cutWindow M (b top) := fun ht e =>
      e ▸ image_mono (cutCore_subset_cutWindow _) (hb top _ ht)
    constructor
    · rintro ⟨⟨hslab, hG'⟩, hzone⟩
      obtain ⟨b', hb''⟩ := F.exists_mem_core (columnSlab_subset_column hslab)
        (hG.ribbons _ hG') (mem_edgeZone F.δ_pos F.δ_lt hzone).2
      have h1 := (hmem (fun _ => a b') hslab).1 (((ha b').mem_iff F (col := fun _ => a b') rfl
        (image_mono (cutCore_subset_cutWindow _) hb'')).1 hG')
      obtain ⟨x, hx, t, -, x', hx', y, hy, k, rfl⟩ := h1
      obtain rfl : x = ((1 / 2, 1 / 2), (1, 0), a b', true) := hx
      obtain rfl : b' = b top := by_contra fun hne =>
        disjoint_left.1 (pairwise_disjoint_cutCore F hne) hb'' (hb top t hzone)
      exact ⟨_, rfl, t, hzone, x', hx', y, hy, k, rfl⟩
    · rintro ⟨x, hx, t, ht, x', hx', y, hy, k, rfl⟩
      obtain rfl : x = ((1 / 2, 1 / 2), (1, 0), a (b top), true) := hx
      have ht' := (mem_edgeZone F.δ_pos F.δ_lt ht).1
      have hslab : ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ columnSlab :=
        ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht'⟩
      refine ⟨⟨hslab, ((ha (b top)).mem_iff F (col := fun _ => a (b top)) rfl (hb' ht rfl)).2 ?_⟩,
        ht⟩
      exact (hmem (fun _ => a (b top)) hslab).2 ⟨_, rfl, t, ht', x', hx', y, hy, k, rfl⟩
  refine ⟨F.δ_pos, by linarith [F.δ_lt], fun z => ?_, fun z => ?_, ?_, ?_⟩
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hiff false z)
    · exact ⟨h.1, by simp only [edgeZone, Bool.false_eq_true, if_false]; exact ⟨h.1.1.2.1, h.2⟩⟩
    · exact ⟨h.1, (mem_edgeZone F.δ_pos F.δ_lt h.2).2.resolve_right fun h' => by
        have := h.2
        simp only [edgeZone, Bool.false_eq_true, if_false, mem_Ioc] at this
        linarith [this.2, F.δ_lt]⟩
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hiff true z)
    · exact ⟨h.1, by simp only [edgeZone, if_true]; exact ⟨h.2, h.1.1.2.2⟩⟩
    · exact ⟨h.1, (mem_edgeZone F.δ_pos F.δ_lt h.2).2.resolve_left fun h' => by
        have := h.2
        simp only [edgeZone, if_true, mem_Ico] at this
        linarith [this.1, F.δ_lt]⟩
  · intro z hz hzz
    rcases F.region_capture _ z.1 (columnSlab_subset_column hz.1) (hG.ribbons _ hz.2) with
      h | ⟨b', hb'⟩
    · exact h
    · have h1 := ((ha b').mem_iff F (col := fun _ => a b') rfl
        (image_mono (cutCore_subset_cutWindow _) hb')).1 hz.2
      obtain ⟨z', hz', e⟩ := (F.edge_shape _ r).subset ⟨h1, mem_image_of_mem _ hz.1⟩
      obtain ⟨x, hx, t, ht, x', -, y, -, k, rfl⟩ := hz'
      have hop := ((RibbonDiagramB.boundary _).mem_openSquare x hx).2
      rw [← hU.eq_of_push_eq (z := ((1 / 2, x.1.2, t), _)) (by exact
        ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self hop⟩, Ioo_subset_Icc_self ht⟩)
        (columnSlab_subset_column hz.1) e] at hzz ⊢
      exact ⟨⟨⟨by norm_num, by norm_num⟩, hop⟩, hzz⟩
  · rintro w ⟨hw, hwG⟩ q
    exact (F.region_capture _ (w.1 q) (hw q) (hG.coupons _ hwG q)).resolve_right
      fun ⟨b', hb'⟩ => hcore _ hwG q b' hb'

end SkeinStructure.GraphBasis

end
