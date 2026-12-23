/-
The links on the lifted surface are arcs that do not meet.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceRungs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedBand

/-!
# Places and links seen on the surface

On the lifted surface a label has its place on the rim and a face its pushed point.  The link of
two neighbours, one of them a face, is an arc between these whose inside is off the rim and meets
neither a place nor the inside of another such link.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.basePlace`: the place of a label or face.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.disjoint_basePlace`: places are disjoint.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.linkAt_arc`: **links are arcs**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.disjoint_inside_place`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.disjoint_inside`: **their insides are disjoint**.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

omit [DecidableEq G] in
/-- A place of a label is in the boundary. -/
theorem Cut.labelPlace_subset_boundary (c : Cut m m') (st : Stage m p G D)
    (hbd : IsClosed (boundary 3 X)) (t : F ⊕ NewSideLine c p) :
    c.labelPlace st t ⊆ p ⁻¹' boundary 3 X := fun z hz => by
  rcases c.labelPlace_subset st t hz with h | h
  · obtain ⟨u, hu⟩ := mem_iUnion.1 h
    exact closure_minimal sdiff_subset hbd (st.place_subset u hu)
  · exact c.cusp_subset h.1.2

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)

/-- The place of a label or of a face on the surface. -/
abbrev basePlace : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face → Set W :=
  Sum.elim (c.labelPlace st) fun q => {P.drawing.point q}

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- A pushed cell is above the band. -/
theorem cell_subset_shrink {s : Finset (liftedRegion τ S hb).Face}
    (hs : s ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph)) :
    P.drawing.cell s ⊆ (P.base.shrink P.collar).support :=
  (P.drawing.cell_subset_support hs).trans (P.base.support_pushed_subset P.collar _
    P.support_fineDrawing_subset_base P.locallyFinite)

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- The pushed point of a face. -/
theorem point_mem_cell (q : (liftedRegion τ S hb).Face)
    {s : Finset (liftedRegion τ S hb).Face} (h : q ∈ s) : P.drawing.point q ∈ P.drawing.cell s :=
  mem_image_of_mem _ (single_mem_weights h)

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- Different faces have different points. -/
theorem point_injective : Function.Injective P.drawing.point := fun q q' e => by
  have h := P.drawing.injOn (weights_subset_body (.inr (Finset.card_singleton q))
    (single_mem_weights (Finset.mem_singleton_self q)))
    (weights_subset_body (.inr (Finset.card_singleton q'))
      (single_mem_weights (Finset.mem_singleton_self q'))) e
  by_contra hne
  simpa [Pi.single_apply, hne] using congrFun h q

include hrim hrv hbd in
/-- The pushed pattern misses the places of labels. -/
theorem notMem_labelPlace_of_mem_shrink {z : W} (hz : z ∈ (P.base.shrink P.collar).support)
    (t : F ⊕ NewSideLine c p) : z ∉ c.labelPlace st t := fun h =>
  P.shrink_notMem_boundary hrim hrv hbd hz (c.labelPlace_subset_boundary st hbd t h)

omit [T2Space W] [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [DecidableEq G] in
/-- Different labels have disjoint places. -/
theorem disjoint_labelPlace {t t' : F ⊕ NewSideLine c p} (h : t ≠ t')
    (hp : Canon.IsUniversalCover p) :
    Disjoint (c.labelPlace st t) (c.labelPlace st t') := by
  have mixed : ∀ u (l : NewSideLine c p), Disjoint (st.place u) l.1 := fun u l => by
    obtain ⟨l, w, hw, rfl⟩ := l
    exact disjoint_left.2 fun z hz hzl => c.notMem_newSides hp (st.place_subset u hz)
      (connectedComponentIn_subset (p ⁻¹' c.newSides) w hzl)
  rcases t with u | l <;> rcases t' with u' | l'
  · exact st.disjoint_place u u' fun e => h (congrArg Sum.inl e)
  · exact mixed u l'
  · exact (mixed u' l).symm
  · refine disjoint_left.2 fun z hz hz' => h (congrArg Sum.inr (Subtype.ext ?_))
    obtain ⟨l, w, hw, rfl⟩ := l
    obtain ⟨l', w', hw', rfl⟩ := l'
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

include hrim hrv hbd in
/-- **Different labels and faces have disjoint places.** -/
theorem disjoint_basePlace {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : a ≠ a') : Disjoint (P.basePlace a) (P.basePlace a') := by
  rcases a with t | q <;> rcases a' with t' | q'
  · exact disjoint_labelPlace (fun e => h (congrArg Sum.inl e)) hp
  · refine disjoint_singleton_right.2 (P.notMem_labelPlace_of_mem_shrink hrim hrv hbd ?_ t)
    exact P.cell_subset_shrink (.inr (Finset.card_singleton q'))
      (P.point_mem_cell q' (Finset.mem_singleton_self q'))
  · refine disjoint_singleton_left.2 (P.notMem_labelPlace_of_mem_shrink hrim hrv hbd ?_ t')
    exact P.cell_subset_shrink (.inr (Finset.card_singleton q))
      (P.point_mem_cell q (Finset.mem_singleton_self q))
  · exact disjoint_singleton.2 fun e => h (congrArg Sum.inr (P.point_injective e))

/-- The point of a rung at a level. -/
def rungPoint (label : G × Pos → F ⊕ NewSideLine c p) (t : F ⊕ NewSideLine c p)
    (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) (s : ℝ) : W :=
  P.chart (P.foot (coarse x)) ((1 - s) * P.lowEnd label t x + s * P.height x, s)

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- A rung is the set of its points. -/
theorem rung_eq (label : G × Pos → F ⊕ NewSideLine c p) (t : F ⊕ NewSideLine c p)
    (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.rung label t x = P.rungPoint label t x '' Icc 0 1 := image_image _ _ _

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- It is continuous. -/
theorem continuousOn_rungPoint (label : G × Pos → F ⊕ NewSideLine c p)
    (t : F ⊕ NewSideLine c p) (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    ContinuousOn (P.rungPoint label t x) (Icc 0 1) :=
  (P.base.continuousOn_bandChart P.collar (P.foot (coarse x))).comp
    (Continuous.continuousOn (by fun_prop)) fun _ hs => ⟨mem_univ _, hs⟩

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- Its ends. -/
theorem rungPoint_one (label : G × Pos → F ⊕ NewSideLine c p) (t : F ⊕ NewSideLine c p)
    (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.rungPoint label t x 1 = P.drawing.point ((liftedRegion τ S hb).faceBoundary x) := by
  rw [P.point_faceBoundary]
  simp [rungPoint]

theorem rungPoint_zero_mem {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) :
    P.rungPoint (τ.rimLabel S hb hrim hrv hp hbd hX) t x 0 ∈ c.labelPlace st t := by
  simpa [rungPoint] using P.lowEnd_mem_labelPlace hrim hrv hbd hX h

include hrim hrv hbd in
/-- Between its ends it is off the boundary and below the pushed pattern. -/
theorem rungPoint_off {label : G × Pos → F ⊕ NewSideLine c p} {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    p (P.rungPoint label t x s) ∉ boundary 3 X ∧
      P.rungPoint label t x s ∉ (P.base.shrink P.collar).support :=
  ⟨fun h => hs.1.ne' (P.level_eq_zero hrim hrv hbd (Ioo_subset_Icc_self hs) h),
    P.base.bandChart_notMem_shrink P.collar ⟨hs.1.le, hs.2⟩⟩

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- It goes up one to one. -/
theorem injOn_rungPoint (label : G × Pos → F ⊕ NewSideLine c p) (t : F ⊕ NewSideLine c p)
    (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    InjOn (P.rungPoint label t x) (Icc 0 1) := fun s hs s' hs' e => by
  obtain ⟨n, -, -, h⟩ := (P.base.bandChart_eq_iff P.collar
    (z := ((1 - s) * P.lowEnd label t x + s * P.height x, s))
    (z' := ((1 - s') * P.lowEnd label t x + s' * P.height x, s')) hs hs').1 e
  exact h

/-- **Rungs do not cross.** -/
theorem rungPoint_inj {t t' : F ⊕ NewSideLine c p}
    {x x' : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) (h' : τ.rimTouch S hb hrim hrv hp hbd hX t' x')
    {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : P.rungPoint (τ.rimLabel S hb hrim hrv hp hbd hX) t x s =
      P.rungPoint (τ.rimLabel S hb hrim hrv hp hbd hX) t' x' s') : x = x' ∧ t = t' := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  obtain ⟨n, hn, hr, rfl⟩ : ∃ n : ℤ, (P.succ ^ n) (P.foot (coarse x)) = P.foot (coarse x') ∧
      (1 - s) * P.lowEnd lab t x + s * P.height x =
        (1 - s') * P.lowEnd lab t' x' + s' * P.height x' + n ∧ s = s' :=
    (P.base.bandChart_eq_iff P.collar
      (z := ((1 - s) * P.lowEnd lab t x + s * P.height x, s))
      (z' := ((1 - s') * P.lowEnd lab t' x' + s' * P.height x', s'))
      (Ioo_subset_Icc_self hs) hs').1 e
  have hlo : 0 < 1 - s := sub_pos.2 hs.2
  rcases lt_trichotomy (P.height x) (P.height x' + n) with hlt | heq | hgt
  · have := mul_le_mul_of_nonneg_left (P.lowEnd_mono hrim hrv hbd hX h h' hn hlt) hlo.le
    have := mul_lt_mul_of_pos_left hlt hs.1
    nlinarith
  · obtain ⟨rfl, rfl⟩ := P.eq_of_height_eq hn heq
    refine ⟨rfl, by_contra fun hne => ?_⟩
    have he : P.lowEnd lab t x = P.lowEnd lab t' x := by
      simp only [Int.cast_zero, add_zero] at hr
      exact mul_left_cancel₀ hlo.ne' (by linarith)
    exact (disjoint_labelPlace hne hp).notMem_of_mem_left
      (P.lowEnd_mem_labelPlace hrim hrv hbd hX h)
      (he ▸ P.lowEnd_mem_labelPlace hrim hrv hbd hX h')
  · have hn' : (P.succ ^ (-n)) (P.foot (coarse x')) = P.foot (coarse x) := by
      rw [← hn, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    have := mul_le_mul_of_nonneg_left (P.lowEnd_mono hrim hrv hbd hX h' h hn'
      (by push_cast; linarith)) hlo.le
    have := mul_lt_mul_of_pos_left hgt hs.1
    push_cast at *
    nlinarith

/-- Neighbours on the surface, one of them a face. -/
def SurfaceAdj : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face →
    (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face → Prop
  | .inl _, .inl _ => False
  | .inl t, .inr q => Touches (liftedRegion τ S hb).faceBoundary
      (doublePerm (liftedRegion τ S hb).fineRegion.next)
      ((liftedRegion τ S hb).faceLabel (τ.rimLabel S hb hrim hrv hp hbd hX)) q t
  | .inr q, .inl t => Touches (liftedRegion τ S hb).faceBoundary
      (doublePerm (liftedRegion τ S hb).fineRegion.next)
      ((liftedRegion τ S hb).faceLabel (τ.rimLabel S hb hrim hrv hp hbd hX)) q t
  | .inr q, .inr q' => (liftedRegion τ S hb).fineRegion.graph.Adj q q'

variable {hrim hrv hbd hX}

theorem SurfaceAdj.symm {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : SurfaceAdj (hp := hp) hrim hrv hbd hX a a') :
    SurfaceAdj (hp := hp) hrim hrv hbd hX a' a := by
  rcases a with t | q <;> rcases a' with t' | q'
  exacts [h, h, h, SimpleGraph.Adj.symm h]

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- A link has no direction. -/
theorem linkAt_comm (label : G × Pos → F ⊕ NewSideLine c p)
    (a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face) :
    P.linkAt label a a' = P.linkAt label a' a := by
  rcases a with t | q <;> rcases a' with t' | q'
  exacts [rfl, rfl, rfl, iUnion_congr_Prop (SimpleGraph.adj_comm _ q q') fun _ =>
    congrArg P.drawing.cell (Finset.pair_comm q q')]

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- The link of a label and a face is one rung. -/
theorem linkAt_rim (label : G × Pos → F ⊕ NewSideLine c p) (t : F ⊕ NewSideLine c p)
    (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.linkAt label (.inl t) (.inr ((liftedRegion τ S hb).faceBoundary x)) = P.rung label t x := by
  refine Subset.antisymm (iUnion₂_subset fun x' (e : _ = _) => ?_)
    (subset_biUnion_of_mem (u := fun x => P.rung label t x) rfl)
  rw [fineBoundary_injective (liftedRegion τ S hb).fineRegion.isBoundary e]

/-- The arc of a pair of neighbours, from the first. -/
theorem exists_arc_of_adj {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : SurfaceAdj (hp := hp) hrim hrv hbd hX a a') :
    ∃ f : ℝ → W, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
      f '' Icc 0 1 = P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' ∧
      f 0 ∈ P.basePlace a ∧ f 1 ∈ P.basePlace a' ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, p (f s) ∉ boundary 3 X ∧
        ∀ q, f s ≠ P.drawing.point q := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  have rev : ∀ {f : ℝ → W} {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face},
      (ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f '' Icc 0 1 = P.linkAt lab a a' ∧
        f 0 ∈ P.basePlace a ∧ f 1 ∈ P.basePlace a' ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, p (f s) ∉ boundary 3 X ∧ ∀ q, f s ≠ P.drawing.point q) →
      ∃ g : ℝ → W, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
        g '' Icc 0 1 = P.linkAt lab a' a ∧ g 0 ∈ P.basePlace a' ∧ g 1 ∈ P.basePlace a ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, p (g s) ∉ boundary 3 X ∧ ∀ q, g s ≠ P.drawing.point q := by
    rintro f a a' ⟨hc, hi, he, h₀, h₁, hin⟩
    have hmap : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    refine ⟨f ∘ fun s => 1 - s, hc.comp (Continuous.continuousOn (by fun_prop)) hmap,
      hi.comp (fun _ _ _ _ e => sub_right_injective e) hmap, ?_, by simpa using h₁,
      by simpa using h₀, fun s hs => hin _ ⟨sub_pos.2 hs.2, sub_lt_self _ hs.1⟩⟩
    rw [image_comp, image_const_sub_Icc, sub_zero, sub_self, he, P.linkAt_comm]
  have rungCase : ∀ t q, SurfaceAdj (hp := hp) hrim hrv hbd hX (.inl t) (.inr q) →
      ∃ f : ℝ → W, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
        f '' Icc 0 1 = P.linkAt lab (.inl t) (.inr q) ∧ f 0 ∈ P.basePlace (.inl t) ∧
        f 1 ∈ P.basePlace (.inr q) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, p (f s) ∉ boundary 3 X ∧ ∀ q, f s ≠ P.drawing.point q := by
    rintro t _ ⟨z, rfl, hz⟩
    refine ⟨P.rungPoint lab t (doublePerm _ z), P.continuousOn_rungPoint lab t _,
      P.injOn_rungPoint lab t _, ?_, P.rungPoint_zero_mem hrim hrv hbd hX ⟨z, rfl, hz⟩,
      P.rungPoint_one lab t _, fun s hs => ⟨(P.rungPoint_off hrim hrv hbd hs).1, fun q e => ?_⟩⟩
    · rw [P.linkAt_rim, P.rung_eq]
    · have := (P.rungPoint_off hrim hrv hbd (label := lab) (t := t)
        (x := doublePerm (liftedRegion τ S hb).fineRegion.next z) hs).2
      rw [e] at this
      exact this (P.cell_subset_shrink (.inr (Finset.card_singleton q))
        (P.point_mem_cell q (Finset.mem_singleton_self q)))
  rcases a with t | q <;> rcases a' with t' | q'
  · exact absurd h id
  · exact rungCase t q' h
  · obtain ⟨f, hf⟩ := rungCase t' q h
    exact rev hf
  · have hqq : q ≠ q' := SimpleGraph.Adj.ne h
    have hs2 : ({q, q'} : Finset (liftedRegion τ S hb).Face) ∈
        simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := .inl (pair_mem_cliques h)
    let w : ℝ → (liftedRegion τ S hb).Face → ℝ := fun s =>
      (1 - s) • Pi.single q 1 + s • Pi.single q' 1
    have hwq : ∀ s, w s q = 1 - s ∧ w s q' = s := fun s => by
      simp [w, hqq, hqq.symm]
    have hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ weights ({q, q'} : Finset _) := fun s hs =>
      convex_weights _ (single_mem_weights (by simp)) (single_mem_weights (by simp))
        (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    refine ⟨P.drawing.map ∘ w,
      (P.drawing.continuousOn _ hs2).comp (Continuous.continuousOn (by fun_prop)) hw,
      fun s hs s' hs' e => ?_, ?_, congrArg P.drawing.map (by simp [w]),
      congrArg P.drawing.map (by simp [w]), fun s hs => ⟨?_, fun q'' e => ?_⟩⟩
    · have := congrFun (P.drawing.injOn (weights_subset_body hs2 (hw s hs))
        (weights_subset_body hs2 (hw s' hs')) e) q'
      rwa [(hwq s).2, (hwq s').2] at this
    · refine Subset.antisymm (image_subset_iff.2 fun s hs =>
        mem_iUnion.2 ⟨h, mem_image_of_mem _ (hw s hs)⟩) fun z hz => ?_
      obtain ⟨_, v, hv, rfl⟩ := mem_iUnion.1 hz
      have hsum := hv.2.2
      rw [Finset.sum_pair hqq] at hsum
      refine ⟨v q', ⟨hv.1 _, by linarith [hv.1 q]⟩, congrArg P.drawing.map (funext fun r => ?_)⟩
      rcases eq_or_ne r q with rfl | h₁
      · rw [(hwq _).1]
        linarith
      rcases eq_or_ne r q' with rfl | h₂
      · exact (hwq _).2
      · simp [w, h₁, h₂, hv.2.1 r (by simp [h₁, h₂])]
    · exact P.shrink_notMem_boundary hrim hrv hbd
        (P.cell_subset_shrink hs2 (mem_image_of_mem _ (hw s (Ioo_subset_Icc_self hs))))
    · have e' := P.drawing.injOn (weights_subset_body hs2 (hw s (Ioo_subset_Icc_self hs)))
        (weights_subset_body (.inr (Finset.card_singleton q''))
          (single_mem_weights (Finset.mem_singleton_self q''))) e
      have h1 := congrFun e' q
      have h2 := congrFun e' q'
      rw [(hwq s).1] at h1
      rw [(hwq s).2] at h2
      rw [Pi.single_apply] at h1 h2
      have := hs.1
      have := hs.2
      split_ifs at h1 h2 <;> linarith

/-- **The link of neighbours is an arc from the one place to the other.** -/
theorem linkAt_arc {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : SurfaceAdj (hp := hp) hrim hrv hbd hX a a') :
    ∃ f : unitInterval → W, Continuous f ∧ Function.Injective f ∧
      range f = P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' ∧
      f ⁻¹' P.basePlace a = {0} ∧ f ⁻¹' P.basePlace a' = {1} := by
  obtain ⟨f, hc, hi, he, h₀, h₁, hin⟩ := P.exists_arc_of_adj h
  have hne : a ≠ a' := by
    rcases a with t | q <;> rcases a' with t' | q'
    exacts [absurd h id, Sum.inl_ne_inr, Sum.inr_ne_inl,
      fun e => (SimpleGraph.Adj.ne h) (Sum.inr_injective e)]
  have inner : ∀ s : unitInterval, ∀ d, f s ∈ P.basePlace d → s = 0 ∨ s = 1 := fun s d hd => by
    by_contra hs
    rw [not_or] at hs
    have hs' : (s : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne s.2.1 fun e => hs.1 (Subtype.ext e.symm),
      lt_of_le_of_ne s.2.2 fun e => hs.2 (Subtype.ext e)⟩
    rcases d with t | q
    · exact (hin _ hs').1 (c.labelPlace_subset_boundary st hbd t hd)
    · exact (hin _ hs').2 q hd
  refine ⟨fun s => f s, (continuousOn_iff_continuous_domRestrict.1 hc),
    fun s s' e => Subtype.ext (hi s.2 s'.2 e), ?_, ?_, ?_⟩
  · rw [← he, image_eq_range]
  · refine Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 h₀)
    refine (inner s _ hs).resolve_right fun e => ?_
    subst e
    exact (P.disjoint_basePlace hrim hrv hbd hne).notMem_of_mem_left hs h₁
  · refine Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 h₁)
    refine (inner s _ hs).resolve_left fun e => ?_
    subst e
    exact (P.disjoint_basePlace hrim hrv hbd hne).notMem_of_mem_left h₀ hs

/-- The inside of a link. -/
theorem inside_cases {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : SurfaceAdj (hp := hp) hrim hrv hbd hX a a') {z : W}
    (hz : z ∈ P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' \
      (P.basePlace a ∪ P.basePlace a')) :
    p z ∉ boundary 3 X ∧ (∀ q, z ≠ P.drawing.point q) ∧
      ((∃ t x, τ.rimTouch S hb hrim hrv hp hbd hX t x ∧
          s(a, a') = s(.inl t, .inr ((liftedRegion τ S hb).faceBoundary x)) ∧
          z ∈ P.rungPoint (τ.rimLabel S hb hrim hrv hp hbd hX) t x '' Ioo 0 1) ∨
        ∃ q q', (liftedRegion τ S hb).fineRegion.graph.Adj q q' ∧ s(a, a') = s(.inr q, .inr q') ∧
          z ∈ P.drawing.openCell {q, q'}) := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  obtain ⟨f, -, -, he, h₀, h₁, hin⟩ := P.exists_arc_of_adj h
  obtain ⟨s, hs, rfl⟩ := he.symm.subset hz.1
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 fun e => hz.2 (.inl (e ▸ h₀)),
    lt_of_le_of_ne hs.2 fun e => hz.2 (.inr (e ▸ h₁))⟩
  refine ⟨(hin s hs').1, (hin s hs').2, ?_⟩
  have rungCase : ∀ {t x}, τ.rimTouch S hb hrim hrv hp hbd hX t x →
      f s ∈ P.rung lab t x → f s ∈ P.rungPoint lab t x '' Ioo 0 1 := fun {t x} ht hmem => by
    rw [P.rung_eq] at hmem
    obtain ⟨r, hr, e⟩ := hmem
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun e0 => (hin s hs').1 ?_,
      lt_of_le_of_ne hr.2 fun e1 =>
        (hin s hs').2 ((liftedRegion τ S hb).faceBoundary x) ?_⟩, e⟩
    · rw [← e, ← e0]
      exact c.labelPlace_subset_boundary st hbd t (P.rungPoint_zero_mem hrim hrv hbd hX ht)
    · rw [← e, e1, P.rungPoint_one]
  rcases a with t | q <;> rcases a' with t' | q'
  · exact absurd h id
  · obtain ⟨w, rfl, hw⟩ := h
    exact .inl ⟨t, _, ⟨w, rfl, hw⟩, rfl,
      rungCase ⟨w, rfl, hw⟩ (P.linkAt_rim lab t _ ▸ hz.1)⟩
  · obtain ⟨w, rfl, hw⟩ := h
    exact .inl ⟨t', _, ⟨w, rfl, hw⟩, Sym2.eq_swap,
      rungCase ⟨w, rfl, hw⟩ (P.linkAt_rim lab t' _ ▸ P.linkAt_comm lab _ _ ▸ hz.1)⟩
  · refine .inr ⟨q, q', h, rfl, ?_⟩
    obtain ⟨r, hr, hzr⟩ :=
      P.drawing.exists_openCell (show f s ∈ P.drawing.cell {q, q'} from (mem_iUnion.1 hz.1).2)
    suffices r = {q, q'} by rwa [this] at hzr
    refine hr.antisymm ?_
    by_contra hlt
    obtain ⟨v, hv⟩ : r.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
      obtain ⟨y, hy, -⟩ := hzr
      simp [e, openWeights, weights] at hy
    have hr1 : r = {v} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hv) ?_).symm
      have h2 : r ⊂ {q, q'} := ⟨hr, hlt⟩
      have := Finset.card_lt_card h2
      rw [Finset.card_pair (SimpleGraph.Adj.ne h)] at this
      simp only [Finset.card_singleton]
      omega
    obtain ⟨y, hy, hyz⟩ := hr1 ▸ hzr
    have hy' : y = Pi.single v 1 := funext fun u => by
      rcases eq_or_ne u v with rfl | hu
      · simpa using hy.1.2.2
      · rw [Pi.single_eq_of_ne hu]
        exact hy.1.2.1 u (by simpa using hu)
    exact (hin s hs').2 v (hyz ▸ hy' ▸ rfl)

/-- **Inside, a link meets no place.** -/
theorem disjoint_inside_place {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : SurfaceAdj (hp := hp) hrim hrv hbd hX a a')
    (d : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face) :
    Disjoint (P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' \
      (P.basePlace a ∪ P.basePlace a')) (P.basePlace d) :=
  disjoint_left.2 fun z hz hd => by
    obtain ⟨h₁, h₂, -⟩ := P.inside_cases h hz
    rcases d with t | q
    exacts [h₁ (c.labelPlace_subset_boundary st hbd t hd), h₂ q hd]

/-- **Inside, a link meets no other link.** -/
theorem disjoint_inside {a a' d d' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : SurfaceAdj (hp := hp) hrim hrv hbd hX a a')
    (h' : SurfaceAdj (hp := hp) hrim hrv hbd hX d d') (hne : s(a, a') ≠ s(d, d')) :
    Disjoint (P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' \
        (P.basePlace a ∪ P.basePlace a'))
      (P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) d d' \
        (P.basePlace d ∪ P.basePlace d')) := by
  refine disjoint_left.2 fun z hz hz' => hne ?_
  obtain ⟨-, -, hA⟩ := P.inside_cases h hz
  obtain ⟨-, -, hB⟩ := P.inside_cases h' hz'
  have shrink : ∀ {q q'}, (liftedRegion τ S hb).fineRegion.graph.Adj q q' →
      P.drawing.openCell {q, q'} ⊆ (P.base.shrink P.collar).support := fun hq =>
    (P.drawing.openCell_subset _).trans (P.cell_subset_shrink (.inl (pair_mem_cliques hq)))
  rcases hA with ⟨t, x, ht, hat, s, hs, rfl⟩ | ⟨q, q', hq, hat, hzq⟩
  · rcases hB with ⟨t', x', ht', hdt, s', hs', e⟩ | ⟨q, q', hq, -, hzq⟩
    · obtain ⟨rfl, rfl⟩ :=
        P.rungPoint_inj hrim hrv hbd hX ht ht' hs (Ioo_subset_Icc_self hs') e.symm
      exact hat.trans hdt.symm
    · exact absurd (shrink hq hzq) (P.rungPoint_off hrim hrv hbd hs).2
  · rcases hB with ⟨t', x', -, -, s', hs', rfl⟩ | ⟨r, r', hr, hdt, hzr⟩
    · exact absurd (shrink hq hzq) (P.rungPoint_off hrim hrv hbd hs').2
    · have e : ({q, q'} : Finset (liftedRegion τ S hb).Face) = {r, r'} :=
        Finset.Subset.antisymm
          (P.drawing.subset_of_openCell_inter_cell (.inl (pair_mem_cliques hq))
            (.inl (pair_mem_cliques hr)) hzq (P.drawing.openCell_subset _ hzr))
          (P.drawing.subset_of_openCell_inter_cell (.inl (pair_mem_cliques hr))
            (.inl (pair_mem_cliques hq)) hzr (P.drawing.openCell_subset _ hzq))
      have hcoe := Finset.coe_inj.2 e
      rw [Finset.coe_pair, Finset.coe_pair] at hcoe
      rw [hat, hdt]
      rcases Set.pair_eq_pair_iff.1 hcoe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap]

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
