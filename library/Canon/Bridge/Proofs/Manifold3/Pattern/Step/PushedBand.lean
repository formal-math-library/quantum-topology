/-
The band of a pushed pattern and the traces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.FineTraces
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceBand

/-!
# The band and the traces

The pushed surface meets the lifted traces in the pushed lifted trace edges, and from a point of
the surface off the traces the band is crossed to the pushed surface without meeting a trace.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.mem_traceLifts_iff_of_openCell`: the cells on traces.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_joined_pushed`: **across the band**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.point_drawing_mem`: the surface of a face.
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

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp)

/-- The lifts of the traces on the surface: pushed trace edges and segments in the band. -/
def traceLifts : Set W :=
  P.base.pushMap P.collar '' (p ⁻¹' (Subtype.val '' (τ.e '' complexPart τ.T))) ∪
    ⋃ y ∈ {y : G × Pos | ∃ s ∈ τ.T, b y.2 ∈ s},
      P.base.bandChart P.collar (P.foot y) '' ((fun t : ℝ => (t * P.time y, t)) '' Icc 0 1)

theorem preimage_trace_subset_support :
    p ⁻¹' (Subtype.val '' (τ.e '' complexPart τ.T)) ⊆ P.base.support := by
  rw [P.support_base]
  rintro z ⟨w, -, hw⟩
  show p z ∈ c.C.surface
  rw [← hw]
  exact w.2

/-- They are all that lies over their image. -/
theorem mem_traceLifts_of_proj [LocallyPathConnectedSpace W] {z : W}
    (hz : p z ∈ p '' P.traceLifts) : z ∈ P.traceLifts := by
  obtain ⟨w, hw, hwz⟩ := hz
  have := hp.simplyConnectedSpace
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap hwz.symm
  obtain ⟨g, rfl⟩ := st.deck.surjective δ
  have hz' : z = st.deck g • w := hδ.symm
  rw [hz']
  rcases hw with ⟨u, hu, rfl⟩ | hw
  · refine .inl ⟨st.deck g • u, ?_, P.push_smul g u (P.support_base ▸
      P.preimage_trace_subset_support hu)⟩
    rw [mem_preimage, show p (st.deck g • u) = p u from (st.deck g).2 u]
    exact hu
  · obtain ⟨y, hy, _, ⟨t, ht, rfl⟩, rfl⟩ := mem_iUnion₂.1 hw
    refine .inr (mem_biUnion (x := (g * y.1, y.2)) hy ⟨_, mem_image_of_mem _ ht, ?_⟩)
    rw [P.foot_mul, P.time_mul, P.chart_act g _ _ ht]

/-- In the chart two equal points of one square are one point. -/
theorem eq_of_chart_eq {x x' : P.Corner} {r s r' s' : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : P.base.bandChart P.collar x (r, s) = P.base.bandChart P.collar x' (r', s')) :
    x = x' ∧ r = r' ∧ s = s' := by
  obtain ⟨n, hn, h₁, h₂⟩ := (P.base.bandChart_eq_iff P.collar hs hs').1 h
  dsimp only at h₁
  obtain rfl : n = 0 := by
    have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hr.2, hr'.1])
    have hn0 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hr.1, hr'.2])
    omega
  exact ⟨by simpa using hn, by simpa using h₁, h₂⟩

variable [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]

/-- **A square has finitely many positions.** -/
theorem finite_seats (x : P.Corner) : {y : G × Pos | P.foot y = x}.Finite := by
  have hK : IsCompact (P.base.bandChart P.collar x '' (Icc (0 : ℝ) 1 ×ˢ {0})) :=
    (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((P.base.continuousOn_bandChart P.collar x).mono
        (prod_mono (subset_univ _) (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)))
  refine ((S.locallyFinite_rimArc hb hp).finite_nonempty_inter_compact hK).subset ?_
  rintro y (rfl : P.foot y = x)
  exact ⟨_, S.rimPoint_mem_rimArc hb y, P.rimPoint_eq y ▸
    mem_image_of_mem _ ⟨Ico_subset_Icc_self (P.time_mem y), rfl⟩⟩

variable
  (hrim : {x : τ.K.stdRealization |
      ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} = complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space W]
include hrim hrv hbd

/-- **The pushed surface is off the boundary.** -/
theorem shrink_notMem_boundary {z : W} (hz : z ∈ (P.base.shrink P.collar).support) :
    p z ∉ boundary 3 X := by
  intro hbdz
  have hS : z ∈ p ⁻¹' c.C.surface := P.support_base ▸ (P.base.image_pushMap P.collar ▸
    (P.base.mapsTo_pushMap P.collar).image_subset) hz
  obtain ⟨y, r, -, rfl⟩ := P.exists_rimArc hrim hrv hbd ⟨hS, hbdz⟩
  exact P.base.bandChart_notMem_shrink P.collar ⟨le_rfl, zero_lt_one⟩ hz

omit [Fintype Pos] [T2Space X] [LocallyCompactSpace W] [T2Space W] hrim hbd in
/-- A lifted trace edge meets the rim only at positions. -/
theorem exists_position_of_trace_rim (hp : Canon.IsUniversalCover p) {z : W}
    (hz : p z ∈ Subtype.val '' (τ.e '' complexPart τ.T))
    (hbdz : p z ∈ boundary 3 X) :
    ∃ y : G × Pos, (∃ s ∈ τ.T, b y.2 ∈ s) ∧ S.rimPoint b y = z := by
  obtain ⟨_, ⟨w, ⟨s, hs, hws⟩, rfl⟩, hwz⟩ := hz
  obtain ⟨_, ⟨w', hw', rfl⟩, hw'z⟩ :=
    τ.rim_eq.symm.subset (⟨hwz ▸ (τ.e w).2, hbdz⟩ : p z ∈ c.C.surface ∩ boundary 3 X)
  obtain rfl : w' = w := τ.e.injective (Subtype.ext (hw'z.trans hwz.symm))
  have hR := hw'
  obtain ⟨r, hr, hwr⟩ := hw'
  -- only one vertex has weight
  have key : ∀ i, (w' : τ.Vertex → ℝ) i ≠ 0 → i ∈ s ∩ r := fun i hi => Finset.mem_inter.2
    ⟨AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hws hi,
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hwr hi⟩
  have hcard : (s ∩ r).card ≤ 1 := by
    by_contra hlt
    have h2s := (τ.mem_faces s (.inr hs)).2
    have h2r := (τ.mem_faces r (.inl hr)).2
    have h₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s) (s₂ := r))
      (by omega)
    have h₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s) (s₂ := r))
      (by omega)
    exact Set.disjoint_left.1 τ.disjoint hr ((h₁.symm.trans h₂) ▸ hs)
  obtain ⟨i, hi⟩ : ∃ i, (w' : τ.Vertex → ℝ) i ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hwr.1.2
    simp [h] at h1
  have hone : ∀ j, j ≠ i → (w' : τ.Vertex → ℝ) j = 0 := fun j hj => by_contra fun h =>
    hj (Finset.card_le_one.1 hcard j (key j h) i (key i hi))
  have hval : (w' : τ.Vertex → ℝ) i = 1 :=
    (Finset.sum_eq_single i (fun j _ hj => hone j hj) (by simp)).symm.trans hwr.1.2
  have hvert : w' = τ.K.vertex i := Subtype.ext (funext fun j => by
    simp only [AbstractSimplicialComplex.vertex]
    rcases eq_or_ne j i with rfl | hj
    · simp [hval]
    · simp [hone j hj, hj])
  obtain ⟨a, rfl⟩ := hrv i (hvert ▸ hR)
  obtain ⟨g, hg⟩ := S.exists_rimPoint_eq hp (hwz.symm.trans (by rw [hvert]))
  exact ⟨(g, a), ⟨s, hs, (Finset.mem_inter.1 (key _ hi)).1⟩, hg⟩

/-- **A point of the band off the segments is off the traces.** -/
theorem chart_notMem_traceLifts {x : P.Corner} {r s : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ioc (0 : ℝ) 1)
    (h : ∀ y : G × Pos, (∃ t ∈ τ.T, b y.2 ∈ t) → P.foot y = x → r ≠ s * P.time y) :
    P.base.bandChart P.collar x (r, s) ∉ P.traceLifts := by
  rintro (⟨u, hu, he⟩ | hg)
  · have hbase := P.preimage_trace_subset_support hu
    rcases hs.2.eq_or_lt with rfl | hlt
    · rw [← P.base.pushMap_bandChart P.collar x r] at he
      obtain rfl := P.base.injOn_pushMap P.collar hbase
        (P.base.band_subset_support P.collar
          (P.base.bandChart_mem_band P.collar x ⟨le_rfl, zero_le_one⟩)) he
      obtain ⟨y, hy, he'⟩ := exists_position_of_trace_rim hrv hp hu
        (P.bottom_mem_rim hrim hrv hbd x r).2
      rw [P.rimPoint_eq] at he'
      obtain ⟨hx, ht, -⟩ := P.eq_of_chart_eq (P.time_mem y) ⟨le_rfl, zero_le_one⟩ hr
        ⟨le_rfl, zero_le_one⟩ he'
      exact h y hy hx (by rw [one_mul, ht])
    · refine P.base.bandChart_notMem_shrink P.collar (x := x) (z := (r, s)) ⟨hs.1.le, hlt⟩ ?_
      rw [← he, ← P.base.image_pushMap P.collar]
      exact mem_image_of_mem _ hbase
  · obtain ⟨y, hy, _, ⟨t, ht, rfl⟩, he⟩ := mem_iUnion₂.1 hg
    have htt : t * P.time y ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg ht.1 (P.time_mem y).1,
      (mul_le_of_le_one_left (P.time_mem y).1 ht.2).trans_lt (P.time_mem y).2⟩
    obtain ⟨hx, h₁, rfl⟩ := P.eq_of_chart_eq htt ht hr ⟨hs.1.le, hs.2⟩ he
    exact h y hy hx h₁.symm

/-- **A connected set from a point of the surface off the traces to the pushed surface**, off the
traces and, but for the point, off the boundary. -/
theorem exists_joined_pushed {z : W} (hz : z ∈ p ⁻¹' c.C.surface) (hzΓ : z ∉ P.traceLifts) :
    ∃ J : Set W, IsPreconnected J ∧ z ∈ J ∧ J ⊆ p ⁻¹' c.C.surface ∧ Disjoint J P.traceLifts ∧
      (∀ j ∈ J, j ≠ z → p j ∉ boundary 3 X) ∧ (J ∩ (P.base.shrink P.collar).support).Nonempty := by
  rw [← P.support_base] at hz
  rcases P.base.support_subset_shrink_union_band P.collar hz with hs | hband
  · exact ⟨{z}, isPreconnected_singleton, rfl, singleton_subset_iff.2 (P.support_base.subset hz),
      disjoint_singleton_left.2 hzΓ, fun j hj hne => absurd hj hne, z, rfl, hs⟩
  obtain ⟨x, r, s, hr, hs, rfl⟩ : ∃ x r s, r ∈ Ico (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 ∧
      P.base.bandChart P.collar x (r, s) = z := by
    obtain ⟨x, ⟨r, s⟩, ⟨hr, hs⟩, rfl⟩ := mem_iUnion.1 hband |>.imp fun x hx => hx
    rcases hr.2.eq_or_lt with h | h
    · obtain rfl : r = 1 := h
      refine ⟨P.succ x, 0, s, ⟨le_rfl, zero_lt_one⟩, hs, ?_⟩
      have := P.base.bandChart_shift P.collar x 1 0 s
      simpa using this
    · exact ⟨x, r, s, ⟨hr.1, h⟩, hs, rfl⟩
  rcases hs.2.eq_or_lt with h | hs1
  · obtain rfl : s = 1 := h
    refine ⟨{_}, isPreconnected_singleton, rfl, singleton_subset_iff.2 (P.support_base.subset hz),
      disjoint_singleton_left.2 hzΓ, fun j hj hne => absurd hj hne, _, rfl, ?_⟩
    rw [← P.base.pushMap_bandChart P.collar x r, ← P.base.image_pushMap P.collar]
    exact mem_image_of_mem _ (P.base.band_subset_support P.collar
      (P.base.bandChart_mem_band P.collar x ⟨le_rfl, zero_le_one⟩))
  -- the times of the segments in the square
  set T : Set ℝ := P.time '' {y : G × Pos | (∃ t ∈ τ.T, b y.2 ∈ t) ∧ P.foot y = x}
  have hT : T.Finite := ((P.finite_seats x).subset fun _ h => h.2).image _
  have hoff : ∀ t ∈ T, r - s * t ≠ 0 := by
    rintro _ ⟨y, ⟨hy, rfl⟩, rfl⟩ h
    exact hzΓ (.inr (mem_biUnion (x := y) hy ⟨_, mem_image_of_mem _ hs,
      by rw [sub_eq_zero.1 h]⟩))
  obtain ⟨c₁, hc₁, hsame⟩ : ∃ c₁ ∈ Ico (0 : ℝ) 1, ∀ t ∈ T, 0 < (r - s * t) * (c₁ - t) := by
    rcases lt_or_ge r s with hrs | hrs
    · have h0 : 0 < s := hr.1.trans_lt hrs
      refine ⟨r / s, ⟨div_nonneg hr.1 h0.le, (div_lt_one h0).2 hrs⟩, fun t ht => ?_⟩
      rw [show r / s - t = (r - s * t) / s by field_simp, ← mul_div_assoc]
      exact div_pos (mul_self_pos.2 (hoff t ht)) h0
    · obtain ⟨M, hM1, hM⟩ : ∃ M ∈ Ico (0 : ℝ) 1, ∀ t ∈ T, t < M := by
        rcases T.eq_empty_or_nonempty with he | hne
        · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [he]⟩
        obtain ⟨t₀, ⟨y, -, rfl⟩, hmax⟩ := Set.exists_max_image T id hT hne
        refine ⟨(P.time y + 1) / 2, ⟨by linarith [(P.time_mem y).1], by linarith [(P.time_mem y).2]⟩,
          fun t ht => ?_⟩
        have := hmax t ht
        simp only [id] at this
        linarith [(P.time_mem y).2]
      refine ⟨M, hM1, fun t ht => mul_pos ?_ (sub_pos.2 (hM t ht))⟩
      obtain ⟨y, hy, rfl⟩ := ht
      have h := hoff _ ⟨y, hy, rfl⟩
      have h' : s * P.time y ≤ r := (mul_le_of_le_one_right hs.1 (P.time_mem y).2.le).trans hrs
      exact lt_of_le_of_ne (sub_nonneg.2 h') h.symm
  let f : ℝ → ℝ × ℝ := fun l => (r + l * (c₁ - r), s + l * (1 - s))
  have hf : ∀ l ∈ Icc (0 : ℝ) 1, (f l).1 ∈ Ico (0 : ℝ) 1 ∧ (f l).2 ∈ Icc (0 : ℝ) 1 :=
    fun l hl => ⟨⟨by nlinarith [hl.1, hl.2, hr.1, hc₁.1], by
      rcases le_total c₁ r with h | h
      · nlinarith [mul_nonneg hl.1 (sub_nonneg.2 h), hr.2]
      · nlinarith [mul_le_mul_of_nonneg_right hl.2 (sub_nonneg.2 h), hc₁.2]⟩,
      ⟨by nlinarith [hl.1, hs.1, hs.2], by nlinarith [hl.1, hl.2, hs.1, hs.2]⟩⟩
  have hsub : f '' Icc 0 1 ⊆ univ ×ˢ Icc (0 : ℝ) 1 := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨trivial, (hf l hl).2⟩
  have h0 : P.base.bandChart P.collar x (f 0) = P.base.bandChart P.collar x (r, s) := by simp [f]
  have habove : ∀ l ∈ Ioc (0 : ℝ) 1,
      P.base.bandChart P.collar x (f l) ∉ P.traceLifts ∧
        p (P.base.bandChart P.collar x (f l)) ∉ boundary 3 X := by
    intro l hl
    obtain ⟨h₁, h₂⟩ := hf l (Ioc_subset_Icc_self hl)
    have hpos : 0 < (f l).2 := by
      show 0 < s + l * (1 - s)
      nlinarith [hl.1, hs.1]
    refine ⟨P.chart_notMem_traceLifts hrim hrv hbd h₁ ⟨hpos, h₂.2⟩ fun y hy hfoot heq => ?_,
      fun h => hpos.ne' (P.level_eq_zero hrim hrv hbd h₂ h)⟩
    have ht : P.time y ∈ T := ⟨y, ⟨hy, hfoot⟩, rfl⟩
    have := hsame _ ht
    have heq' : r + l * (c₁ - r) = (s + l * (1 - s)) * P.time y := heq
    rcases lt_or_gt_of_ne (hoff _ ht) with hneg | hpos'
    · nlinarith [neg_of_mul_pos_right this hneg.le, hl.1, hl.2]
    · nlinarith [pos_of_mul_pos_right this hpos'.le, hl.1, hl.2]
  refine ⟨P.base.bandChart P.collar x '' (f '' Icc 0 1),
    (isPreconnected_Icc.image f (by fun_prop)).image _
      ((P.base.continuousOn_bandChart P.collar x).mono hsub),
    h0 ▸ mem_image_of_mem _ (mem_image_of_mem f ⟨le_rfl, zero_le_one⟩), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact P.support_base.subset (P.base.band_subset_support P.collar
      (P.base.bandChart_mem_band P.collar x (hsub hw).2))
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    rcases hl.1.eq_or_lt with rfl | h
    · rwa [h0]
    · exact (habove l ⟨h, hl.2⟩).1
  · rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ hne
    rcases hl.1.eq_or_lt with rfl | h
    · exact absurd h0 hne
    · exact (habove l ⟨h, hl.2⟩).2
  · refine ⟨_, mem_image_of_mem _ (mem_image_of_mem f ⟨zero_le_one, le_rfl⟩), ?_⟩
    rw [show f 1 = (c₁, 1) by simp [f], ← P.base.pushMap_bandChart P.collar x c₁,
      ← P.base.image_pushMap P.collar]
    exact mem_image_of_mem _ (P.base.band_subset_support P.collar
      (P.base.bandChart_mem_band P.collar x ⟨le_rfl, zero_le_one⟩))

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] hrim hrv hbd in
/-- **An open cell of the pushed pattern meets the traces only if all its vertices are on
them**, and then it is on them. -/
theorem mem_traceLifts_iff_of_openCell {s : Finset (liftedRegion τ S hb).Face}
    (hs : s ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph)) {z : W}
    (hz : z ∈ P.drawing.openCell s) :
    z ∈ P.traceLifts ↔
      (s : Set (liftedRegion τ S hb).Face) ⊆ (liftedRegion τ S hb).fineRegion.traceSet () := by
  obtain ⟨x, hx, rfl⟩ := hz
  set w := (fineDrawing τ S hb hp).map x
  have hw : w ∈ P.base.support := P.support_fineDrawing_subset_base
    ((fineDrawing τ S hb hp).cell_subset_support hs (mem_image_of_mem _ hx.1))
  rw [← fineDrawing_mem_trace_iff τ S hb hp hs (mem_image_of_mem _ hx)]
  refine ⟨?_, fun h => .inl (mem_image_of_mem _ h)⟩
  rintro (⟨u, hu, he⟩ | hg)
  · have e := P.base.injOn_pushMap P.collar (P.preimage_trace_subset_support hu) hw he
    rw [e] at hu
    exact hu
  · obtain ⟨y, ⟨r, hr, hyr⟩, _, ⟨t, ht, rfl⟩, he⟩ := mem_iUnion₂.1 hg
    have h1 : t = 1 := by
      by_contra h
      refine P.base.bandChart_notMem_shrink P.collar (x := P.foot y) (z := (t * P.time y, t))
        ⟨ht.1, lt_of_le_of_ne ht.2 h⟩ ?_
      rw [he, ← P.base.image_pushMap P.collar]
      exact mem_image_of_mem _ hw
    subst h1
    have hbot : P.base.bandChart P.collar (P.foot y) (1 * P.time y, 0) = w :=
      P.base.injOn_pushMap P.collar (P.base.band_subset_support P.collar
        (P.base.bandChart_mem_band P.collar _ ⟨le_rfl, zero_le_one⟩)) hw
        ((P.base.pushMap_bandChart P.collar _ _).trans he)
    rw [one_mul, ← P.rimPoint_eq] at hbot
    show p w ∈ _
    rw [← hbot]
    refine ⟨_, mem_image_of_mem _ ⟨r, hr, ?_⟩, ((st.deck y.1).2 _ |>.trans (S.proj_point _)).symm⟩
    convert (FinePattern.corner hyr).2 using 1
    simp only [AbstractSimplicialComplex.vertex, FinePattern.corner]
    congr 1; exact Subsingleton.elim _ _

omit [Fintype Pos] [T2Space X] [LocallyCompactSpace W] [T2Space W] hrim hrv hbd in
/-- **A point and its push lie on one lifted surface.** -/
theorem pushMap_mem_pieceSet (w₀ : W) {e : Canon.Piece (p w₀) c.C.surface} {z : W}
    (hz : z ∈ hp.pieceSet w₀ e) : P.base.pushMap P.collar z ∈ hp.pieceSet w₀ e := by
  obtain ⟨C, hCs, hC, hzC, hpC⟩ :=
    P.base.exists_isPreconnected_pushMap P.collar (P.support_base.symm.subset hz.1)
  exact c.C.subset_pieceSet_of_isPreconnected hp w₀ hC (hCs.trans P.support_base.subset)
    ⟨z, hzC, hz⟩ hpC

omit [Fintype Pos] [T2Space X] [LocallyCompactSpace W] hrim hrv hbd in
/-- **A face of the pushed pattern is on the lifted surface of its level.** -/
theorem point_drawing_mem (w₀ : W) (n : (liftedRegion τ S hb).Face) :
    ∃ e, P.drawing.point n ∈ hp.pieceSet w₀ e ∧
      (liftedRegion τ S hb).faceLevel (S.plane hp w₀) n = (c.C.minus e, c.C.plus e) := by
  let Q : Canon.Piece (p w₀) c.C.surfaceᶜ × Canon.Piece (p w₀) c.C.surfaceᶜ → Set W :=
    fun a => ⋃ e ∈ {e | (c.C.minus e, c.C.plus e) = a}, hp.pieceSet w₀ e
  have hsingle : ∀ {V' : Type} [DecidableEq V'] (v : V'),
      (Pi.single v 1 : V' → ℝ) ∈ weights ({v} : Finset V') := fun {V'} _ v =>
    FinePattern.single_mem_weights (Finset.mem_singleton_self v)
  have h₀ : ∀ t ∈ simplices (liftFaces (smallFaces τ.K) S.shift), ∀ a ∈ t,
      (S.drawing hp).cell t ⊆ Q (S.plane hp w₀ a) := fun t ht a ha => by
    refine (c.C.subset_pieceSet_of_isPreconnected hp w₀
      ((convex_weights t).isPreconnected.image _ ((S.drawing hp).continuousOn t ht)) ?_
      ⟨S.pointAt a, ?_, S.pointAt_mem a, rfl⟩).trans
        (subset_biUnion_of_mem (u := fun e => hp.pieceSet w₀ e) (x := S.piece hp w₀ a) rfl)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨σ, hσ⟩ := LiftedSurface.exists_isLift (S := S) ht
      show p (S.develop hp x) ∈ c.C.surface
      rw [hσ.proj_develop hp hx]
      exact Subtype.prop _
    · exact ⟨Pi.single a 1, FinePattern.single_mem_weights ha, S.drawing_point hp a⟩
  have h₃ := (S.drawing hp).subdivide.subdivide.cell_subdivide_subset
    ((S.drawing hp).subdivide.cell_subdivide_subset ((S.drawing hp).cell_subdivide_subset h₀))
    {n} (.inr (Finset.card_singleton n)) n (Finset.mem_singleton_self n)
  obtain ⟨e, he, hne⟩ := mem_iUnion₂.1 (h₃ (mem_image_of_mem _ (hsingle n)))
  exact ⟨e, P.pushMap_mem_pieceSet w₀ hne, he.symm⟩

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
