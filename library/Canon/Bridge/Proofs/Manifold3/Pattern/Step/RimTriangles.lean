/-
The triangles beside a link in the rim of a cut of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOpen
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimChart
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimLabels

/-!
# Triangles beside the rim

A region of a triangle avoids the lifted surface: a lifted arc of the rim in it would be a line,
which is not compact, or would end at two vertices in places of adjacent faces.  So the two cells
at two adjacent faces that cross one lifted surface are triangles, one on each side of it, and
their third faces do not cross it.

## Main results

* `Manifold3.Pattern.Stage.eq_of_isCellRegion`: a region belongs to one cell.
* `Manifold3.Pattern.Stage.region_triangle_disjoint`: regions of triangles avoid the surface.
* `Manifold3.Pattern.Stage.crossing_neighbours`: the triangles at a link in the rim.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Pointwise

/-- A connected set with a point outside a finite set lies in the closure of what is outside
it. -/
theorem IsPreconnected.subset_closure_diff_finite {α : Type*} [TopologicalSpace α] [T1Space α]
    {Z E : Set α} (hZ : IsPreconnected Z) (hE : E.Finite) (hne : (Z \ E).Nonempty) :
    Z ⊆ closure (Z \ E) := by
  intro y hy
  by_contra hcl
  obtain ⟨z, hz, hzE⟩ := hne
  obtain ⟨t, htZ, ⟨htR, htE⟩, hty⟩ := hZ ((closure (Z \ E))ᶜ ∩ (E \ {y})ᶜ) {y}ᶜ
    (isClosed_closure.isOpen_compl.inter hE.sdiff.isClosed.isOpen_compl)
    isClosed_singleton.isOpen_compl
    (fun w _ => (em (w = y)).imp
      (fun (e : w = y) => by rw [e]; exact ⟨hcl, fun h => h.2 rfl⟩) id)
    ⟨y, hy, hcl, fun h => h.2 rfl⟩
    ⟨z, hz, fun (e : z = y) => hcl (subset_closure (e ▸ ⟨hz, hzE⟩))⟩
  exact htR (subset_closure ⟨htZ, fun h => htE ⟨h, hty⟩⟩)

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G F : Type} [Group G]
  [MulAction G F] {D : SimpleGraph F} {m : Marking X}

namespace Stage

variable (st : Stage m p G D)

/-- A connected set off the web in the lifted boundary stays in a region it meets. -/
theorem subset_region_of_isPreconnected {c K : Set W} (hc : c ∈ regions p D st.place st.link)
    (hK : IsPreconnected K) (hKU : K ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ) {z : W}
    (hzK : z ∈ K) (hzc : z ∈ c) : K ⊆ c := by
  obtain ⟨w, -, rfl⟩ := hc
  rw [connectedComponentIn_eq hzc]
  exact hK.subset_connectedComponentIn hzK hKU

/-- A region belongs to one cell. -/
theorem eq_of_isCellRegion {s s' : Set F} {c : Set W} (hc : c ∈ regions p D st.place st.link)
    (hs : IsCellRegion D st.place st.link s c) (hs' : IsCellRegion D st.place st.link s' c) :
    s = s' :=
  Subset.antisymm
    (fun w hw => let ⟨_, hz, hzw⟩ := hs.meets_place w hw
      st.mem_of_mem_closure_region hc hs' hzw hz)
    (fun w hw => let ⟨_, hz, hzw⟩ := hs'.meets_place w hw
      st.mem_of_mem_closure_region hc hs hzw hz)

variable {X' : Type} [TopologicalSpace X'] {m' : Marking X'} (c : Cut m m')
  (hp : Canon.IsUniversalCover p) [T2Space X] (hX : IsTopologicalManifold 3 X)
  (harc : ∀ w ∈ p ⁻¹' (c.C.surface ∩ m.cusp),
    IsPreconnected (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w \ p ⁻¹' m.sides))
  (hline : ∀ l : NewSideLine c p, ¬ IsCompact l.1)

include hp hX harc hline

/-- **A region of a triangle avoids the lifted surface.** -/
theorem region_triangle_disjoint {a b d : F} (hab : D.Adj a b) (hbd : D.Adj b d) (hda : D.Adj d a)
    {R : Set W} (hR : R ∈ regions p D st.place st.link)
    (hs : IsCellRegion D st.place st.link {a, b, d} R) : Disjoint R (p ⁻¹' c.C.surface) := by
  refine disjoint_left.2 fun z hzR hzS => ?_
  have hU := st.subset_of_mem_regions hR hzR
  have hzpat : p z ∉ m.patterned := fun hpat => hU.2 <| by
    rcases st.trace_cover z ⟨c.rim_subset ⟨hzS, hU.1⟩, hpat⟩ with ⟨u, hu⟩ | ⟨u, v, h, -, hl⟩
    · exact .inl (mem_iUnion₂.2 ⟨u, mem_univ u, hu⟩)
    · exact .inr (by simp only [mem_iUnion]; exact ⟨u, mem_univ u, v, mem_univ v, h, hl⟩)
  have hzc : p z ∈ m.cusp := by_contra fun h => hzpat (subset_closure ⟨hU.1, h⟩)
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z with hZdef
  have hzZ : z ∈ Z := mem_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp)) ⟨hzS, hzc⟩
  have hZsub : Z ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) := connectedComponentIn_subset _ _
  have hZU : Z \ p ⁻¹' m.sides ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ := fun y hy =>
    ⟨c.cusp_subset (hZsub hy.1).2, fun hw => hy.2
      (c.rim_frontier ⟨hZsub hy.1, st.web_subset univ hw⟩)⟩
  have hzside : z ∉ p ⁻¹' m.sides := fun h => by
    obtain ⟨u, hu⟩ := st.exists_side z h
    exact hU.2 (.inl (mem_iUnion₂.2 ⟨u, mem_univ u, hu ▸ mem_connectedComponentIn h⟩))
  have hsub : Z \ p ⁻¹' m.sides ⊆ R :=
    st.subset_region_of_isPreconnected hR (harc z ⟨hzS, hzc⟩) hZU ⟨hzZ, hzside⟩ hzR
  rcases c.span W p hp z ⟨hzS, hzc⟩ with hd | ⟨a₁, b₁, hends, hne⟩
  · -- the arc is a whole line
    have hn : ∀ y ∈ Z, p y ∈ c.newSides := fun y hy =>
      c.mem_newSides_of_disjoint hp hX (hZsub hy) (connectedComponentIn_eq hy ▸ hd)
    refine hline ⟨connectedComponentIn (p ⁻¹' c.newSides) z, z, hn z hzZ, rfl⟩ ?_
    have heq : connectedComponentIn (p ⁻¹' c.newSides) z = Z :=
      Subset.antisymm (connectedComponentIn_mono z (preimage_mono fun _ h => h.1))
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzZ hn)
    show IsCompact (connectedComponentIn (p ⁻¹' c.newSides) z)
    rw [heq]
    refine hs.isCompact_closure.of_isClosed_subset ?_ fun y hy => subset_closure (hsub ⟨hy,
      fun h => disjoint_left.1 hd hy (Or.inl h)⟩)
    rw [hZdef, connectedComponentIn_eq_image (show z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) from hZsub hzZ)]
    exact ((c.C.isCompact.isClosed.inter c.isClosed_cusp).preimage
      hp.isCoveringMap.continuous).isClosedEmbedding_subtypeVal.isClosedMap _
        isClosed_connectedComponent
  · -- the arc ends at two vertices in places of faces of the triangle
    have := hp.simplyConnectedSpace
    have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
    have ha₁ := hends.ge (mem_insert a₁ {b₁})
    have hb₁ := hends.ge (mem_insert_of_mem a₁ (mem_singleton b₁))
    have hclosure : ∀ y ∈ Z, y ∈ closure R := fun y hy =>
      closure_mono (fun t ht => hsub ⟨ht.1, fun h => ht.2 ⟨ht.1, h⟩⟩)
        (isPreconnected_connectedComponentIn.subset_closure_diff_finite
          (hends ▸ Set.toFinite _ : (Z ∩ p ⁻¹' m.sides).Finite) ⟨z, hzZ, fun h => hzside h.2⟩ hy)
    have hside : ∀ y ∈ Z, p y ∈ m.sides → ∃ q ∈ ({a, b, d} : Set F),
        st.place q = connectedComponentIn (p ⁻¹' m.sides) y ∧
          ¬ Disjoint (st.place q) (p ⁻¹' m.vertices) := fun y hy hys => by
      obtain ⟨q, hq⟩ := st.exists_side y hys
      have hyq : y ∈ st.place q := hq ▸ mem_connectedComponentIn (F := p ⁻¹' m.sides) hys
      exact ⟨q, st.mem_of_mem_closure_region hR hs hyq (hclosure y hy), hq,
        not_disjoint_iff.2 ⟨y, hyq, st.sides_traces
          ⟨hys, c.rim_subset ⟨(hZsub hy).1, c.cusp_subset (hZsub hy).2⟩⟩⟩⟩
    obtain ⟨q, hq, hqa, hqv⟩ := hside a₁ ha₁.1 ha₁.2
    obtain ⟨q', hq', hqb, hqv'⟩ := hside b₁ hb₁.1 hb₁.2
    have hqq : q ≠ q' := fun e => hne (by rw [← hqa, e, hqb])
    have hadj : D.Adj q q' := by
      simp only [mem_insert_iff, mem_singleton_iff] at hq hq'
      rcases hq with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl
      exacts [absurd rfl hqq, hab, hda.symm, hab.symm, absurd rfl hqq, hbd, hda, hbd.symm,
        absurd rfl hqq]
    exact (st.adj_vertices q q' hadj).elim hqv hqv'

omit hp harc hline [T2Space X] in
/-- Two adjacent faces whose places reach the rim are in no square. -/
theorem not_isSquare_of_crossing {u v : F} {z z' : W} (hz : z ∈ st.place u)
    (hz' : z' ∈ st.place v) (hzS : p z ∈ c.C.surface) (hz'S : p z' ∈ c.C.surface) (w w' : F) :
    ¬ IsSquare D u v w w' := by
  have hbd : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  intro h
  have hzt : p z ∈ m.traces :=
    c.rim_subset ⟨hzS, closure_minimal sdiff_subset hbd (st.place_subset u hz)⟩
  have hzt' : p z' ∈ m.traces :=
    c.rim_subset ⟨hz'S, closure_minimal sdiff_subset hbd (st.place_subset v hz')⟩
  rcases st.square_cases u v w w' h with ⟨y, hy⟩ | ⟨y, ⟨-, hd⟩ | ⟨-, hd⟩⟩
  · exact (connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) y
      (hy u (.inl rfl) hz)).2 hzt
  · exact disjoint_left.1 hd (Or.inl hz') hzt'
  · exact disjoint_left.1 hd (Or.inl hz) hzt

variable [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] (w₀ : W)

omit harc hline [CompactSpace X] in
/-- Near an interior point of a link of a rim the web is the link, so the two halves of a chart
lie in two regions and any region there off the surface is one of them. -/
theorem exists_side_regions {u v : F} (h : D.Adj u v) {e : Canon.Piece (p w₀) c.C.surface}
    (hlink : st.link u v ⊆ hp.pieceSet w₀ e) {z : W}
    (hz : z ∈ st.link u v \ (st.place u ∪ st.place v)) :
    ∃ Hm Hp : Set W, IsPreconnected Hm ∧ IsPreconnected Hp ∧
      Hm ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ ∧
      Hp ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ ∧
      Hm ⊆ hp.pieceSet w₀ (c.C.minus e) ∧ Hp ⊆ hp.pieceSet w₀ (c.C.plus e) ∧
      ∀ R ⊆ p ⁻¹' boundary 3 X, Disjoint R (p ⁻¹' c.C.surface) → z ∈ closure R →
        (R ∩ Hm).Nonempty ∨ (R ∩ Hp).Nonempty := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have hbd : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  let z₀ : ↥(p ⁻¹' boundary 3 X) :=
    ⟨z, closure_minimal sdiff_subset hbd (st.link_subset u v h hz.1)⟩
  have hO : {y : ↥(p ⁻¹' boundary 3 X) |
      (y : W) ∈ web D st.place st.link univ ↔ (y : W) ∈ st.link u v} ∈ 𝓝 z₀ :=
    continuous_subtype_val.continuousAt.eventually
      (st.eventually_mem_web_iff hp c.isClosed_sides h hz)
  obtain ⟨φ, hzφ, hφO, hφ0, hφ⟩ := c.C.exists_rim_chart hp w₀
    (IsSplitting.exists_nhds_loops_null hX) (c.witness.1.isTopologicalManifold hX) z₀
    (e := e) (hlink hz.1) hO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hzφ)
  set B := Metric.ball (φ z₀) r
  let half : Set (EuclideanSpace ℝ (Fin 1) × ℝ) → Set W := fun A =>
    (fun q => (φ.symm q : W)) '' (B ∩ A)
  have hpre : ∀ {A}, Convex ℝ A → IsPreconnected (half A) := fun {A} hA =>
    ((convex_ball _ _).inter hA).isPreconnected.image _
      (continuous_subtype_val.comp_continuousOn
        (φ.continuousOn_symm.mono fun q hq => hball hq.1))
  have hoff : ∀ {A}, (∀ q ∈ A, (q : EuclideanSpace ℝ (Fin 1) × ℝ).2 ≠ 0) →
      half A ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ := by
    rintro A hA _ ⟨q, ⟨hqB, hqA⟩, rfl⟩
    have hq := φ.map_target (hball hqB)
    refine ⟨(φ.symm q).2, fun hw => hA q hqA ?_⟩
    rw [← φ.right_inv (hball hqB)]
    exact (hφ _ hq).1.1 (hlink ((hφO hq).1 hw)).1
  have hm : Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ | 0 < q.2} :=
    convex_halfSpace_gt (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).isLinear 0
  have hl : Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ | q.2 < 0} :=
    convex_halfSpace_lt (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).isLinear 0
  refine ⟨half {q | 0 < q.2}, half {q | q.2 < 0}, hpre hm, hpre hl, hoff fun q hq => ne_of_gt hq,
    hoff fun q hq => ne_of_lt hq, ?_, ?_, fun R hRb hRS hzR => ?_⟩
  · rintro _ ⟨q, ⟨hqB, hq⟩, rfl⟩
    exact (hφ _ (φ.map_target (hball hqB))).2.2.1 (by rwa [φ.right_inv (hball hqB)])
  · rintro _ ⟨q, ⟨hqB, hq⟩, rfl⟩
    exact (hφ _ (φ.map_target (hball hqB))).2.2.2 (by rwa [φ.right_inv (hball hqB)])
  have hN : φ.source ∩ φ ⁻¹' B ∈ 𝓝 z₀ :=
    inter_mem (φ.open_source.mem_nhds hzφ)
      ((φ.continuousAt hzφ).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨O, hO', hOsub⟩ := (mem_nhds_subtype _ z₀ _).1 hN
  obtain ⟨y, hyO, hyR⟩ := mem_closure_iff_nhds.1 hzR O hO'
  have hys : (⟨y, hRb hyR⟩ : ↥(p ⁻¹' boundary 3 X)) ∈ φ.source ∩ φ ⁻¹' B :=
    hOsub (show y ∈ O from hyO)
  have hy0 : (φ ⟨y, hRb hyR⟩).2 ≠ 0 := fun e0 =>
    disjoint_left.1 hRS hyR ((hφ _ hys.1).1.2 e0)
  have hback : (φ.symm (φ ⟨y, hRb hyR⟩) : W) = y := by rw [φ.left_inv hys.1]
  rcases hy0.lt_or_gt with h' | h'
  · exact .inr ⟨y, hyR, _, ⟨hys.2, h'⟩, hback⟩
  · exact .inl ⟨y, hyR, _, ⟨hys.2, h'⟩, hback⟩

omit harc hline [CompactSpace X] [LocallyCompactSpace W] in
/-- Of three pairwise adjacent faces crossing one lifted surface none is a side: the two links at
it would cover the rim there, and the arc in the cusps leaves it along the rim. -/
theorem exists_place_eq_singleton {e : Canon.Piece (p w₀) c.C.surface} {a b d : F}
    (hab : D.Adj a b) (had : D.Adj a d) (hbd' : D.Adj b d)
    (ha : (st.place a ∩ hp.pieceSet w₀ e).Nonempty) (hb : (st.place b ∩ hp.pieceSet w₀ e).Nonempty)
    (hd : (st.place d ∩ hp.pieceSet w₀ e).Nonempty) :
    ∃ z ∈ hp.pieceSet w₀ e, st.place a = {z} := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have hbd : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have hrim : ∀ {a b : F}, D.Adj a b → (st.place a ∩ hp.pieceSet w₀ e).Nonempty →
      (st.place b ∩ hp.pieceSet w₀ e).Nonempty → st.link a b ⊆ hp.pieceSet w₀ e :=
    fun h => st.link_subset_pieceSet st.sides_traces c hp hbd w₀ h
  rcases st.place_cases a with ⟨z, hz⟩ | ⟨z₁, hz₁, hside⟩
  · obtain ⟨z', hz', hze⟩ := ha
    rw [hz, mem_singleton_iff] at hz'
    exact ⟨z, hz' ▸ hze, hz⟩
  exfalso
  obtain ⟨z, hza, hze⟩ := ha
  have hsub : (st.place a ∩ hp.pieceSet w₀ e).Subsingleton := by
    rw [hside]
    exact c.C.subsingleton_inter_pieceSet hp w₀ c.sides_subset (c.once W p hp)
      (fun y hy => (c.span W p hp y hy).imp_left fun h =>
        h.mono_right (preimage_mono subset_union_left)) z₁ e
  have hzs : p z ∈ m.sides := connectedComponentIn_subset (p ⁻¹' m.sides) z₁ (hside ▸ hza)
  have hzC : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := ⟨hze.1, c.sides_subset hzs⟩
  -- the arcs to the other two faces
  have harc' : ∀ {q}, D.Adj a q → (st.place q ∩ hp.pieceSet w₀ e).Nonempty →
      ∃ f : ℝ → ↥(p ⁻¹' boundary 3 X), ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
        (f 0 : W) = z ∧ (∀ t ∈ Icc (0 : ℝ) 1, (f t : W) ∈ st.link a q) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, (f t : W) ∉ st.place a ∪ st.place q) ∧
        (f 1 : W) ∈ st.place q ∧ st.link a q ⊆ hp.pieceSet w₀ e := by
    intro q hq hqe
    obtain ⟨g, hg, hgi, hgr, hg0, hg1⟩ := st.link_arc a q hq
    have hl := hrim hq ⟨z, hza, hze⟩ hqe
    have hmem : ∀ t, g t ∈ st.link a q := fun t => hgr ▸ mem_range_self t
    have hb' : ∀ t, g t ∈ p ⁻¹' boundary 3 X := fun t =>
      closure_minimal sdiff_subset hbd (st.link_subset a q hq (hmem t))
    have h0 : g 0 = z := hsub ⟨(Set.ext_iff.1 hg0 0).2 rfl, hl (hmem 0)⟩ ⟨hza, hze⟩
    refine ⟨fun t => ⟨g (projIcc 0 1 zero_le_one t), hb' _⟩,
      (hg.comp continuous_projIcc).subtype_mk _ |>.continuousOn, fun s hs t ht hst => ?_, ?_,
      fun t _ => hmem _, fun t ht => ?_, ?_, hl⟩
    · have := hgi (congrArg Subtype.val hst)
      rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this
      exact congrArg Subtype.val this
    · show g (projIcc 0 1 zero_le_one 0) = z
      rw [projIcc_left]
      exact h0
    · show g (projIcc 0 1 zero_le_one t) ∉ _
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      exact fun hn => hn.elim
        (fun hn => ht.1.ne' (congrArg Subtype.val ((Set.ext_iff.1 hg0 _).1 hn)))
        fun hn => ht.2.ne (congrArg Subtype.val ((Set.ext_iff.1 hg1 _).1 hn))
    · show g (projIcc 0 1 zero_le_one 1) ∈ _
      rw [projIcc_right]
      exact (Set.ext_iff.1 hg1 _).2 rfl
  obtain ⟨f, hf, hfi, hf0, hfl, hfo, hf1, hfe⟩ := harc' hab hb
  obtain ⟨g, hg, hgi, hg0, hgl, hgo, hg1, hge⟩ := harc' had hd
  let z₀ : ↥(p ⁻¹' boundary 3 X) :=
    ⟨z, closure_minimal sdiff_subset hbd (st.place_subset a hza)⟩
  have hdis : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, f s ≠ g t := by
    intro s hs t ht heq
    have heq' : (f s : W) = g t := congrArg Subtype.val heq
    rcases hs.2.lt_or_eq with hs1 | rfl
    · rcases ht.2.lt_or_eq with ht1 | rfl
      · refine disjoint_left.1 (st.disjoint_link a b a d hab had ?_)
          ⟨hfl s ⟨hs.1.le, hs.2⟩, hfo s ⟨hs.1, hs1⟩⟩
          (heq' ▸ ⟨hgl t ⟨ht.1.le, ht.2⟩, hgo t ⟨ht.1, ht1⟩⟩)
        exact fun e' => hbd'.ne (Sym2.congr_right.1 e')
      · exact disjoint_left.1 (st.disjoint_link_place a b d hab)
          ⟨hfl s ⟨hs.1.le, hs.2⟩, hfo s ⟨hs.1, hs1⟩⟩ (heq' ▸ hg1)
    · rcases ht.2.lt_or_eq with ht1 | rfl
      · exact disjoint_left.1 (st.disjoint_link_place a d b had)
          ⟨hgl t ⟨ht.1.le, ht.2⟩, hgo t ⟨ht.1, ht1⟩⟩ (heq' ▸ hf1)
      · exact (st.disjoint_place b d hbd'.ne).notMem_of_mem_left hf1 (heq' ▸ hg1)
  have hnhd := c.C.union_arcs_mem_nhdsWithin_rim hp w₀ hloc
    (c.witness.1.isTopologicalManifold hX) z₀ (e := e) hze hf hg hfi hgi (Subtype.ext hf0)
    (Subtype.ext hg0) (fun t ht => (hfe (hfl t ht)).1) (fun t ht => (hge (hgl t ht)).1) hdis
  obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnhd
  obtain ⟨O, hO, hOsub⟩ := (mem_nhds_subtype _ z₀ _).1 hN
  -- another point of the arc in the cusps near the side
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z
  obtain ⟨z', hz', hzz'⟩ : ∃ z' ∈ Z, z' ≠ z := by
    rcases c.span W p hp z hzC with hdd | ⟨a₁, b₁, hab₁, hne⟩
    · exact absurd (Or.inl hzs) (disjoint_left.1 hdd (mem_connectedComponentIn hzC))
    by_cases ha₁ : a₁ = z
    · exact ⟨b₁, (hab₁.ge (mem_insert_of_mem a₁ (mem_singleton b₁))).1,
        fun e' => hne (by rw [ha₁, e'])⟩
    · exact ⟨a₁, (hab₁.ge (mem_insert a₁ {b₁})).1, ha₁⟩
  have hEcl : IsClosed ({z', (f 1 : W), (g 1 : W)} : Set W) := (Set.toFinite _).isClosed
  have hzE : z ∉ ({z', (f 1 : W), (g 1 : W)} : Set W) := by
    rintro (h | h | h)
    · exact hzz' h.symm
    · exact (st.disjoint_place a b hab.ne).notMem_of_mem_left hza (h ▸ hf1)
    · exact (st.disjoint_place a d had.ne).notMem_of_mem_left hza
        ((mem_singleton_iff.1 h) ▸ hg1)
  obtain ⟨y, hyZ, ⟨hyO, hyE⟩, hyz⟩ := isPreconnected_connectedComponentIn
    (interior O ∩ ({z', (f 1 : W), (g 1 : W)} : Set W)ᶜ) {z}ᶜ
    (isOpen_interior.inter hEcl.isOpen_compl) isClosed_singleton.isOpen_compl
    (fun y _ => (em (y = z)).imp
      (fun (e' : y = z) => e' ▸ ⟨mem_interior_iff_mem_nhds.2 hO, hzE⟩) id)
    ⟨z, mem_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp)) hzC,
      mem_interior_iff_mem_nhds.2 hO, hzE⟩ ⟨z', hz', hzz'⟩
  have hyC := connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z hyZ
  have hin : ∀ {q}, D.Adj a q → ∀ {k : ℝ → ↥(p ⁻¹' boundary 3 X)}, (k 0 : W) = z →
      (∀ t ∈ Icc (0 : ℝ) 1, (k t : W) ∈ st.link a q) →
      (∀ t ∈ Ioo (0 : ℝ) 1, (k t : W) ∉ st.place a ∪ st.place q) →
      (k 1 : W) ∈ ({z', (f 1 : W), (g 1 : W)} : Set W) → ∀ t ∈ Icc (0 : ℝ) 1,
      (k t : W) ≠ y := by
    intro q hq k hk0 hkl hko hk1 t ht hty
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hyz (hty.symm.trans hk0)
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact hyE (hty ▸ hk1)
    have hys : p y ∈ m.sides :=
      c.rim_frontier ⟨hyC, st.link_subset a q hq (hty ▸ hkl t ht)⟩
    obtain ⟨q', hq'⟩ := st.exists_side y hys
    have hyL : y ∈ st.link a q \ (st.place a ∪ st.place q) := by
      rw [← hty]
      exact ⟨hkl t ht, hko t ⟨ht0, ht1⟩⟩
    exact disjoint_left.1 (st.disjoint_link_place a q q' hq) hyL
      (hq' ▸ mem_connectedComponentIn (F := p ⁻¹' m.sides) hys)
  rcases hNsub ⟨hOsub (show (⟨y, c.cusp_subset hyC.2⟩ : ↥(p ⁻¹' boundary 3 X)).1 ∈ O from
      interior_subset hyO), hyC.1⟩ with ⟨t, ht, hty⟩ | ⟨t, ht, hty⟩
  · exact hin hab hf0 hfl hfo (by simp) t ht (congrArg Subtype.val hty)
  · exact hin had hg0 hgl hgo (by simp) t ht (congrArg Subtype.val hty)

include c in
omit harc hline [CompactSpace X] in
/-- A region whose frontier is in the traces has no patterned point: the faces that a part of the
pattern off the traces spares would have their places in it. -/
theorem notMem_patterned_of_frontier {R : Set W} (hR : R ∈ regions p D st.place st.link)
    (hfront : closure R \ R ⊆ p ⁻¹' m.traces) {y : W} (hy : y ∈ R) : p y ∉ m.patterned := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have hbd : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  intro hpy
  have hyU := st.subset_of_mem_regions hR hy
  by_cases hyt : p y ∈ m.traces
  · refine hyU.2 ?_
    rcases st.trace_cover y ⟨hyt, hpy⟩ with ⟨q, hq⟩ | ⟨q, q', h, -, hl⟩
    · exact .inl (mem_iUnion₂.2 ⟨q, mem_univ q, hq⟩)
    · exact .inr (by simp only [mem_iUnion]; exact ⟨q, mem_univ q, q', mem_univ q', h, hl⟩)
  obtain ⟨a₁, _, _, _, -, hsp⟩ := st.spare y ⟨hpy, hyt⟩
  set Y := connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) y
  have hYsub : Y ⊆ p ⁻¹' (m.patterned \ m.traces) := connectedComponentIn_subset _ _
  have hcl : ∀ t ∈ Y, t ∈ closure R → t ∈ R := fun t ht htc =>
    by_contra fun htR => (hYsub ht).2 (hfront ⟨htc, htR⟩)
  choose N hN hNR using fun t : R => st.regions_nhds hp c.isClosed_sides hX hR t.2
  let U := (⋃ t : R, interior (N t)) ∩ (web D st.place st.link univ)ᶜ
  have hUR : ∀ t ∈ Y, t ∈ U → t ∈ R := fun t ht ⟨hn, hw'⟩ => by
    obtain ⟨t', ht'⟩ := mem_iUnion.1 hn
    exact hNR t' ⟨interior_subset ht', closure_minimal sdiff_subset hbd (hYsub ht).1, hw'⟩
  have hYR : Y ⊆ R := by
    intro t ht
    by_contra htR
    obtain ⟨t', ht', hU', hcl'⟩ := isPreconnected_connectedComponentIn U (closure R)ᶜ
      ((isOpen_iUnion fun _ => isOpen_interior).inter
        (st.isClosed_web hp c.isClosed_sides).isOpen_compl)
      isClosed_closure.isOpen_compl
      (fun t' ht' => (em (t' ∈ closure R)).imp
        (fun h => ⟨mem_iUnion.2
            ⟨⟨t', hcl t' ht' h⟩, mem_interior_iff_mem_nhds.2 (hN ⟨t', hcl t' ht' h⟩)⟩,
          (st.subset_of_mem_regions hR (hcl t' ht' h)).2⟩) id)
      ⟨y, mem_connectedComponentIn (F := p ⁻¹' (m.patterned \ m.traces)) ⟨hpy, hyt⟩,
        mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hN ⟨y, hy⟩)⟩, hyU.2⟩
      ⟨t, ht, fun h => htR (hcl t ht h)⟩
    exact hcl' (subset_closure (hUR t' ht' hU'))
  obtain ⟨za, hza⟩ := st.place_nonempty a₁
  exact (st.subset_of_mem_regions hR (hYR (hsp a₁ (.inl rfl) hza))).2
    (.inl (mem_iUnion₂.2 ⟨a₁, mem_univ a₁, hza⟩))

omit harc hline [CompactSpace X] in
/-- **No three pairwise adjacent faces cross one lifted surface.** -/
theorem not_three_crossing {e : Canon.Piece (p w₀) c.C.surface} {u v w : F} (huv : D.Adj u v)
    (hvw : D.Adj v w) (hwu : D.Adj w u) (hu : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
    (hv : (st.place v ∩ hp.pieceSet w₀ e).Nonempty) :
    ¬ (st.place w ∩ hp.pieceSet w₀ e).Nonempty := by
  intro hw
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hbd : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hrim : ∀ {a b : F}, D.Adj a b → (st.place a ∩ hp.pieceSet w₀ e).Nonempty →
      (st.place b ∩ hp.pieceSet w₀ e).Nonempty → st.link a b ⊆ hp.pieceSet w₀ e :=
    fun h => st.link_subset_pieceSet st.sides_traces c hp hbd w₀ h
  obtain ⟨zu, hzu, hu'⟩ := st.exists_place_eq_singleton c hp hX w₀ huv hwu.symm hvw hu hv hw
  obtain ⟨zv, hzv, hv'⟩ := st.exists_place_eq_singleton c hp hX w₀ hvw huv.symm hwu hv hw hu
  obtain ⟨zw, hzw, hw'⟩ := st.exists_place_eq_singleton c hp hX w₀ hwu hvw.symm huv hw hu hv
  set s : Set F := {u, v, w}
  have hweb : web D st.place st.link s ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) := by
    intro y hy
    refine ⟨?_, closure_minimal sdiff_subset hbd (st.web_subset s hy)⟩
    have hsingle : ∀ q ∈ s, ∃ zq ∈ hp.pieceSet w₀ e, st.place q = {zq} := by
      rintro q (rfl | rfl | rfl)
      exacts [⟨zu, hzu, hu'⟩, ⟨zv, hzv, hv'⟩, ⟨zw, hzw, hw'⟩]
    rcases hy with hy | hy
    · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      obtain ⟨zq, hzq, hq'⟩ := hsingle q hq
      rw [hq', mem_singleton_iff] at hyq
      exact hyq ▸ hzq.1
    · simp only [mem_iUnion] at hy
      obtain ⟨q, hq, q', hq', h, hl⟩ := hy
      obtain ⟨zq, hzq, eq⟩ := hsingle q hq
      obtain ⟨zq', hzq', eq'⟩ := hsingle q' hq'
      exact (hrim h ⟨zq, eq ▸ rfl, hzq⟩ ⟨zq', eq' ▸ rfl, hzq'⟩ hl).1
  obtain ⟨R, ⟨hR, hs⟩, -⟩ := st.cell_region s (.inl ⟨u, v, w, huv, hvw, hwu, rfl⟩)
  have hfront : closure R \ R ⊆ p ⁻¹' m.traces := fun y hy =>
    c.rim_subset (hweb (hs.frontier_subset hy))
  have hcusp : closure R ⊆ p ⁻¹' m.cusp :=
    closure_minimal (fun y hy => by_contra fun h =>
      st.notMem_patterned_of_frontier c hp hX hR hfront hy (subset_closure ⟨(st.subset_of_mem_regions hR hy).1, h⟩))
      (c.isClosed_cusp.preimage hp.isCoveringMap.continuous)
  obtain ⟨y, hy⟩ := st.link_diff_nonempty huv
  have hys : p y ∈ m.sides := c.rim_frontier
    ⟨⟨(hrim huv hu hv hy.1).1, hcusp (hs.link_subset u (.inl rfl) v (.inr (.inl rfl)) huv hy.1)⟩,
      st.link_subset u v huv hy.1⟩
  obtain ⟨q, hq⟩ := st.exists_side y hys
  exact disjoint_left.1 (st.disjoint_link_place u v q huv) hy
    (hq ▸ mem_connectedComponentIn hys)

/-- **The triangles at a link in the rim**: two adjacent faces crossing one lifted surface are in
no square and have two common neighbours, one at each end of the edge and not at the other. -/
theorem crossing_neighbours {e : Canon.Piece (p w₀) c.C.surface} {u v : F} (huv : D.Adj u v)
    (hu : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
    (hv : (st.place v ∩ hp.pieceSet w₀ e).Nonempty) :
    letI := vertexAction c.C hp w₀ st.deck
    (∀ w w', ¬ IsSquare D u v w w') ∧ ∃ wm wp : F,
      {w | D.Adj u w ∧ D.Adj v w} = {wm, wp} ∧
      wm ∈ (st.skeleton c hp w₀ hX).S (c.C.minus e) ∧
      wm ∉ (st.skeleton c hp w₀ hX).S (c.C.plus e) ∧
      wp ∈ (st.skeleton c hp w₀ hX).S (c.C.plus e) ∧
      wp ∉ (st.skeleton c hp w₀ hX).S (c.C.minus e) := by
  let := vertexAction c.C hp w₀ st.deck
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hbd : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  obtain ⟨zu, hzu, hzue⟩ := hu
  obtain ⟨zv, hzv, hzve⟩ := hv
  have hsq := st.not_isSquare_of_crossing c hX hzu hzv hzue.1 hzve.1
  refine ⟨hsq, ?_⟩
  have hlink := st.link_subset_pieceSet st.sides_traces c hp hbd w₀ huv ⟨zu, hzu, hzue⟩
    ⟨zv, hzv, hzve⟩
  have h2 := st.isSurfacePattern.two_cells u v huv
  rw [show {e : F × F | IsSquare D u v e.1 e.2} = ∅ from
    eq_empty_iff_forall_notMem.2 fun e he => hsq e.1 e.2 he, encard_empty, add_zero,
    encard_eq_two] at h2
  obtain ⟨w₁, w₂, h12, hN⟩ := h2
  obtain ⟨hu₁, hv₁⟩ := hN.ge (mem_insert w₁ {w₂})
  obtain ⟨hu₂, hv₂⟩ := hN.ge (mem_insert_of_mem w₁ (mem_singleton w₂))
  obtain ⟨R₁, ⟨hR₁, hs₁⟩, -⟩ :=
    st.cell_region {u, v, w₁} (.inl ⟨u, v, w₁, huv, hv₁, hu₁.symm, rfl⟩)
  obtain ⟨R₂, ⟨hR₂, hs₂⟩, -⟩ :=
    st.cell_region {u, v, w₂} (.inl ⟨u, v, w₂, huv, hv₂, hu₂.symm, rfl⟩)
  have hne : R₁ ≠ R₂ := fun he => by
    have := (st.eq_of_isCellRegion hR₁ hs₁ (he ▸ hs₂)).le
      (show w₁ ∈ ({u, v, w₁} : Set F) by simp)
    simp only [mem_insert_iff, mem_singleton_iff] at this
    exact this.elim hu₁.ne' fun h => h.elim hv₁.ne' h12
  obtain ⟨z, hz⟩ := st.link_diff_nonempty huv
  obtain ⟨Hm, Hp, hmC, hpC, hmU, hpU, hmS, hpS, hH⟩ :=
    st.exists_side_regions c hp hX w₀ huv hlink hz
  have key : ∀ {R : Set W} {w : F}, D.Adj u w → D.Adj v w →
      R ∈ regions p D st.place st.link → IsCellRegion D st.place st.link {u, v, w} R →
      (Hm.Nonempty ∧ Hm ⊆ R ∧ w ∈ (st.skeleton c hp w₀ hX).S (c.C.minus e)) ∨
        (Hp.Nonempty ∧ Hp ⊆ R ∧ w ∈ (st.skeleton c hp w₀ hX).S (c.C.plus e)) := by
    intro R w huw hvw hR hs
    have hd := st.region_triangle_disjoint c hp hX harc hline huv hvw huw.symm hR hs
    have hRpre : IsPreconnected R := by
      obtain ⟨w', -, rfl⟩ := id hR
      exact isPreconnected_connectedComponentIn
    have side : ∀ {H : Set W} {x}, IsPreconnected H →
        H ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ → H ⊆ hp.pieceSet w₀ x →
        (R ∩ H).Nonempty →
        H.Nonempty ∧ H ⊆ R ∧ w ∈ (st.skeleton c hp w₀ hX).S x := by
      rintro H x hH hHU hHx ⟨y, hyR, hyH⟩
      refine ⟨⟨y, hyH⟩, st.subset_region_of_isPreconnected hR hH hHU hyH hyR, ?_⟩
      obtain ⟨r, hr⟩ := c.C.exists_subset_pieceSet_compl hp w₀ hRpre hd hyR
      obtain rfl : r = x := (hr hyR).2.symm.trans (hHx hyH).2
      obtain ⟨q, hqR, hqw⟩ := hs.meets_place w (by simp)
      exact ⟨q, hqw, closure_minimal (fun t ht => .inl (hr ht)) (c.C.isClosed_region hp w₀ r) hqR⟩
    exact (hH R (fun t ht => (st.subset_of_mem_regions hR ht).1) hd
      (hs.link_subset u (by simp) v (by simp) huv hz.1)).imp (side hmC hmU hmS) (side hpC hpU hpS)
  have hnot : ∀ {w}, D.Adj u w → D.Adj v w → ¬ (w ∈ (st.skeleton c hp w₀ hX).S (c.C.minus e) ∧
      w ∈ (st.skeleton c hp w₀ hX).S (c.C.plus e)) := fun huw hvw hw =>
    st.not_three_crossing c hp hX w₀ huv hvw huw.symm ⟨zu, hzu, hzue⟩ ⟨zv, hzv, hzve⟩
      ((st.mem_skeleton_ends_iff c hp w₀ hX _ e).1 hw)
  have hsame : ∀ {H : Set W}, H.Nonempty → H ⊆ R₁ → H ⊆ R₂ → False := by
    rintro H ⟨y, hy⟩ h₁ h₂
    obtain ⟨w', -, rfl⟩ := id hR₁
    obtain ⟨w'', -, rfl⟩ := id hR₂
    exact hne ((connectedComponentIn_eq (h₁ hy)).trans (connectedComponentIn_eq (h₂ hy)).symm)
  rcases key hu₁ hv₁ hR₁ hs₁ with ⟨n₁, h₁, m₁⟩ | ⟨n₁, h₁, m₁⟩ <;>
    rcases key hu₂ hv₂ hR₂ hs₂ with ⟨-, h₂, m₂⟩ | ⟨-, h₂, m₂⟩
  · exact (hsame n₁ h₁ h₂).elim
  · exact ⟨w₁, w₂, hN, m₁, fun h => hnot hu₁ hv₁ ⟨m₁, h⟩, m₂, fun h => hnot hu₂ hv₂ ⟨h, m₂⟩⟩
  · exact ⟨w₂, w₁, hN.trans (pair_comm w₁ w₂), m₂, fun h => hnot hu₂ hv₂ ⟨m₂, h⟩, m₁,
      fun h => hnot hu₁ hv₁ ⟨h, m₁⟩⟩
  · exact (hsame n₁ h₁ h₂).elim

end Stage

end Manifold3.Pattern

end
