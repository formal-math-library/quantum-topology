import Canon.Bridge.Proofs.Manifold3.SideChart

/-!
# The manifold cut open along a surface

The space of sides of a subset `S` of a manifold `M`: the germs of the sides of the side charts.
Away from `S` it is `M` and over a point of `S` it has the two sides there.  With the topology of
filters it is the manifold cut open along `S`; when `S` has side charts and `M` is a compact
3-manifold it is a compact 3-manifold whose boundary is the part over `S` and over the boundary of
`M`, and these two parts are surfaces that meet in their common boundary.

## Main definitions

* `Manifold3.SideSpace S`: the space of sides.
* `Manifold3.SideSpace.proj`: the projection to the manifold.
-/

noncomputable section

open Set Filter Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The germs of the sides of the side charts of a subset. -/
abbrev SideSpace (S : Set M) : Type _ :=
  {F : Filter M // ∃ e y, IsSideChart S e ∧ y ∈ chartUpper e ∧ F = 𝓝[chartAbove e] y}

namespace SideSpace

variable {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} {F G : SideSpace S}

/-- The side of a chart at one of its points, as a point of the space of sides. -/
def side (he : IsSideChart S e) (y : M) (hy : y ∈ chartUpper e) : SideSpace S :=
  ⟨𝓝[chartAbove e] y, e, y, he, hy, rfl⟩

/-- The point of the manifold of a side. -/
def proj (F : SideSpace S) : M := F.2.choose_spec.choose

/-- Every side is the side of a chart at its point. -/
theorem exists_eq_side (F : SideSpace S) :
    ∃ e, ∃ he : IsSideChart S e, ∃ hy : proj F ∈ chartUpper e, F = side he (proj F) hy :=
  ⟨_, F.2.choose_spec.choose_spec.1, F.2.choose_spec.choose_spec.2.1,
    Subtype.ext F.2.choose_spec.choose_spec.2.2⟩

/-- A side is finer than the neighbourhoods of its point. -/
theorem le_nhds (F : SideSpace S) : F.1 ≤ 𝓝 (proj F) := by
  obtain ⟨e, he, hy, hF⟩ := exists_eq_side F
  exact (congrArg Subtype.val hF).le.trans nhdsWithin_le_nhds

/-- A side is a proper filter. -/
theorem neBot (F : SideSpace S) : F.1.NeBot := by
  obtain ⟨e, he, hy, hF⟩ := exists_eq_side F
  rw [show F.1 = 𝓝[chartAbove e] proj F from congrArg Subtype.val hF]
  exact neBot_nhdsWithin_above hy

variable [T2Space M]

/-- The point of a side is its only limit. -/
theorem proj_eq_of_le_nhds {y : M} (h : F.1 ≤ 𝓝 y) : proj F = y :=
  have := neBot F
  tendsto_nhds_unique (f := id) (l := F.1) (le_nhds F) h

/-- The point of the side of a chart. -/
@[simp] theorem proj_side (he : IsSideChart S e) {y : M} (hy : y ∈ chartUpper e) :
    proj (side he y hy) = y :=
  proj_eq_of_le_nhds nhdsWithin_le_nhds

omit [T2Space M] in
/-- A point of the manifold in the domain of a side chart is the point of one of its two sides,
and these are the only sides there. -/
theorem eq_side_or_flip (he : IsSideChart S e) (hF : proj F ∈ e.source) :
    (∃ hy, F = side he (proj F) hy) ∨ ∃ hy, F = side he.flip (proj F) hy := by
  obtain ⟨f, hf, hy, hFf⟩ := exists_eq_side F
  have hval : F.1 = 𝓝[chartAbove f] proj F := congrArg Subtype.val hFf
  by_cases hS : proj F ∈ S
  · have h0 := (he _ hF).1 hS
    rcases hf.nhdsWithin_above_eq_or he hS hy.1 hF with h | h
    · exact Or.inl ⟨⟨hF, h0.ge⟩, Subtype.ext (hval.trans h)⟩
    · exact Or.inr ⟨⟨hF, by simp [h0]⟩, Subtype.ext (hval.trans h)⟩
  · rw [hf.nhdsWithin_above_eq_nhds hy hS] at hval
    rcases mem_chartUpper_or_flip hF with h | h
    · exact Or.inl ⟨h, Subtype.ext (hval.trans (he.nhdsWithin_above_eq_nhds h hS).symm)⟩
    · exact Or.inr ⟨h, Subtype.ext (hval.trans (he.flip.nhdsWithin_above_eq_nhds h hS).symm)⟩

omit [T2Space M] in
/-- Off the surface a side is the whole neighbourhood filter of its point. -/
theorem eq_nhds_of_notMem (h : proj F ∉ S) : F.1 = 𝓝 (proj F) := by
  obtain ⟨e, he, hy, hF⟩ := exists_eq_side F
  exact (congrArg Subtype.val hF).trans (he.nhdsWithin_above_eq_nhds hy h)

omit [T2Space M] in
/-- Off the surface there is one side over each point. -/
theorem eq_of_proj_eq_of_notMem (h : proj F = proj G) (hS : proj F ∉ S) : F = G :=
  Subtype.ext (by rw [eq_nhds_of_notMem hS, eq_nhds_of_notMem (h ▸ hS), h])

omit [T2Space M] in
/-- The sets of sides that contain a given set are open. -/
theorem isOpen_setOf_mem (A : Set M) : IsOpen {F : SideSpace S | A ∈ F.1} := by
  have h : IsOpen (Iic (𝓟 A) : Set (Filter M)) := Filter.isOpen_Iic_principal
  convert h.preimage continuous_subtype_val using 1
  ext F
  exact le_principal_iff.symm

omit [T2Space M] in
/-- The projection is continuous. -/
theorem continuous_proj [RegularSpace M] : Continuous (proj : SideSpace S → M) := by
  refine continuous_iff_continuousAt.2 fun F => ?_
  refine (closed_nhds_basis (proj F)).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ => ?_
  have hmem : interior V ∈ F.1 := le_nhds F (interior_mem_nhds.2 hV)
  filter_upwards [(isOpen_setOf_mem (S := S) (interior V)).mem_nhds hmem] with G hG
  have := neBot G
  exact hVc.mem_of_tendsto (f := id) (le_nhds G) (mem_of_superset hG interior_subset)

omit [T2Space M] in
/-- Taking the germ of a fixed set at a point is continuous for the topology of filters. -/
theorem continuous_nhdsWithin (A : Set M) : Continuous fun y : M => 𝓝[A] y := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨s, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hs : s ∈ 𝓝[A] y := le_principal_iff.1 hy
  obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.1 hs
  exact mem_of_superset (hO.mem_nhds hyO) fun z hz =>
    le_principal_iff.2 (mem_nhdsWithin.2 ⟨O, hO, hz, hsub⟩)

omit [T2Space M] in
/-- The side of a chart, as a function of its point, is continuous. -/
theorem continuous_side (he : IsSideChart S e) :
    Continuous fun y : chartUpper e => side he y y.2 :=
  ((continuous_nhdsWithin _).comp continuous_subtype_val).subtype_mk _

/-- The sides that belong to a chart. -/
def ofChart (S : Set M) (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Set (SideSpace S) :=
  {F | chartAbove e ∈ F.1} ∩ proj ⁻¹' e.source

/-- The sides of a chart form an open set. -/
theorem isOpen_ofChart [RegularSpace M] : IsOpen (ofChart S e) :=
  (isOpen_setOf_mem _).inter (e.open_source.preimage continuous_proj)

/-- The side of a chart belongs to it. -/
theorem side_mem_ofChart (he : IsSideChart S e) {y : M} (hy : y ∈ chartUpper e) :
    side he y hy ∈ ofChart S e :=
  ⟨self_mem_nhdsWithin, by
    show proj (side he y hy) ∈ e.source
    rw [proj_side]
    exact hy.1⟩

omit [T2Space M] in
/-- A side that belongs to a chart is the side of that chart at its point. -/
theorem exists_eq_side_of_mem_ofChart (he : IsSideChart S e) (hF : F ∈ ofChart S e) :
    ∃ hy, F = side he (proj F) hy := by
  rcases eq_side_or_flip he hF.2 with h | ⟨hy, h⟩
  · exact h
  · have hne : (𝓝[chartAbove e] proj F).NeBot := by
      refine nhdsWithin_neBot.2 fun O hO => ?_
      have := neBot F
      exact Filter.nonempty_of_mem (inter_mem (le_nhds F hO) hF.1)
    have hy' : proj F ∈ chartUpper e := mem_chartUpper_of_neBot hF.2 hne
    by_cases hS : proj F ∈ S
    · have h1 : chartAbove e ∈ 𝓝[chartAbove (chartFlip e)] proj F :=
        (congrArg Subtype.val h).ge hF.1
      have := neBot_nhdsWithin_above hy
      obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
      exact absurd hx' (disjoint_left.1 disjoint_chartAbove_flip hx)
    · exact ⟨hy', Subtype.ext ((eq_nhds_of_notMem hS).trans
        (he.nhdsWithin_above_eq_nhds hy' hS).symm)⟩

/-- A side belongs to a chart or to the chart with the other side. -/
theorem mem_ofChart_or_flip (he : IsSideChart S e) (hF : proj F ∈ e.source) :
    F ∈ ofChart S e ∨ F ∈ ofChart S (chartFlip e) := by
  rcases eq_side_or_flip he hF with ⟨hy, h⟩ | ⟨hy, h⟩
  · exact Or.inl (h ▸ side_mem_ofChart he hy)
  · exact Or.inr (h ▸ side_mem_ofChart he.flip hy)

/-- Two sides over one point are equal when they belong to one chart. -/
theorem eq_of_mem_ofChart (he : IsSideChart S e) (hF : F ∈ ofChart S e) (hG : G ∈ ofChart S e)
    (h : proj F = proj G) : F = G := by
  obtain ⟨h1, hF'⟩ := exists_eq_side_of_mem_ofChart he hF
  obtain ⟨h2, hG'⟩ := exists_eq_side_of_mem_ofChart he hG
  rw [hF', hG']
  exact Subtype.ext (congrArg (fun y => 𝓝[chartAbove e] y) h)

omit [T2Space M] in
/-- No side over a point of the surface belongs to both a chart and the one with the other
side. -/
theorem disjoint_ofChart_flip : Disjoint (ofChart S e) (ofChart S (chartFlip e)) :=
  disjoint_left.2 fun F hF hF' => by
    have := neBot F
    obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (inter_mem hF.1 hF'.1)
    exact disjoint_left.1 disjoint_chartAbove_flip hx hx'

/-- The space of sides is Hausdorff. -/
theorem t2Space [RegularSpace M] : T2Space (SideSpace S) := by
  refine ⟨fun F G hne => ?_⟩
  by_cases h : proj F = proj G
  · obtain ⟨e, he, hy, hF⟩ := exists_eq_side F
    have hFe : F ∈ ofChart S e := hF ▸ side_mem_ofChart he hy
    have hGe : G ∈ ofChart S (chartFlip e) :=
      (mem_ofChart_or_flip he (h ▸ hy.1)).resolve_left fun hG =>
        hne (eq_of_mem_ofChart he hFe hG h)
    exact ⟨_, _, isOpen_ofChart, isOpen_ofChart, hFe, hGe, disjoint_ofChart_flip⟩
  · obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage continuous_proj, hV.preimage continuous_proj, hFU, hGV,
      hUV.preimage proj⟩

/-- The space of sides of a compact manifold is compact. -/
theorem compactSpace [CompactSpace M] (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source) :
    CompactSpace (SideSpace S) := by
  choose e he hy using hch
  have hloc : ∀ y, ∃ K ∈ 𝓝 y, IsClosed K ∧ K ⊆ (e y).source := fun y => by
    obtain ⟨K, ⟨hK, hKc⟩, hsub⟩ :=
      (closed_nhds_basis y).mem_iff.1 ((e y).open_source.mem_nhds (hy y))
    exact ⟨K, hK, hKc, hsub⟩
  choose K hK hKc hKsub using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun y _ => hK y
  have hpiece : ∀ {f : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} (hf : IsSideChart S f)
      {L : Set M}, IsClosed L → L ⊆ f.source →
      IsCompact (range fun y : (L ∩ chartUpper f : Set M) => side hf y y.2.2) := by
    intro f hf L hL hsub
    have hcl : IsClosed (L ∩ chartUpper f) := by
      have h := (f.continuousOn.mono hsub).preimage_isClosed_of_isClosed hL
        (isClosed_le continuous_const (by fun_prop) : IsClosed {z : EuclideanHalfSpace 3 | 0 ≤ z.1 2})
      convert h using 1
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hsub hx.1, hx.2⟩⟩
    have := isCompact_iff_compactSpace.1 hcl.isCompact
    exact isCompact_range ((continuous_side hf).comp
      (continuous_inclusion inter_subset_right))
  refine ⟨?_⟩
  rw [show (univ : Set (SideSpace S)) = ⋃ y ∈ t,
    (range fun x : (K y ∩ chartUpper (e y) : Set M) => side (he y) x x.2.2) ∪
      range fun x : (K y ∩ chartUpper (chartFlip (e y)) : Set M) => side (he y).flip x x.2.2 from ?_]
  · exact t.isCompact_biUnion fun y _ =>
      (hpiece (he y) (hKc y) (hKsub y)).union (hpiece (he y).flip (hKc y) (hKsub y))
  · refine (eq_univ_of_forall fun F => ?_).symm
    obtain ⟨y, hyt, hFy⟩ := mem_iUnion₂.1 (ht (mem_univ (proj F)))
    refine mem_iUnion₂.2 ⟨y, hyt, ?_⟩
    rcases eq_side_or_flip (he y) (hKsub y hFy) with ⟨h1, h⟩ | ⟨h1, h⟩
    · exact Or.inl ⟨⟨_, hFy, h1⟩, h.symm⟩
    · exact Or.inr ⟨⟨_, hFy, h1⟩, h.symm⟩

/-- A subset of the space of sides that is given in the coordinates of a chart by a slice has a
chart to a half-space: `p` gives the coordinates of the slice and `j` its points. -/
theorem exists_chart_of_slice [RegularSpace M] {m : ℕ} [NeZero m] (he : IsSideChart S e)
    {A : Set (SideSpace S)} (p : EuclideanHalfSpace 3 → EuclideanHalfSpace m) (hp : Continuous p)
    (j : EuclideanHalfSpace m → EuclideanHalfSpace 3) (hj : Continuous j) (hpj : ∀ w, p (j w) = w)
    (hj2 : ∀ w, 0 ≤ (j w).1 2) (hjp : ∀ G ∈ A, G ∈ ofChart S e → j (p (e (proj G))) = e (proj G))
    (hjA : ∀ w, ∀ hy : e.symm (j w) ∈ chartUpper e, j w ∈ e.target →
      side he (e.symm (j w)) hy ∈ A) (G : A) (hG : G.1 ∈ ofChart S e) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace m),
      G ∈ Φ.source ∧ Φ G = p (e (proj G.1)) := by
  classical
  have hup : ∀ w, j w ∈ e.target → e.symm (j w) ∈ chartUpper e := fun w hw =>
    ⟨e.map_target hw, by rw [mem_preimage, e.right_inv hw]; exact hj2 w⟩
  let inv : EuclideanHalfSpace m → A := fun w =>
    if hw : j w ∈ e.target then ⟨side he _ (hup w hw), hjA w (hup w hw) hw⟩ else G
  have hinv : ∀ w (hw : j w ∈ e.target), (inv w).1 = side he _ (hup w hw) := fun w hw => by
    simp [inv, hw]
  refine ⟨{
    toFun := fun H : A => p (e (proj H.1))
    invFun := inv
    source := Subtype.val ⁻¹' ofChart S e
    target := j ⁻¹' e.target
    map_source' := fun H hH => by
      rw [mem_preimage, hjp _ H.2 hH]
      exact e.map_source hH.2
    map_target' := fun w hw => by
      rw [mem_preimage, hinv w hw]
      exact side_mem_ofChart he _
    left_inv' := fun H hH => by
      have hw : j (p (e (proj H.1))) ∈ e.target := by
        rw [hjp _ H.2 hH]
        exact e.map_source hH.2
      refine Subtype.ext ((hinv _ hw).trans (eq_of_mem_ofChart he (side_mem_ofChart he _) hH ?_))
      rw [proj_side, hjp _ H.2 hH, e.left_inv hH.2]
    right_inv' := fun w hw => by
      show p (e (proj (inv w).1)) = w
      rw [hinv w hw, proj_side, e.right_inv hw, hpj]
    open_source := isOpen_ofChart.preimage continuous_subtype_val
    open_target := e.open_target.preimage hj
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, hG, rfl⟩
  · exact (hp.comp_continuousOn (e.continuousOn.comp
      (continuous_proj.comp continuous_subtype_val).continuousOn fun H hH => hH.2))
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun w : j ⁻¹' e.target => (⟨e.symm (j w), hup w w.2⟩ : chartUpper e) :=
      (e.continuousOn_symm.comp_continuous (hj.comp continuous_subtype_val) fun w => w.2).subtype_mk
        _
    refine IsEmbedding.subtypeVal.continuous_iff.2 (((continuous_side he).comp hc).congr ?_)
    exact fun w => (hinv w w.2).symm

end SideSpace

end Manifold3
