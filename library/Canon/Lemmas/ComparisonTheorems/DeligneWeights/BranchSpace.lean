/-
The points of a normal crossings divisor with an ordered choice of branches.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Component

/-!
# The branches of a normal crossings divisor

A normal crossings divisor in a complex manifold `M` of dimension `d` is given by charts in which it
is a union of coordinate hyperplanes.  Its branches at a point are the germs of these hyperplanes.
The points of `M` with `m` different branches, in an order, are a complex manifold of dimension
`d - m`, which is closed if `M` is.

## Main definitions

* `ComparisonTheorems.DeligneWeights.CrossingAtlas M d`: charts adapted to a normal crossings divisor.
* `ComparisonTheorems.DeligneWeights.CrossingAtlas.BranchSpace A m`: the points with `m` branches.
* `ComparisonTheorems.DeligneWeights.CrossingAtlas.Sheet A m`: the charts of this space.
-/

open Filter Function Set Topology FurtherNotions.WeightFiltration
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.DeligneWeights

/-- Charts of a complex manifold `M` of dimension `d` **adapted to a normal crossings divisor**,
each with the set of the coordinates that vanish on the divisor: changes of charts are holomorphic,
and at each point they take the hyperplanes of the divisor through it to such hyperplanes. -/
structure CrossingAtlas (M : Type) [TopologicalSpace M] (d : ℕ) where
  /-- The charts. -/
  charts : Set (OpenPartialHomeomorph M (Fin d → ℂ) × Finset (Fin d))
  exists_mem_source : ∀ x, ∃ a ∈ charts, x ∈ a.1.source
  differentiableOn_trans : ∀ a ∈ charts, ∀ a' ∈ charts,
    DifferentiableOn ℂ (a'.1 ∘ a.1.symm) (a.1.symm.trans a'.1).source
  exists_eventuallyEq : ∀ a ∈ charts, ∀ a' ∈ charts, ∀ x ∈ a.1.source, x ∈ a'.1.source →
    ∀ j ∈ a.2, a.1 x j = 0 →
      ∃ j' ∈ a'.2, a'.1 x j' = 0 ∧ {y | a.1 y j = 0} =ᶠ[𝓝 x] {y | a'.1 y j' = 0}

variable {M : Type} [TopologicalSpace M] {d m : ℕ}

/-- The germ at `x` of the hyperplane of the coordinate `j` of the chart `e`, as a filter. -/
def branch (e : OpenPartialHomeomorph M (Fin d → ℂ)) (j : Fin d) (x : M) : Filter M :=
  𝓝[{y | e y j = 0}] x

/-- Two hyperplanes have the same germ at a point if and only if they are equal near it. -/
theorem branch_eq_branch_iff {e e' : OpenPartialHomeomorph M (Fin d → ℂ)} {j j' : Fin d} {x : M} :
    branch e j x = branch e' j' x ↔ {y | e y j = 0} =ᶠ[𝓝 x] {y | e' y j' = 0} :=
  nhdsWithin_eq_iff_eventuallyEq

/-- Different coordinates have different hyperplanes. -/
theorem branch_injective {e : OpenPartialHomeomorph M (Fin d → ℂ)} {x : M} (hx : x ∈ e.source)
    {j j' : Fin d} (hj : e x j = 0) (hj' : e x j' = 0) (h : branch e j x = branch e j' x) :
    j = j' := by
  by_contra hne
  have hc : ContinuousAt (fun t : ℂ => e x + Pi.single j' t) 0 :=
    (continuous_const.add (continuous_single j')).continuousAt
  have h0 : e x + Pi.single j' (0 : ℂ) = e x := by rw [Pi.single_zero, add_zero]
  have ht : ∀ᶠ t : ℂ in 𝓝 0, e x + Pi.single j' t ∈ e.target :=
    hc.eventually_mem (e.open_target.mem_nhds (by rw [h0]; exact e.map_source hx))
  have hs : Tendsto (fun t : ℂ => e.symm (e x + Pi.single j' t)) (𝓝 0) (𝓝 x) := by
    have h1 := e.continuousAt_symm (e.map_source hx)
    rw [← h0] at h1
    have h2 := h1.comp (f := fun t : ℂ => e x + Pi.single j' t) hc
    rwa [ContinuousAt, comp_apply, h0, e.left_inv hx] at h2
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := (((ht.and (hs.eventually (branch_eq_branch_iff.1 h))).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have h1 : e (e.symm (e x + Pi.single j' t)) j = 0 ↔ e (e.symm (e x + Pi.single j' t)) j' = 0 :=
    iff_of_eq ht2
  rw [e.right_inv ht1, Pi.add_apply, Pi.add_apply, Pi.single_eq_same, hj, hj',
    Pi.single_eq_of_ne hne, zero_add, zero_add] at h1
  exact ht0 (h1.1 rfl)

namespace CrossingAtlas

variable (A : CrossingAtlas M d)

/-- The filter `F` is the germ at `x` of a **branch** of the divisor. -/
def IsBranch (x : M) (F : Filter M) : Prop :=
  ∃ a ∈ A.charts, x ∈ a.1.source ∧ ∃ j ∈ a.2, a.1 x j = 0 ∧ F = branch a.1 j x

variable {A}

/-- A branch at a point is a hyperplane in every adapted chart. -/
theorem IsBranch.exists_eq {x : M} {F : Filter M} (h : A.IsBranch x F)
    {a : OpenPartialHomeomorph M (Fin d → ℂ) × Finset (Fin d)} (ha : a ∈ A.charts)
    (hx : x ∈ a.1.source) : ∃ j ∈ a.2, a.1 x j = 0 ∧ F = branch a.1 j x := by
  obtain ⟨b, hb, hxb, j, hj, hj0, rfl⟩ := h
  obtain ⟨j', hj', h0, h⟩ := A.exists_eventuallyEq b hb a ha x hxb hx j hj hj0
  exact ⟨j', hj', h0, branch_eq_branch_iff.2 h⟩

variable (A m) in
/-- The points of `M` with `m` **different branches** of the divisor, in an order. -/
def BranchSpace : Type :=
  {p : M × (Fin m → Filter M) // (∀ l, A.IsBranch p.1 (p.2 l)) ∧ Injective p.2}

/-- The point of `M` of a point with branches. -/
def BranchSpace.toPoint (p : A.BranchSpace m) : M := p.1.1

variable (A m) in
/-- A chart adapted to the divisor with `m` of the coordinates that vanish on it, in an order. -/
structure Sheet where
  /-- The adapted chart. -/
  chart : OpenPartialHomeomorph M (Fin d → ℂ)
  /-- The coordinates that vanish on the divisor. -/
  coords : Finset (Fin d)
  mem_charts : (chart, coords) ∈ A.charts
  /-- The chosen coordinates. -/
  index : Fin m ↪ Fin d
  index_mem : ∀ l, index l ∈ coords

namespace Sheet

variable (s : A.Sheet m)

/-- The coordinates that are not chosen. -/
def others : Fin (d - m) ↪o Fin d :=
  (Finset.univ.map s.index)ᶜ.orderEmbOfFin (by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin])

/-- Each coordinate is either chosen or one of the others. -/
theorem range_others : range s.others = (range s.index)ᶜ := by
  rw [others, Finset.range_orderEmbOfFin]
  ext j
  simp

/-- The points of `ℂ^d` with the chosen coordinates zero, by the other coordinates. -/
def extend : (Fin (d - m) → ℂ) →L[ℂ] (Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap (Function.ExtendByZero.linearMap ℂ s.others)

/-- The other coordinates of the point are the given numbers. -/
theorem extend_others (z : Fin (d - m) → ℂ) (k : Fin (d - m)) : s.extend z (s.others k) = z k :=
  s.others.injective.extend_apply z (0 : Fin d → ℂ) k

/-- The chosen coordinates of the point are zero. -/
theorem extend_index (z : Fin (d - m) → ℂ) (l : Fin m) : s.extend z (s.index l) = 0 := by
  refine Function.extend_apply' z (0 : Fin d → ℂ) _ fun h => ?_
  have : s.index l ∈ (range s.index)ᶜ := s.range_others ▸ h
  exact this ⟨l, rfl⟩

/-- A point with the chosen coordinates zero is given by the other coordinates. -/
theorem extend_comp_others {w : Fin d → ℂ} (hw : ∀ l, w (s.index l) = 0) :
    s.extend (w ∘ s.others) = w := by
  funext j
  by_cases hj : j ∈ range s.index
  · obtain ⟨l, rfl⟩ := hj
    rw [extend_index, hw]
  · obtain ⟨k, rfl⟩ : j ∈ range s.others := s.range_others ▸ hj
    exact s.extend_others _ k

/-- The point with branches of given coordinates. -/
def point (z : Fin (d - m) → ℂ) (hz : s.extend z ∈ s.chart.target) : A.BranchSpace m :=
  ⟨(s.chart.symm (s.extend z), fun l => branch s.chart (s.index l) (s.chart.symm (s.extend z))), by
    have h0 : ∀ l, s.chart (s.chart.symm (s.extend z)) (s.index l) = 0 := fun l => by
      rw [s.chart.right_inv hz, extend_index]
    exact ⟨fun l => ⟨_, s.mem_charts, s.chart.map_target hz, _, s.index_mem l, h0 l, rfl⟩,
      fun l l' h => s.index.injective (branch_injective (s.chart.map_target hz) (h0 l) (h0 l') h)⟩⟩

/-- The points whose branches are the chosen hyperplanes. -/
def source : Set (A.BranchSpace m) :=
  {p | p.toPoint ∈ s.chart.source ∧ ∀ l, s.chart p.toPoint (s.index l) = 0 ∧
    p.1.2 l = branch s.chart (s.index l) p.toPoint}

/-- The coordinates of a point determine it. -/
theorem point_eq {p : A.BranchSpace m} (hp : p ∈ s.source) {z : Fin (d - m) → ℂ}
    (hz : z = s.chart p.toPoint ∘ s.others) (h : s.extend z ∈ s.chart.target) :
    s.point z h = p := by
  subst hz
  have h1 : s.chart.symm (s.extend (s.chart p.toPoint ∘ s.others)) = p.1.1 := by
    rw [s.extend_comp_others fun l => (hp.2 l).1]
    exact s.chart.left_inv hp.1
  exact Subtype.ext (Prod.ext h1 (funext fun l => (congrArg _ h1).trans (hp.2 l).2.symm))

/-- The point of given coordinates lies on the sheet. -/
theorem point_mem_source {z : Fin (d - m) → ℂ} (h : s.extend z ∈ s.chart.target) :
    s.point z h ∈ s.source := by
  refine ⟨s.chart.map_target h, fun l => ⟨?_, rfl⟩⟩
  show s.chart (s.chart.symm _) _ = 0
  rw [s.chart.right_inv h, extend_index]

/-- The point of given coordinates has these coordinates. -/
theorem chart_point {z : Fin (d - m) → ℂ} (h : s.extend z ∈ s.chart.target) :
    s.chart (s.point z h).toPoint ∘ s.others = z := by
  show s.chart (s.chart.symm _) ∘ s.others = z
  rw [s.chart.right_inv h]
  exact funext fun k => s.extend_others _ k

open Classical in
/-- The coordinates of a sheet. -/
def toPartialEquiv (p₀ : A.BranchSpace m) :
    PartialEquiv (A.BranchSpace m) (EuclideanSpace ℝ (Fin (2 * (d - m)))) where
  toFun p := realCoordinates (d - m) (s.chart p.toPoint ∘ s.others)
  invFun v := if h : s.extend ((realCoordinates (d - m)).symm v) ∈ s.chart.target then
    s.point _ h else p₀
  source := s.source
  target := {v | s.extend ((realCoordinates (d - m)).symm v) ∈ s.chart.target}
  map_source' p hp := by
    show s.extend ((realCoordinates (d - m)).symm _) ∈ s.chart.target
    rw [ContinuousLinearEquiv.symm_apply_apply, s.extend_comp_others fun l => (hp.2 l).1]
    exact s.chart.map_source hp.1
  map_target' v hv := by
    rw [dif_pos (show s.extend ((realCoordinates (d - m)).symm v) ∈ s.chart.target from hv)]
    exact s.point_mem_source hv
  left_inv' p hp := by
    have h : (realCoordinates (d - m)).symm (realCoordinates (d - m)
        (s.chart p.toPoint ∘ s.others)) = s.chart p.toPoint ∘ s.others :=
      ContinuousLinearEquiv.symm_apply_apply _ _
    have h' : s.extend ((realCoordinates (d - m)).symm (realCoordinates (d - m)
        (s.chart p.toPoint ∘ s.others))) ∈ s.chart.target := by
      rw [h, s.extend_comp_others fun l => (hp.2 l).1]
      exact s.chart.map_source hp.1
    rw [dif_pos h']
    exact s.point_eq hp h h'
  right_inv' v hv := by
    rw [dif_pos (show s.extend ((realCoordinates (d - m)).symm v) ∈ s.chart.target from hv),
      s.chart_point, ContinuousLinearEquiv.apply_symm_apply]

variable (s' : A.Sheet m)

/-- The coordinates of a sheet of the points of another one. -/
def transition (z : Fin (d - m) → ℂ) : Fin (d - m) → ℂ :=
  s'.chart (s.chart.symm (s.extend z)) ∘ s'.others

/-- The coordinates of the points that two sheets have in common. -/
def overlap : Set (Fin (d - m) → ℂ) :=
  {z | ∃ h : s.extend z ∈ s.chart.target, s.point z h ∈ s'.source}

/-- The coordinates of the common points of two sheets form an open set. -/
theorem isOpen_overlap : IsOpen (s.overlap s') := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hz'⟩ => ?_
  have hc : ContinuousAt (fun z => s.chart.symm (s.extend z)) z :=
    (s.chart.continuousAt_symm hz).comp s.extend.continuous.continuousAt
  have hb : ∀ᶠ y in 𝓝 (s.chart.symm (s.extend z)), ∀ l,
      s.chart y (s.index l) = 0 ↔ s'.chart y (s'.index l) = 0 := eventually_all.2 fun l =>
    (branch_eq_branch_iff.1 (hz'.2 l).2).mono fun y hy => iff_of_eq hy
  filter_upwards [s.extend.continuous.continuousAt.eventually_mem (s.chart.open_target.mem_nhds hz),
    hc.eventually_mem (s'.chart.open_source.mem_nhds hz'.1),
    hc.eventually hb.eventually_nhds] with w hw hw' hwb
  refine ⟨hw, hw', fun l => ⟨(hwb.self_of_nhds l).1 ?_, branch_eq_branch_iff.2 ?_⟩⟩
  · rw [s.chart.right_inv hw, extend_index]
  · exact hwb.mono fun y hy => propext (hy l)

/-- The changes of coordinates are holomorphic. -/
theorem differentiableOn_transition :
    DifferentiableOn ℂ (s.transition s') (s.overlap s') := by
  have h := (A.differentiableOn_trans _ s.mem_charts _ s'.mem_charts).comp
    s.extend.differentiable.differentiableOn (s := s.overlap s') fun z ⟨hz, hz'⟩ => ⟨hz, hz'.1⟩
  exact differentiableOn_pi.2 fun k => differentiableOn_pi.1 h (s'.others k)

variable (p₀ p₀' : A.BranchSpace m)

/-- A change of charts is defined at the common points of the two sheets. -/
theorem trans_source :
    ((s.toPartialEquiv p₀).symm.trans (s'.toPartialEquiv p₀')).source =
      (realCoordinates (d - m)).symm ⁻¹' s.overlap s' := by
  classical
  ext v
  refine ⟨fun ⟨hv, hv'⟩ => ⟨hv, ?_⟩, fun ⟨hv, hv'⟩ => ⟨hv, ?_⟩⟩
  · have : (s.toPartialEquiv p₀).symm v = s.point _ hv := dif_pos hv
    exact this ▸ hv'
  · have : (s.toPartialEquiv p₀).symm v = s.point _ hv := dif_pos hv
    exact mem_preimage.2 (this.symm ▸ hv')

/-- A change of charts is the change of coordinates, written in real coordinates. -/
theorem trans_apply {v : EuclideanSpace ℝ (Fin (2 * (d - m)))}
    (hv : v ∈ (realCoordinates (d - m)).symm ⁻¹' s.overlap s') :
    (s.toPartialEquiv p₀).symm.trans (s'.toPartialEquiv p₀') v =
      realCoordinates (d - m) (s.transition s' ((realCoordinates (d - m)).symm v)) := by
  classical
  have : (s.toPartialEquiv p₀).symm v = s.point _ hv.1 := dif_pos hv.1
  rw [PartialEquiv.coe_trans, comp_apply, this]
  dsimp only [toPartialEquiv]
  rfl

/-- The changes of coordinates are smooth. -/
theorem contDiffOn_trans :
    ContDiffOn ℝ ∞ ((s.toPartialEquiv p₀).symm.trans (s'.toPartialEquiv p₀'))
      ((realCoordinates (d - m)).symm ⁻¹' s.overlap s') := by
  have h := (StableMappingClass.Moduli.contDiffOn_of_differentiableOn (s.isOpen_overlap s')
    (s.differentiableOn_transition s')).restrict_scalars ℝ
  exact (((realCoordinates (d - m)).contDiff.comp_contDiffOn h).comp
    (realCoordinates (d - m)).symm.contDiff.contDiffOn fun v hv => hv).congr fun v hv =>
      s.trans_apply s' p₀ p₀' hv

end Sheet

/-- Around each point there is a sheet over every adapted chart. -/
theorem BranchSpace.exists_sheet (p : A.BranchSpace m)
    {a : OpenPartialHomeomorph M (Fin d → ℂ) × Finset (Fin d)} (ha : a ∈ A.charts)
    (hp : p.toPoint ∈ a.1.source) :
    ∃ s : A.Sheet m, s.chart = a.1 ∧ s.coords = a.2 ∧ p ∈ s.source := by
  choose i hi h0 h using fun l => (p.2.1 l).exists_eq ha hp
  refine ⟨⟨a.1, a.2, ha, ⟨i, fun l l' hl => p.2.2 ?_⟩, hi⟩, rfl, rfl, hp, fun l => ⟨h0 l, h l⟩⟩
  rw [h l, h l', hl]

/-- Every point lies on a sheet. -/
theorem BranchSpace.exists_mem_source (p : A.BranchSpace m) : ∃ s : A.Sheet m, p ∈ s.source := by
  obtain ⟨a, ha, hp⟩ := A.exists_mem_source p.toPoint
  obtain ⟨s, -, -, hs⟩ := p.exists_sheet ha hp
  exact ⟨s, hs⟩

variable (A m) in
/-- The sheets as charts. -/
def chartedSpaceCore :
    ChartedSpaceCore (EuclideanSpace ℝ (Fin (2 * (d - m)))) (A.BranchSpace m) where
  atlas := {e | ∃ (s : A.Sheet m) (p₀ : A.BranchSpace m), e = s.toPartialEquiv p₀}
  chartAt p := p.exists_mem_source.choose.toPartialEquiv p
  mem_chart_source p := p.exists_mem_source.choose_spec
  chart_mem_atlas p := ⟨_, p, rfl⟩
  open_source := by
    rintro _ _ ⟨s, p₀, rfl⟩ ⟨s', p₀', rfl⟩
    rw [s.trans_source]
    exact (s.isOpen_overlap s').preimage (realCoordinates (d - m)).symm.continuous
  continuousOn_toFun := by
    rintro _ _ ⟨s, p₀, rfl⟩ ⟨s', p₀', rfl⟩
    rw [s.trans_source]
    exact (s.contDiffOn_trans s' p₀ p₀').continuousOn

instance : TopologicalSpace (A.BranchSpace m) := (A.chartedSpaceCore m).toTopologicalSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin (2 * (d - m)))) (A.BranchSpace m) :=
  (A.chartedSpaceCore m).toChartedSpace

/-- A sheet as a chart. -/
def Sheet.toChart (s : A.Sheet m) (p₀ : A.BranchSpace m) :
    OpenPartialHomeomorph (A.BranchSpace m) (EuclideanSpace ℝ (Fin (2 * (d - m)))) :=
  (A.chartedSpaceCore m).openPartialHomeomorph (s.toPartialEquiv p₀) ⟨s, p₀, rfl⟩

/-- The chart of a sheet belongs to the atlas. -/
theorem Sheet.toChart_mem_atlas (s : A.Sheet m) (p₀ : A.BranchSpace m) :
    s.toChart p₀ ∈ atlas (EuclideanSpace ℝ (Fin (2 * (d - m)))) (A.BranchSpace m) :=
  mem_iUnion₂.2 ⟨s.toPartialEquiv p₀, ⟨s, p₀, rfl⟩, rfl⟩

/-- Every chart of the atlas is the chart of a sheet. -/
theorem exists_eq_toChart
    {e : OpenPartialHomeomorph (A.BranchSpace m) (EuclideanSpace ℝ (Fin (2 * (d - m))))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin (2 * (d - m)))) (A.BranchSpace m)) :
    ∃ (s : A.Sheet m) (p₀ : A.BranchSpace m), e = s.toChart p₀ := by
  obtain ⟨_, ⟨s, p₀, rfl⟩, h⟩ := mem_iUnion₂.1 he
  exact ⟨s, p₀, h⟩

instance : IsManifold (𝓡 (2 * (d - m))) ∞ (A.BranchSpace m) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨s, p₀, rfl⟩ := exists_eq_toChart he
  obtain ⟨s', p₀', rfl⟩ := exists_eq_toChart he'
  refine (s.contDiffOn_trans s' p₀ p₀').mono fun v hv => ?_
  rw [← s.trans_source s' p₀ p₀']
  exact hv.1

end CrossingAtlas

end ComparisonTheorems.DeligneWeights
