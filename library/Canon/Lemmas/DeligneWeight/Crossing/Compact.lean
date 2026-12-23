/-
The multiple points of a normal crossings divisor in a compact manifold are a compact manifold.
-/
import Canon.Lemmas.DeligneWeight.Crossing.MultiplePoint

/-!
# Compactness of the multiple points

Over a crossing chart all multiple points lie on the finitely many sheets of this chart.  So the
space of the multiple points is Hausdorff, and compact if the manifold is.

## Main definitions

* `FurtherNotions.DeligneWeight.IsNormalCrossings d D`: every point has a crossing chart for `D`.

## Main results

* `FurtherNotions.DeligneWeight.MultiplePoint.continuous_point`
* `FurtherNotions.DeligneWeight.MultiplePoint.compactSpace`
-/

open Set Filter Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {m : ℕ}

variable (d) in
/-- The set `D` is a **normal crossings divisor**: around every point there is a crossing chart. -/
def IsNormalCrossings (D : Set M) : Prop :=
  ∀ x : M, ∃ (e : OpenPartialHomeomorph M (Fin d → ℂ)) (T : Finset (Fin d)),
    IsCrossingChart D e T ∧ x ∈ e.source

namespace MultiplePoint

/-- Two multiple points are equal if they are so as points and have the same germs. -/
theorem ext {p q : MultiplePoint d D m} (h : p.point = q.point) (h' : p.germ = q.germ) : p = q := by
  cases p
  cases q
  cases h
  cases h'
  rfl

/-- The points on a sheet are open. -/
theorem isOpen_contains (S : Sheet d D m) :
    IsOpen {p : MultiplePoint d D m | S.Contains p.point p.germ} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  exact (sheetChart S p).open_source.mem_nhds hp

/-- On a sheet the point of `M` is given by the coordinates. -/
theorem point_eq {S : Sheet d D m} {p : MultiplePoint d D m} (hp : S.Contains p.point p.germ)
    (p₀ : MultiplePoint d D m) : S.chart.symm (S.extend (sheetChart S p₀ p)) = p.point := by
  show S.chart.symm (S.extend (S.coord (S.chart p.point))) = p.point
  rw [S.extend_coord hp.apply_column, S.chart.left_inv hp.mem_source]

/-- The map that forgets the branches is continuous. -/
theorem continuous_point : Continuous (point : MultiplePoint d D m → M) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hp := p.contains_sheet
  have h1 : ContinuousAt (sheetChart p.sheet p) p := (sheetChart p.sheet p).continuousAt hp
  have h2 : p.sheet.extend (sheetChart p.sheet p p) ∈ p.sheet.chart.target :=
    (sheetChart p.sheet p).map_source hp
  refine (((p.sheet.chart.continuousAt_symm h2).comp
    p.sheet.continuous_extend.continuousAt).comp h1).congr ?_
  filter_upwards [(isOpen_contains p.sheet).mem_nhds hp] with q hq
  exact point_eq hq p

/-- Every multiple point over a crossing chart lies on a sheet of this chart. -/
theorem exists_contains {e : OpenPartialHomeomorph M (Fin d → ℂ)} {T : Finset (Fin d)}
    (he : IsCrossingChart D e T) (p : MultiplePoint d D m) (hp : p.point ∈ e.source) :
    ∃ (J : Fin m ↪ Fin d) (hJ : ∀ i, J i ∈ T), (Sheet.mk e T he J hJ).Contains p.point p.germ := by
  have hS := p.contains_sheet
  choose J hJ hJ0 hJb using fun i => p.sheet.isCrossingChart.exists_branch_eq he hS.mem_source hp
    (p.sheet.column_mem i) (hS.apply_column i)
  refine ⟨⟨J, fun i k hik => p.sheet.column.injective ?_⟩, hJ, hp, hJ0,
    fun i => (hS.germ_eq i).trans (hJb i)⟩
  refine eq_of_branch_eq hS.mem_source (hS.apply_column i) ?_
  rw [hJb, hJb, hik]

/-- Two sheets of a crossing chart that have a multiple point in common are equal. -/
theorem eq_of_contains {e : OpenPartialHomeomorph M (Fin d → ℂ)} {T : Finset (Fin d)}
    {he : IsCrossingChart D e T} {J J' : Fin m ↪ Fin d} {hJ : ∀ i, J i ∈ T} {hJ' : ∀ i, J' i ∈ T}
    {x : M} {F : Fin m → Filter M} (h : (Sheet.mk e T he J hJ).Contains x F)
    (h' : (Sheet.mk e T he J' hJ').Contains x F) : J = J' :=
  DFunLike.ext _ _ fun i => eq_of_branch_eq h.mem_source (h.apply_column i)
    ((h.germ_eq i).symm.trans (h'.germ_eq i))

instance [T2Space M] : T2Space (MultiplePoint d D m) := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases h : p.point = q.point
  · obtain ⟨J, hJ, hp⟩ := exists_contains p.sheet.isCrossingChart p p.contains_sheet.mem_source
    obtain ⟨J', hJ', hq⟩ := exists_contains p.sheet.isCrossingChart q
      (h ▸ p.contains_sheet.mem_source)
    refine ⟨_, _, isOpen_contains _, isOpen_contains _, hp, hq,
      disjoint_left.2 fun r hr hr' => hpq (ext h ?_)⟩
    obtain rfl := eq_of_contains hr hr'
    funext i
    rw [hp.germ_eq, hq.germ_eq, h]
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage continuous_point, hV.preimage continuous_point, hpU, hqV,
      hUV.preimage _⟩

/-- The multiple points on a sheet over a compact part of the chart are a compact set. -/
theorem isCompact_contains (S : Sheet d D m) {B : Set (Fin d → ℂ)} (hB : IsCompact B)
    (hBt : B ⊆ S.chart.target) :
    IsCompact {p : MultiplePoint d D m | S.Contains p.point p.germ ∧ S.chart p.point ∈ B} := by
  rcases isEmpty_or_nonempty (MultiplePoint d D m) with h | ⟨⟨p₀⟩⟩
  · exact (Set.subsingleton_of_subsingleton).isCompact
  have hK : IsCompact (S.extend ⁻¹' B) :=
    (hB.image S.continuous_coord).of_isClosed_subset (hB.isClosed.preimage S.continuous_extend)
      fun w hw => ⟨_, hw, S.coord_extend w⟩
  have h := hK.image_of_continuousOn
    ((sheetChart S p₀).continuousOn_symm.mono fun w hw => hBt hw)
  refine (congrArg IsCompact (Subset.antisymm ?_ ?_)).mp h
  · rintro _ ⟨w, hw, rfl⟩
    have hp := (sheetChart S p₀).map_target (hBt hw)
    refine ⟨hp, ?_⟩
    have h1 : S.extend (S.coord (S.chart ((sheetChart S p₀).symm w).point)) = S.extend w :=
      congrArg S.extend ((sheetChart S p₀).right_inv (hBt hw))
    rw [S.extend_coord hp.apply_column] at h1
    rwa [h1]
  · rintro p ⟨hp, hpB⟩
    refine ⟨sheetChart S p₀ p, ?_, (sheetChart S p₀).left_inv hp⟩
    show S.extend (S.coord (S.chart p.point)) ∈ B
    rwa [S.extend_coord hp.apply_column]

/-- **The multiple points of a normal crossings divisor in a compact manifold are a compact
space.** -/
theorem compactSpace [CompactSpace M] (hD : IsNormalCrossings d D) :
    CompactSpace (MultiplePoint d D m) := by
  choose e T he hx using hD
  have hB : ∀ x, ∃ ε > 0, Metric.closedBall (e x x) ε ⊆ (e x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((e x).open_target.mem_nhds ((e x).map_source (hx x)))
  choose ε hε hB using hB
  have hU : ∀ x, (e x).source ∩ e x ⁻¹' Metric.closedBall (e x x) (ε x) ∈ 𝓝 x := fun x =>
    Filter.inter_mem ((e x).open_source.mem_nhds (hx x))
      (((e x).continuousAt (hx x)).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (hε x)))
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ => hU x
  refine ⟨(t.isCompact_biUnion fun x _ => isCompact_iUnion fun
    J : {J : Fin m ↪ Fin d // ∀ i, J i ∈ T x} => isCompact_contains
      (Sheet.mk (e x) (T x) (he x) J.1 J.2) (isCompact_closedBall _ _)
        (hB x)).of_isClosed_subset isClosed_univ fun p _ => ?_⟩
  obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.1 (ht (mem_univ p.point))
  obtain ⟨J, hJ, hp⟩ := exists_contains (he x) p hpx.1
  exact mem_iUnion₂.2 ⟨x, hxt, mem_iUnion.2 ⟨⟨J, hJ⟩, hp, hpx.2⟩⟩

end MultiplePoint

end FurtherNotions.DeligneWeight
