import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting
import Canon.CobordismGeneral.FramedFunctions.Proofs.OpenAdapted
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.CellData
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.CellExistence
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Move

/-!
# From coordinates to adapted critical data at every parameter

A family with coordinates near its critical points, in position over the boundary of the simplex
of parameters, and in which the critical points of each member split into compact pieces on which
the coordinates are injective, deforms, fixing the boundary, to a family with adapted data at all
its critical points.  Cells around the pieces over parameters inside cover the critical points not
near those in position, and in one cell after another the Euclidean core, transferred by a move
and a change of the labels, puts the critical points in position.  These deformations are tracked
in any given open set around the family.

## Main results

* `CobordismGeneral.FramedFunctions.exists_deformation_positioned_of_coordinates`: the deformation
  to a family in position at all critical points.
* `CobordismGeneral.FramedFunctions.exists_deformation_adapted_of_coordinates`: so with adapted
  data at all critical points.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  {x y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}
  {W W' : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
  {ξ ξ' : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}

/-- A cell moves along, with the same window. -/
def IsMovedStraight.cell {F : Move (n + 1) N (Canon.TopologicalSimplex b.len)}
    (hM : IsMovedStraight (labelReading L) F x W ξ y W' ξ') (C : StraightCell x W ξ) :
    StraightCell y W' ξ' :=
  { C with toStraightBox := hM.box C.toStraightBox }

/-- Where a move does nothing near a point along its member, the moved point is critical only if
the point is. -/
theorem IsMovedStraight.mem_criticalSet {F : Move (n + 1) N (Canon.TopologicalSimplex b.len)}
    (hM : IsMovedStraight (labelReading L) F x W ξ y W' ξ') (hN : IsChartBound x.family N)
    (hξ : IsStraightMap (labelReading L) x W ξ)
    {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len} (hqW : q ∈ W)
    (hx : inclPoint N q ∈ x.family.total) (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0)
    (hq : (F.chartMap q, q.2) ∈ criticalSet y N) : q ∈ criticalSet x N := by
  obtain ⟨B, -, hqB⟩ := exists_straightBox hN hξ hx hqW isOpen_univ (mem_univ q)
  obtain ⟨hz, hch⟩ := B.chart_coord q hqB hx
  have he : (B.chart (ξ q, q.2), q.2) = q := Prod.ext hch rfl
  have hev : (fun w ↦ (hM.box B).time (w, q.2)) =ᶠ[𝓝 (ξ q)] fun w ↦ B.time (w, q.2) := by
    have hc : ContinuousAt (fun w ↦ B.chart (w, q.2)) (ξ q) :=
      (B.isSmoothAlongFibres_chart.continuousOn.continuousAt (B.isOpen_source.mem_nhds hz)).comp'
        (x := ξ q) (f := fun w ↦ (w, q.2)) (Continuous.prodMk_left q.2).continuousAt
    filter_upwards [hc.eventually (hch.symm ▸ h0)] with w hw
    simp [hM.time_box, hw]
  rw [← he]
  refine (B.mem_criticalSet_iff hξ hN hz).2 (hev.fderiv_eq.symm.trans
    (((hM.box B).mem_criticalSet_iff hM.straight hM.chartBound hz).1 ?_))
  change (F.chartMap (B.chart (ξ q, q.2), q.2), q.2) ∈ criticalSet y N
  rwa [he]

variable [AddCommGroup L] [Module ℝ L] {κ : L →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ}

/-- The critical points are in position in an open set and lie otherwise in the cores of a number
of cells whose walls they avoid. -/
def HasCellCovering (κ : L →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (N j : ℕ)
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b) : Prop :=
  ∃ (W O : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len))
    (ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ)
    (C : Fin j → StraightCell x W ξ),
    IsCoordinates x W ξ ∧ IsOpen O ∧ (∀ q ∈ criticalSet x N, q ∈ O → IsPositionedAt κ x ξ q) ∧
      (∀ i, Disjoint (criticalSet x N) (C i).wall) ∧ criticalSet x N ⊆ O ∪ ⋃ i, (C i).core

/-- A family in position over the boundary, whose coordinates are injective on pieces of the
critical points of each member inside, has a covering. -/
theorem exists_hasCellCovering (hξ : IsCoordinates x W ξ)
    (hbd : ∀ q ∈ criticalSet x N, (∃ i, q.2 i = 0) → IsPositionedAt κ x ξ q)
    (hsep : HasInjectiveClusters x N ξ) :
    ∃ j, HasCellCovering κ N j x := by
  have hcrit := isCompact_criticalSet hξ.chartBound
  let O := interior ({q | IsPositionedAt κ x ξ q} ∪ (criticalSet x N)ᶜ)
  have hO : ∀ q ∈ criticalSet x N, IsPositionedAt κ x ξ q → q ∈ O := fun q hq hp ↦ by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [eventually_nhdsWithin_iff.1
      (eventually_isPositionedAt hξ.straight hξ.chartBound κ.continuous hq
        (hξ.criticalSet_subset hq) hp)]
      with p hp' using or_iff_not_imp_right.2 fun h ↦ hp' (not_not.1 h)
  have hrest : ∀ q ∈ criticalSet x N \ O, ∀ i, q.2 i ≠ 0 := fun q hq i hi ↦
    hq.2 (hO q hq.1 (hbd q hq.1 ⟨i, hi⟩))
  have hcell : ∀ q : ↥(criticalSet x N \ O), ∃ S : StraightCell x W ξ,
      q.1 ∈ S.core ∧ Disjoint (criticalSet x N) S.wall := fun q ↦ by
    obtain ⟨C, hqC, hC, hCsub, hCrest, hinj⟩ := hsep q q.2.1 (hrest q q.2)
    obtain ⟨S, hS, hwall⟩ := exists_straightCell hξ.chartBound hξ.straight hcrit
      (fun p hp ↦ ⟨hp.1, hξ.criticalSet_subset hp⟩) (hrest q q.2) hC hCsub hCrest hinj
    exact ⟨S, hS hqC, hwall⟩
  choose S hS hwall using hcell
  obtain ⟨t, ht⟩ := (hcrit.diff isOpen_interior : IsCompact (criticalSet x N \ O))
    |>.elim_finite_subcover (fun q ↦ (S q).core)
      (fun q ↦ (S q).isOpen_core hξ.straight.smooth.continuousOn)
      fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hS ⟨q, hq⟩⟩
  refine ⟨t.card, W, O, ξ, fun i ↦ S (t.equivFin.symm i), hξ, isOpen_interior,
    fun q hq hqO ↦ (interior_subset hqO).resolve_right (not_not.2 hq), fun i ↦ hwall _,
    fun q hq ↦ ?_⟩
  by_cases hqO : q ∈ O
  · exact .inl hqO
  · obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (ht ⟨hq, hqO⟩)
    exact .inr (mem_iUnion.2 ⟨t.equivFin ⟨p, hpt⟩, by simpa using hqp⟩)

/-- In a moved cell whose time and label are changed, position at a moved point is position of
the changed time and label. -/
theorem IsMovedStraight.isPositionedAt_cell
    {F : Move (n + 1) N (Canon.TopologicalSimplex b.len)}
    (hM : IsMovedStraight (labelReading L) F x W ξ y W' ξ') (C : StraightCell x W ξ)
    {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L} (hι : ∀ a, κ (ι a) = a)
    {h : Euclidean.Point (n + 1) b.len → ℝ} {dω : Euclidean.Label (n + 1) b.len}
    (htime : ∀ z ∈ C.source, (hM.box C.toStraightBox).time z = C.time z + h z)
    (hlab : ∀ z ∈ C.source, ∀ hx hy,
      (value y ⟨inclPoint N (F.chartMap (C.chart z, z.2), z.2), hy⟩).2 =
        (value x ⟨inclPoint N (C.chart z, z.2), hx⟩).2 + ι (dω z))
    {z : Euclidean.Point (n + 1) b.len} (hz : z ∈ C.source) :
    IsPositionedAt κ y ξ' (F.chartMap (C.point z), z.2) ↔
      (fibreDeriv (C.time + h) z = 0 →
        Euclidean.IsPositionedAt (C.time + h) (C.label κ + dω) (n + 1) z) := by
  have hft : (hM.cell C).time =ᶠ[𝓝 z] C.time + h :=
    (C.isOpen_source.eventually_mem hz).mono fun w hw ↦ htime w hw
  have hlt : (hM.cell C).label κ z = (C.label κ + dω) z := by
    have hx := C.mem_total z hz
    have hy := (hM.mem_total (C.point z)).2 hx
    rw [(hM.cell C).label_of_mem κ hz, Pi.add_apply, C.label_of_mem κ hz, ← hι (dω z), ← map_add]
    exact congrArg κ (hlab z hz hx hy)
  obtain ⟨hd, hj⟩ := Euclidean.jetAt_congr hft hlt
  rw [← hd, ← Euclidean.isPositionedAt_congr hj]
  exact (hM.cell C).isPositionedAt_iff hM.straight hM.chartBound κ hz

/-- Position at a point of a cell persists under a change vanishing near it. -/
theorem StraightCell.isPositionedAt_add (C : StraightCell x W ξ)
    (hs : IsStraightMap (labelReading L) x W ξ) (hN : IsChartBound x.family N)
    {h : Euclidean.Point (n + 1) b.len → ℝ} {dω : Euclidean.Label (n + 1) b.len}
    {z : Euclidean.Point (n + 1) b.len} (hz : z ∈ C.source) (h0 : h =ᶠ[𝓝 z] 0) (hdω : dω z = 0)
    (hpos : C.point z ∈ criticalSet x N → IsPositionedAt κ x ξ (C.point z))
    (hc : fibreDeriv (C.time + h) z = 0) :
    Euclidean.IsPositionedAt (C.time + h) (C.label κ + dω) (n + 1) z := by
  have hd : fibreDeriv C.time z = 0 :=
    (Euclidean.fibreDeriv_add_of_eventuallyEq h0).eq_of_nhds.symm.trans hc
  exact (Euclidean.isPositionedAt_congr (Euclidean.jetAt_add_of_eventuallyEq h0 hdω)).2
    ((C.isPositionedAt_iff hs hN κ hz).1 (hpos ((C.mem_criticalSet_iff hs hN hz).2 hd)) hd)

/-- The points of a closed window over a closed set in position form a closed set in position. -/
theorem StraightCell.isClosed_and_isPositionedAt (C : StraightCell x W ξ)
    (hs : IsStraightMap (labelReading L) x W ξ) (hN : IsChartBound x.family N)
    {S : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)} (hS : IsClosed S)
    (hpos : ∀ q ∈ criticalSet x N, q ∈ S → IsPositionedAt κ x ξ q) :
    IsClosed (closure C.coords ×ˢ closure C.params ∩ C.point ⁻¹' S) ∧
      ∀ z ∈ Euclidean.criticalOn C.time C.window,
        z ∈ closure C.coords ×ˢ closure C.params ∩ C.point ⁻¹' S →
          Euclidean.IsPositionedAt C.time (C.label κ) (n + 1) z :=
  ⟨(C.continuousOn_point.mono C.closure_subset).preimage_isClosed_of_isClosed
    (isClosed_closure.prod isClosed_closure) hS, fun _ hz hzT ↦
    have hzs := C.window_subset_source hz.1
    (C.isPositionedAt_iff hs hN κ hzs).1
      (hpos _ ((C.mem_criticalSet_iff hs hN hzs).2 hz.2) hzT.2) hz.2⟩

omit [AddCommGroup L] [Module ℝ L] in
/-- A point of a core moves into the moved core. -/
theorem IsMovedStraight.mem_core_cell {F : Move (n + 1) N (Canon.TopologicalSimplex b.len)}
    (hM : IsMovedStraight (labelReading L) F x W ξ y W' ξ') (C : StraightCell x W ξ)
    {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len} (hq : q ∈ C.core) :
    (F.chartMap q, q.2) ∈ (hM.cell C).core :=
  ⟨⟨q, hq.1, rfl⟩, by
    change (ξ' (F.chartMap q, q.2), q.2) ∈ C.coords ×ˢ interior C.coreParams
    rw [hM.coord_eq q]
    exact hq.2⟩

/-- In a moved cell a point is in position where the changed time and label are so in the window
and where, outside it, the point was so and nothing changes. -/
theorem IsMovedStraight.isPositionedAt_point
    {F : Move (n + 1) N (Canon.TopologicalSimplex b.len)}
    (hM : IsMovedStraight (labelReading L) F x W ξ y W' ξ') (C : StraightCell x W ξ)
    (hs : IsStraightMap (labelReading L) x W ξ) (hN : IsChartBound x.family N)
    {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L} (hι : ∀ a, κ (ι a) = a)
    {h : Euclidean.Point (n + 1) b.len → ℝ} {dω : Euclidean.Label (n + 1) b.len}
    (htime : ∀ z ∈ C.source, (hM.box C.toStraightBox).time z = C.time z + h z)
    (hlab : ∀ z ∈ C.source, ∀ hx hy,
      (value y ⟨inclPoint N (F.chartMap (C.chart z, z.2), z.2), hy⟩).2 =
        (value x ⟨inclPoint N (C.chart z, z.2), hx⟩).2 + ι (dω z))
    {Z : Set (Euclidean.Point (n + 1) b.len)} (hZ : IsClosed Z) (hZw : Z ⊆ C.window)
    (hZ0 : ∀ z ∉ Z, h z = 0 ∧ dω z = 0) {z : Euclidean.Point (n + 1) b.len} (hz : z ∈ C.source)
    (hin : z ∈ C.window → fibreDeriv (C.time + h) z = 0 →
      Euclidean.IsPositionedAt (C.time + h) (C.label κ + dω) (n + 1) z)
    (hout : z ∉ C.window → C.point z ∈ criticalSet x N → IsPositionedAt κ x ξ (C.point z)) :
    IsPositionedAt κ y ξ' (F.chartMap (C.point z), z.2) :=
  (hM.isPositionedAt_cell C hι htime hlab hz).2 fun hc ↦
    (em (z ∈ C.window)).elim (fun hzw ↦ hin hzw hc) fun hzw ↦
      C.isPositionedAt_add hs hN hz
        ((hZ.isOpen_compl.eventually_mem fun h ↦ hzw (hZw h)).mono fun w hw ↦ (hZ0 w hw).1)
        (hZ0 z fun h ↦ hzw (hZw h)).2 (hout hzw) hc

variable [ContinuousSMul ℝ L] [ContinuousAdd L]

/-- One cell of a covering is removed by a deformation fixing the boundary, given the Euclidean
core. -/
theorem exists_hasCellCovering_step (hcore : Euclidean.Core (n + 1))
    {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L} (hι : ∀ a, κ (ι a) = a) {j : ℕ}
    {U₀ : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)} (hU₀ : IsOpen U₀)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U₀)
    (h : HasCellCovering κ N (j + 1) x) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation x y),
      G.FixesOver {s | ∃ i, s i = 0} ∧ IsTracked G N U₀ ∧ HasCellCovering κ N j y := by
  obtain ⟨W, O, ξ, C, hξ, hO, hpos, hwall, hcov⟩ := h
  obtain ⟨hN, hs, hsub⟩ := hξ
  let C₀ := C 0
  -- a compact part of the positioned set
  have hcores : IsOpen (⋃ i, (C i).core) :=
    isOpen_iUnion fun i ↦ (C i).isOpen_core hs.smooth.continuousOn
  obtain ⟨S, hS, hSint, hSO⟩ := exists_compact_between
    ((isCompact_criticalSet hN).diff hcores) hO fun q hq ↦ (hcov hq.1).resolve_right hq.2
  let T : Set (Euclidean.Point (n + 1) b.len) :=
    closure C₀.coords ×ˢ closure C₀.params ∩ C₀.point ⁻¹' S
  obtain ⟨hT, hTpos⟩ := C₀.isClosed_and_isPositionedAt hs hN (κ := κ) hS.isClosed
    fun q hq hqS ↦ hpos q hq (hSO hqS)
  have hset := C₀.isSetting hs hN κ.continuous (hwall 0)
  let U := ((interior S ∩ W) ∪ ⋃ i, (C i).core) \ ⋃ i, (C i).wall
  have hUc : criticalSet x N ⊆ U := fun q hq ↦ ⟨(em (q ∈ ⋃ i, (C i).core)).elim .inr
    fun hn ↦ .inl ⟨hSint ⟨hq, hn⟩, hsub hq⟩,
    fun h ↦ (mem_iUnion.1 h).elim fun i hi ↦ Set.disjoint_left.1 (hwall i) hq hi⟩
  have hZ₀ : IsCompact (closure C₀.coords ×ˢ closure C₀.params) :=
    C₀.isCompact_closure_coords.prod isClosed_closure.isCompact
  obtain ⟨ε, hε, hmove⟩ := C₀.toStraightBox.exists_boxMove ⟨hN, hs, hsub⟩
    (((isOpen_interior.inter hs.isOpen).union hcores).sdiff
      (isClosed_iUnion_of_finite fun i ↦ (C i).isCompact_wall.isClosed)) hUc hZ₀
    C₀.closure_subset (fun z hz ↦ C₀.ne_zero _ hz.2) hU₀ hxU
  -- the core in the cell
  obtain ⟨h, dω, hch, hgood⟩ := hcore _ _ _ _ _ hset T hT hTpos C₀.coreParams
    C₀.isCompact_coreParams C₀.coreParams_subset ε hε
  obtain ⟨Z, hZ, hZU, hZ0⟩ := hch.exists_support
  have hsupp : ∀ z ∉ closure C₀.coords ×ˢ closure C₀.params, z ∉ Z := fun z hz h ↦
    hz ⟨subset_closure (hZU h).1.1, subset_closure (hZU h).1.2⟩
  obtain ⟨y, G, F, W', ξ', hM, hG, htr, ⟨hNy, hsy, hsuby⟩, hcrity, htime, hlab, hoff⟩ :=
    hmove h hch.smooth (fun z hz ↦ (hZ0 z (hsupp z hz)).1) hch.small (ι ∘ dω)
      (ι.continuous.comp hch.continuous_label).continuousOn
      fun z hz ↦ by simp [(hZ0 z (hsupp z hz)).2]
  let im : Coords (n + 1) N × Canon.TopologicalSimplex b.len →
      Coords (n + 1) N × Canon.TopologicalSimplex b.len := fun q ↦ (F.chartMap q, q.2)
  let C' : Fin (j + 1) → StraightCell y W' ξ' := fun i ↦ hM.cell (C i)
  refine ⟨y, G, hG, htr, W', im '' (interior S ∩ W ∪ C₀.core), ξ', fun i ↦ C' i.succ,
    ⟨hNy, hsy, hsuby⟩,
    F.isOpenMap_chartMap_prod _
      ((isOpen_interior.inter hs.isOpen).union (C₀.isOpen_core hs.smooth.continuousOn)),
    ?_, fun i ↦ ?_, fun q' hq' ↦ ?_⟩
  · rintro _ hq' ⟨q, hq, rfl⟩
    have hqx : inclPoint N q ∈ x.family.total := (hM.mem_total q).1 hq'.1
    by_cases hcube : q ∈ C₀.cube
    · obtain ⟨z, hz, rfl⟩ := hcube
      have hzs : z ∈ C₀.source := C₀.closure_subset hz
      have hcorez : C₀.point z ∈ C₀.core → z ∈ C₀.coords ×ˢ interior C₀.coreParams := fun h ↦
        show (z.1, z.2) ∈ _ by rw [← C₀.coord_chart z hzs]; exact h.2
      refine hM.isPositionedAt_point C₀ hs hN hι htime hlab hZ.isClosed (fun w hw ↦ (hZU hw).1)
        hZ0 hzs (fun hzw hc ↦ hgood z ⟨hzw, hc⟩ ?_) fun hzw hcr ↦ hpos _ hcr (hSO ?_)
      · exact hq.imp (fun hq ↦ ⟨hz, (interior_subset hq.1 : C₀.point z ∈ S)⟩)
          fun hq ↦ interior_subset (hcorez hq).2
      · exact interior_subset <| And.left <| hq.resolve_right fun hq ↦
          hzw ⟨(hcorez hq).1, C₀.coreParams_subset (interior_subset (hcorez hq).2)⟩
    · obtain ⟨hqS, hqSW⟩ : q ∈ interior S ∩ W := hq.resolve_right fun hq ↦ by
        obtain ⟨w, hw, rfl⟩ := (C₀.mem_core_iff hqx).1 hq
        exact hcube ⟨w, ⟨subset_closure hw.1,
          subset_closure (C₀.coreParams_subset (interior_subset hw.2))⟩, rfl⟩
      obtain ⟨h0, hl⟩ := hoff q hcube hqx
      have hqW : q ∈ W := hqSW
      have hqc : q ∈ criticalSet x N := hM.mem_criticalSet hN hs hqW hqx h0 hq'
      exact (hM.isPositionedAt_iff hN hs hqW hqx h0 fun hy ↦ hl hqx hy).2
        (hpos q hqc (hSO (interior_subset hqS)))
  · rw [Set.disjoint_left]
    rintro q' hq' ⟨z, hz, rfl⟩
    obtain ⟨q, hq, he⟩ := hcrity hq'
    obtain rfl : q = (C i.succ).point z := F.injective_chartMap_prod he
    exact hq.2 (mem_iUnion.2 ⟨i.succ, z, hz, rfl⟩)
  · obtain ⟨q, hq, rfl⟩ := hcrity hq'
    rcases hq.1 with hq | hq
    · exact .inl ⟨q, .inl hq, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      induction i using Fin.cases with
      | zero => exact .inl ⟨q, .inr hi, rfl⟩
      | succ i => exact .inr (mem_iUnion.2 ⟨i, hM.mem_core_cell (C i.succ) hi⟩)

/-- All cells of a covering are removed by a deformation fixing the boundary, tracked in any
open set around the family. -/
theorem exists_hasCellCovering_zero (hcore : Euclidean.Core (n + 1))
    {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L} (hι : ∀ a, κ (ι a) = a)
    {U₀ : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)} (hU₀ : IsOpen U₀) {j : ℕ}
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U₀) (h : HasCellCovering κ N j x) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation x y),
      G.FixesOver {s | ∃ i, s i = 0} ∧ IsTracked G N U₀ ∧ HasCellCovering κ N 0 y := by
  induction j generalizing x with
  | zero =>
    obtain ⟨_, _, _, _, hξ, -⟩ := id h
    obtain ⟨G, hG, htr⟩ := exists_deformation_refl_tracked hxU hξ.chartBound
    exact ⟨x, G, fun s _ ↦ hG s trivial, htr, h⟩
  | succ j ih =>
    obtain ⟨_, _, _, _, hξ, -⟩ := id h
    obtain ⟨y, G, hG, htr, hy⟩ := exists_hasCellCovering_step hcore hι hU₀ hxU h
    obtain ⟨z, H, hH, htrH, hz⟩ := ih htr.choose_spec.mem_last hy
    obtain ⟨K, htrK, -, hK⟩ := exists_concatenation_tracked G H htr htrH
    exact ⟨z, K, hK _ hG hH, htrK, hz⟩

/-- **Position at all parameters.** With the Euclidean core, a family with coordinates in position
over the boundary, injective on pieces of the critical points of each member inside, deforms,
fixing the boundary, to one in position at all its critical points. -/
theorem exists_deformation_positioned_of_coordinates (hcore : Euclidean.Core (n + 1))
    {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L} (hι : ∀ a, κ (ι a) = a)
    (hξ : IsCoordinates x W ξ)
    (hbd : ∀ q ∈ criticalSet x N, (∃ i, q.2 i = 0) → IsPositionedAt κ x ξ q)
    (hsep : HasInjectiveClusters x N ξ)
    {U₀ : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)} (hU₀ : IsOpen U₀)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U₀) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation x y), G.FixesOver {s | ∃ i, s i = 0} ∧
      IsTracked G N U₀ ∧
      ∃ (W' : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len))
        (ξ' : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ),
        IsCoordinates y W' ξ' ∧ ∀ q ∈ criticalSet y N, IsPositionedAt κ y ξ' q := by
  obtain ⟨j, hj⟩ := exists_hasCellCovering hξ hbd hsep
  obtain ⟨y, G, hG, htr, W', O, ξ', C, hy, -, hpos, -, hcov⟩ :=
    exists_hasCellCovering_zero hcore hι hU₀ hxU hj
  exact ⟨y, G, hG, htr, W', ξ', hy, fun q hq ↦
    hpos q hq ((hcov hq).resolve_right fun h ↦ (mem_iUnion.1 h).choose.elim0)⟩

/-- **Adapted data at all parameters.** With the Euclidean core, a family with coordinates in
position over the boundary, injective on pieces of the critical points of each member inside,
deforms, fixing the boundary, to one with adapted data at all its critical points. -/
theorem exists_deformation_adapted_of_coordinates (hcore : Euclidean.Core (n + 1))
    {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L} (hι : ∀ a, κ (ι a) = a)
    (hξ : IsCoordinates x W ξ)
    (hbd : ∀ q ∈ criticalSet x N, (∃ i, q.2 i = 0) → IsPositionedAt κ x ξ q)
    (hsep : HasInjectiveClusters x N ξ)
    {U₀ : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)} (hU₀ : IsOpen U₀)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U₀) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
      (G : CobordismLow.Tower.Deformation x y), G.FixesOver {s | ∃ i, s i = 0} ∧
      IsTracked G N U₀ ∧
      HasCriticalPointsIn (IsAdaptedData κ) y := by
  obtain ⟨y, G, hG, htr, W', ξ', hy, hpos⟩ :=
    exists_deformation_positioned_of_coordinates hcore hι hξ hbd hsep hU₀ hxU
  exact ⟨y, G, hG, htr, hy.hasCriticalPointsIn hpos isKernelDetermined_isAdaptedWith
    fun J hJ ↦ (isAdaptedData_ofJet_iff J).2 hJ.isAdapted⟩

end CobordismGeneral.FramedFunctions
