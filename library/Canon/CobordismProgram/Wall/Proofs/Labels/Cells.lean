import Canon.CobordismGeneral.FramedFunctions.Proofs.Globalisation
import Canon.CobordismProgram.Wall.Proofs.Labels.BoxMove

/-!
# From coordinates on the wall to adapted critical data at every parameter

A family with a wall, whose wall has coordinates near its critical points, in position over the
boundary of the simplex of parameters and injective on compact pieces of the critical points of
each member inside, deforms through families with a wall, fixing the boundary, to one whose wall
has adapted data at all its critical points.  In one cell of the wall after another the Euclidean
core is carried out by a change of the time and the labels of the wall, made in the family.

## Main results

* `CobordismProgram.Wall.exists_wallCovering_step`: one cell is removed.
* `CobordismProgram.Wall.exists_deformation_adapted`: the deformation.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType HasCriticalPointsIn)
open CobordismGeneral.FramedFunctions
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Deformation)
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

variable {n m N : ℕ} {k : Fin (n + 2) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  [AddCommGroup L] [Module ℝ L] [ContinuousSMul ℝ L] [ContinuousAdd L] [TietzeExtension.{0} L]
  {x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b}
  {κ : L →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ} {ι : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] L}

/-- **One cell of a covering of the wall is removed** by a deformation through families with a
wall fixing the boundary, given the Euclidean core. -/
theorem exists_wallCovering_step (hcore : Euclidean.Core (n + 1)) (hι : ∀ a, κ (ι a) = a) {j : ℕ}
    (hx : IsWalled x) (hN : IsChartBound x.family (N + 1))
    (h : HasCellCovering κ (N + 1) (j + 1) (wallFamily hx)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (hy : IsWalled y)
      (G : Deformation x y), G.FixesOver {s | ∃ i, s i = 0} ∧ G.KeepsOver IsWalled univ ∧
        IsChartBound y.family (N + 1) ∧ HasCellCovering κ (N + 1) j (wallFamily hy) := by
  obtain ⟨W, O, ξ, C, hξ, hO, hpos, hwall, hcov⟩ := h
  obtain ⟨hNw, hs, hsub⟩ := hξ
  let C₀ := C 0
  -- a compact part of the positioned set
  have hcores : IsOpen (⋃ i, (C i).core) :=
    isOpen_iUnion fun i ↦ (C i).isOpen_core hs.smooth.continuousOn
  obtain ⟨S, hS, hSint, hSO⟩ := exists_compact_between
    ((isCompact_criticalSet hNw).diff hcores) hO fun q hq ↦ (hcov hq.1).resolve_right hq.2
  obtain ⟨hT, hTpos⟩ := C₀.isClosed_and_isPositionedAt hs hNw (κ := κ) hS.isClosed
    fun q hq hqS ↦ hpos q hq (hSO hqS)
  let U := ((interior S ∩ W) ∪ ⋃ i, (C i).core) \ ⋃ i, (C i).wall
  have hUc : criticalSet (wallFamily hx) (N + 1) ⊆ U := fun q hq ↦
    ⟨(em (q ∈ ⋃ i, (C i).core)).elim .inr fun hn ↦ .inl ⟨hSint ⟨hq, hn⟩, hsub hq⟩,
      fun h ↦ (mem_iUnion.1 h).elim fun i hi ↦ Set.disjoint_left.1 (hwall i) hq hi⟩
  obtain ⟨ε, hε, hmove⟩ := exists_wallBoxMove hx hN ⟨hNw, hs, hsub⟩ C₀.toStraightBox
    (((isOpen_interior.inter hs.isOpen).union hcores).sdiff
      (isClosed_iUnion_of_finite fun i ↦ (C i).isCompact_wall.isClosed)) hUc
    (C₀.isCompact_closure_coords.prod isClosed_closure.isCompact) C₀.closure_subset
    fun z hz ↦ C₀.ne_zero _ hz.2
  -- the core in the cell
  obtain ⟨h, dω, hch, hgood⟩ := hcore _ _ _ _ _ (C₀.isSetting hs hNw κ.continuous (hwall 0)) _ hT
    hTpos C₀.coreParams C₀.isCompact_coreParams C₀.coreParams_subset ε hε
  obtain ⟨Z, hZ, hZU, hZ0⟩ := hch.exists_support
  have hsupp : ∀ z ∉ closure C₀.coords ×ˢ closure C₀.params, z ∉ Z := fun z hz h ↦
    hz ⟨subset_closure (hZU h).1.1, subset_closure (hZU h).1.2⟩
  obtain ⟨y, hy, G, F, W', ξ', hM, hG, hG', hN', ⟨hNy, hsy, hsuby⟩, hcrity, htime, hlab, hoff⟩ :=
    hmove h hch.smooth (fun z hz ↦ (hZ0 z (hsupp z hz)).1) hch.small (ι ∘ dω)
      (ι.continuous.comp hch.continuous_label).continuousOn
      fun z hz ↦ by simp [(hZ0 z (hsupp z hz)).2]
  let im : Coords (n + 1) (N + 1) × TopologicalSimplex b.len →
      Coords (n + 1) (N + 1) × TopologicalSimplex b.len := fun q ↦ (F.chartMap q, q.2)
  refine ⟨y, hy, G, hG, hG', hN', W', im '' (interior S ∩ W ∪ C₀.core), ξ',
    fun i ↦ hM.cell (C i.succ), ⟨hNy, hsy, hsuby⟩,
    F.isOpenMap_chartMap_prod _
      ((isOpen_interior.inter hs.isOpen).union (C₀.isOpen_core hs.smooth.continuousOn)),
    ?_, fun i ↦ ?_, fun q' hq' ↦ ?_⟩
  · rintro _ hq' ⟨q, hq, rfl⟩
    have hqx : inclPoint (N + 1) q ∈ (wallFamily hx).family.total := (hM.mem_total q).1 hq'.1
    by_cases hcube : q ∈ C₀.cube
    · obtain ⟨z, hz, rfl⟩ := hcube
      have hzs : z ∈ C₀.source := C₀.closure_subset hz
      have hcorez : C₀.point z ∈ C₀.core → z ∈ C₀.coords ×ˢ interior C₀.coreParams := fun h ↦
        show (z.1, z.2) ∈ _ by rw [← C₀.coord_chart z hzs]; exact h.2
      refine (hM.isPositionedAt_cell C₀ hι htime hlab hzs).2 fun hc ↦ ?_
      by_cases hzw : z ∈ C₀.window
      · refine hgood z ⟨hzw, hc⟩ ?_
        rcases hq with hq | hq
        · exact .inl ⟨hz, (interior_subset hq.1 : C₀.point z ∈ S)⟩
        · exact .inr (interior_subset (hcorez hq).2)
      · -- outside the support nothing changes
        have hzZ : z ∉ Z := fun h ↦ hzw (hZU h).1
        have hzS : C₀.point z ∈ interior S := And.left <| hq.resolve_right fun hq ↦
          hzw ⟨(hcorez hq).1, C₀.coreParams_subset (interior_subset (hcorez hq).2)⟩
        exact C₀.isPositionedAt_add hs hNw hzs
          ((hZ.isClosed.isOpen_compl.eventually_mem hzZ).mono fun w hw ↦ (hZ0 w hw).1)
          (hZ0 z hzZ).2 (fun hcr ↦ hpos _ hcr (hSO (interior_subset hzS))) hc
    · obtain ⟨hqS, hqW⟩ : q ∈ interior S ∩ W := hq.resolve_right fun hq ↦ by
        obtain ⟨w, hw, rfl⟩ := (C₀.mem_core_iff hqx).1 hq
        exact hcube ⟨w, ⟨subset_closure hw.1,
          subset_closure (C₀.coreParams_subset (interior_subset hw.2))⟩, rfl⟩
      obtain ⟨h0, hl⟩ := hoff q hcube hqx
      exact (hM.isPositionedAt_iff hNw hs hqW hqx h0 fun hy ↦ hl hqx hy).2
        (hpos q (hM.mem_criticalSet hNw hs hqW hqx h0 hq') (hSO (interior_subset hqS)))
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

/-- **Adapted data on the wall at all parameters.** With the Euclidean core, a family with a wall
whose wall has coordinates, in position over the boundary and injective on pieces of the critical
points of each member inside, deforms through families with a wall, fixing the boundary, to one
whose wall has adapted data at all its critical points. -/
theorem exists_deformation_adapted (hcore : Euclidean.Core (n + 1)) (hι : ∀ a, κ (ι a) = a)
    (hx : IsWalled x) (hN : IsChartBound x.family (N + 1))
    {W : Set (Coords (n + 1) (N + 1) × TopologicalSimplex b.len)}
    {ξ : Coords (n + 1) (N + 1) × TopologicalSimplex b.len → Fin (n + 1) → ℝ}
    (hξ : IsCoordinates (wallFamily hx) W ξ)
    (hbd : ∀ q ∈ criticalSet (wallFamily hx) (N + 1), (∃ i, q.2 i = 0) →
      IsPositionedAt κ (wallFamily hx) ξ q)
    (hsep : ∀ q ∈ criticalSet (wallFamily hx) (N + 1), (∀ i, q.2 i ≠ 0) → ∃ C, q ∈ C ∧
      IsCompact C ∧ C ⊆ criticalSet (wallFamily hx) (N + 1) ∩ Prod.snd ⁻¹' {q.2} ∧
      IsCompact ((criticalSet (wallFamily hx) (N + 1) ∩ Prod.snd ⁻¹' {q.2}) \ C) ∧ InjOn ξ C) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (hy : IsWalled y)
      (G : Deformation x y), G.FixesOver {s | ∃ i, s i = 0} ∧ G.KeepsOver IsWalled univ ∧
        HasCriticalPointsIn (IsAdaptedData κ) (wallFamily hy) := by
  suffices ∀ (j : ℕ) (x : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b)
      (hx : IsWalled x), IsChartBound x.family (N + 1) →
      HasCellCovering κ (N + 1) j (wallFamily hx) →
        ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (hy : IsWalled y)
          (G : Deformation x y), G.FixesOver {s | ∃ i, s i = 0} ∧ G.KeepsOver IsWalled univ ∧
            HasCellCovering κ (N + 1) 0 (wallFamily hy) by
    obtain ⟨j, hj⟩ := exists_hasCellCovering hξ hbd hsep
    obtain ⟨y, hy, G, hG, hG', W', O, ξ', C, hy', -, hpos, -, hcov⟩ := this j x hx hN hj
    exact ⟨y, hy, G, hG, hG', hy'.hasCriticalPointsIn
      (fun q hq ↦ hpos q hq ((hcov hq).resolve_right fun h ↦ (mem_iUnion.1 h).choose.elim0))
      isKernelDetermined_isAdaptedWith fun J hJ ↦ (isAdaptedData_ofJet_iff J).2 hJ.isAdapted⟩
  intro j
  induction j with
  | zero =>
    intro x hx _ h
    obtain ⟨G, hG⟩ := CobordismLow.Tower.exists_deformation_refl x
    exact ⟨x, hx, G, fun s _ ↦ hG s trivial,
      hG.keepsOver fun s _ ↦ hx.pullField (ContinuousMap.const _ s), h⟩
  | succ j ih =>
    intro x hx hN h
    obtain ⟨y, hy, G, hG, hG', hN', hj⟩ := exists_wallCovering_step hcore hι hx hN h
    obtain ⟨z, hz, H, hH, hH', h0⟩ := ih y hy hN' hj
    obtain ⟨K, hK, hK'⟩ := exists_concatenation_walled hG hG' hH hH'
    exact ⟨z, hz, K, hK, hK', h0⟩

end CobordismProgram.Wall
