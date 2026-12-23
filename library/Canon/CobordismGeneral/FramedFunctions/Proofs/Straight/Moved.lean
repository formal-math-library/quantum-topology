import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Coordinates

/-!
# Straight maps and boxes after a move

A move carries a straight map along: the new map reads a moved point as the old one reads the
point under it, and takes the moved frame to the coordinate vectors.  Boxes move with it, keeping
their coordinates.  For small moves over a compact part of the box of times the critical points
stay near the old ones.

## Main definitions

* `CobordismGeneral.FramedFunctions.IsMovedStraight`: a family with the moved straight map.
* `CobordismGeneral.FramedFunctions.IsMovedStraight.box`: the moved boxes.

## Main results

* `CobordismGeneral.FramedFunctions.exists_isMovedStraight`: moved families have moved maps.
* `CobordismGeneral.FramedFunctions.exists_criticalSet_moved`: the critical points stay near.
* `CobordismGeneral.FramedFunctions.IsMovedStraight.isPositionedAt_iff`: position where the move
  does nothing.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound Move)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {b : SimplexCategory}

section Map

variable {k : Fin n → ℕ} {D : FieldType n} {R : FrameReading D}
  {x y : StructuredFamily (fieldStructure D) m k b}
  {W W' : Set (Coords n N × Canon.TopologicalSimplex b.len)}
  {ξ ξ' : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ}
  {F : Move n N (Canon.TopologicalSimplex b.len)}

/-- The family has the moved points, and the map reads them as the old map reads the points under
them, straight on the moved domain. -/
structure IsMovedStraight (R : FrameReading D) (F : Move n N (Canon.TopologicalSimplex b.len))
    (x : StructuredFamily (fieldStructure D) m k b)
    (W : Set (Coords n N × Canon.TopologicalSimplex b.len))
    (ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ)
    (y : StructuredFamily (fieldStructure D) m k b)
    (W' : Set (Coords n N × Canon.TopologicalSimplex b.len))
    (ξ' : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ) : Prop where
  /-- The first coordinates are enough. -/
  chartBound : IsChartBound y.family N
  /-- The map is straight. -/
  straight : IsStraightMap R y W' ξ'
  /-- The points of the family are the moved ones. -/
  mem_total : ∀ q, inclPoint N (F.chartMap q, q.2) ∈ y.family.total ↔
    inclPoint N q ∈ x.family.total
  /-- The domain is moved. -/
  mem_domain : ∀ q, (F.chartMap q, q.2) ∈ W' ↔ q ∈ W
  /-- The map is carried along. -/
  coord_eq : ∀ q, ξ' (F.chartMap q, q.2) = ξ q

/-- A moved family keeps its bound on the coordinates. -/
theorem isChartBound_moveFamily {σ : BordismFamily n m k b.len}
    {F : Move n N (Canon.TopologicalSimplex b.len)} (hF : F.Fits σ) :
    IsChartBound hF.moveFamily N where
  zero p hp j hj := F.zero_image hF.chart.zero p (by rwa [← hF.total_moveFamily]) j hj
  part β := F.isFibrewiseSubmanifold_image
    (fun p hp ↦ hF.chart.zero p (mem_iUnion.2 ⟨β, hp⟩)) (hF.chart.part β)
  total := by
    rw [hF.total_moveFamily]
    exact F.isFibrewiseSubmanifold_image hF.chart.zero hF.chart.total

/-- The moved points of the total space. -/
theorem inclPoint_chartMap_mem_iff (hF : F.Fits x.1)
    (q : Coords n N × Canon.TopologicalSimplex b.len) :
    inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF).family.total ↔
      inclPoint N q ∈ x.family.total := by
  change inclPoint N (F.chartMap q, q.2) ∈ hF.moveFamily.total ↔ _
  rw [hF.mem_total_moveFamily, ← F.apply_inclPoint,
    show F.apply (inclPoint N q) = F.homeo (inclPoint N q) from rfl, F.homeo.symm_apply_apply]

/-- The value at a moved point is the moved value. -/
theorem value_moveField (hF : F.Fits x.1) {q : Coords n N × Canon.TopologicalSimplex b.len}
    (h : inclPoint N q ∈ x.family.total)
    (h' : inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF).family.total) :
    value (Move.moveField x hF) ⟨_, h'⟩ =
      D.map (F.tangentMap (inclPoint N q)).toLinearMap (value x ⟨_, h⟩) := by
  have hold : hF.oldPoint ⟨_, h'⟩ = ⟨inclPoint N q, h⟩ :=
    Subtype.ext (F.homeo.symm_apply_eq.2 (F.apply_inclPoint q).symm)
  change D.map (F.tangentMap (hF.oldPoint ⟨_, h'⟩).1).toLinearMap
    (TangentField.value x.2 (hF.oldPoint ⟨_, h'⟩)) = _
  rw [hold]

/-- The frame at a moved point is the moved frame. -/
theorem frame_moveField (hN : IsChartBound x.family N) (hF : F.Fits x.1)
    {q : Coords n N × Canon.TopologicalSimplex b.len} (h : inclPoint N q ∈ x.family.total)
    (h' : inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF).family.total) (i : Fin n) :
    R.frame (value (Move.moveField x hF) ⟨_, h'⟩) i =
      inclLinear n N (frameVector R x N ⟨_, h⟩ i +
        fibreDeriv F.change q (frameVector R x N ⟨_, h⟩ i)) := by
  rw [value_moveField hF h h', R.frame_map, Function.comp_apply,
    ← inclLinear_frameVector hN h i]
  exact F.tangentMap_inclLinear q _

/-- **A straight map is carried along by a move**, also to a family which differs from the moved
one only away from the frame. -/
theorem exists_isMovedStraight (hξ : IsStraightMap R x W ξ) (hN : IsChartBound x.family N)
    (hF : F.Fits x.1) (hy : y.family = (Move.moveField x hF).family)
    (hv : ∀ p (hp : p ∈ y.family.total),
      R.frame (value y ⟨p, hp⟩) = R.frame (value (Move.moveField x hF) ⟨p, hy ▸ hp⟩)) :
    ∃ W' ξ', IsMovedStraight R F x W ξ y W' ξ' := by
  have : Nonempty (Canon.TopologicalSimplex b.len) := ⟨stdSimplex.vertex 0⟩
  obtain ⟨G, hGs, hGt, hG, hGsm⟩ := F.exists_chartHomeo
  let old : Coords n N × Canon.TopologicalSimplex b.len →
      Coords n N × Canon.TopologicalSimplex b.len := fun q ↦ ((G.symm q).1, q.2)
  have hold : ∀ q, old (F.chartMap q, q.2) = q := fun q ↦ by
    simp only [old]
    rw [← hG q, G.left_inv (hGs ▸ mem_univ q)]
  have holds : IsSmoothAlongFibres (fun q ↦ (old q).1) univ := hGt ▸ hGsm
  have hopen : IsOpen (old ⁻¹' W) :=
    hξ.isOpen.preimage ((continuousOn_univ.1 holds.continuousOn).prodMk continuous_snd)
  refine ⟨old ⁻¹' W, fun p ↦ ξ (old p), hy.symm ▸ isChartBound_moveFamily hF,
    ⟨hopen, hξ.smooth.comp (holds.mono (subset_univ _)) hopen hξ.isOpen fun _ hp ↦ hp, ?_⟩,
    fun q ↦ by rw [hy]; exact inclPoint_chartMap_mem_iff hF q,
    fun q ↦ by rw [mem_preimage, hold], fun q ↦ by simp only [hold]⟩
  intro p hp h i
  obtain ⟨q, hqp⟩ : ∃ q, (F.chartMap q, q.2) = p :=
    ⟨G.symm p, (hG _).symm.trans (G.right_inv (hGt ▸ mem_univ p))⟩
  subst hqp
  have hqW : q ∈ W := by rwa [mem_preimage, hold] at hp
  have h' : inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF).family.total := by
    rwa [← hy]
  have hq : inclPoint N q ∈ x.family.total := (inclPoint_chartMap_mem_iff hF q).1 h'
  have hframe : frameVector R y N ⟨_, h⟩ i =
      (ContinuousLinearMap.id ℝ (Coords n N) + fibreDeriv F.change q)
        (frameVector R x N ⟨_, hq⟩ i) := by
    rw [frameVector, hv _ h, frame_moveField hN hF hq h', projLinear_inclLinear]
    rfl
  have hd : fibreDeriv ξ q = (fibreDeriv (fun p ↦ ξ (old p)) (F.chartMap q, q.2)).comp
      (ContinuousLinearMap.id ℝ (Coords n N) + fibreDeriv F.change q) := by
    refine HasFDerivAt.unique (hξ.smooth.hasFDerivAt hqW) ?_
    refine (HasFDerivAt.comp (g := fun e ↦ ξ (old (e, q.2))) q.1
      ((hξ.smooth.comp (holds.mono (subset_univ _)) hopen hξ.isOpen fun _ hp ↦ hp).hasFDerivAt
        (q := (F.chartMap q, q.2)) hp) (F.hasFDerivAt_chartMap q)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun e ↦ by
      change ξ (e, q.2) = ξ (old (F.chartMap (e, q.2), q.2))
      rw [hold (e, q.2)]
  rw [hframe, ← ContinuousLinearMap.comp_apply, ← hd]
  exact hξ.fibreDeriv_frame q hqW hq i

/-- A box moves along, with the same coordinates. -/
def IsMovedStraight.box (hM : IsMovedStraight R F x W ξ y W' ξ') (B : StraightBox x W ξ) :
    StraightBox y W' ξ' where
  source := B.source
  isOpen_source := B.isOpen_source
  chart z := F.chartMap (B.chart z, z.2)
  domain := (fun q ↦ (F.chartMap q, q.2)) '' B.domain
  isOpen_domain := by
    have : Nonempty (Canon.TopologicalSimplex b.len) := ⟨stdSimplex.vertex 0⟩
    obtain ⟨G, hGs, -, hG, -⟩ := F.exists_chartHomeo
    rw [← funext hG]
    exact G.isOpen_image_of_subset_source B.isOpen_domain (hGs ▸ subset_univ _)
  domain_subset := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hM.mem_domain q).2 (B.domain_subset hq)
  isSmoothAlongFibres_chart := F.isSmoothAlongFibres_chartMap.comp B.isSmoothAlongFibres_chart
    B.isOpen_source isOpen_univ fun _ _ ↦ trivial
  mem_domain z hz := ⟨_, B.mem_domain z hz, rfl⟩
  mem_total z hz := (hM.mem_total (B.chart z, z.2)).2 (B.mem_total z hz)
  coord_chart z hz := (hM.coord_eq (B.chart z, z.2)).trans (B.coord_chart z hz)
  chart_coord := by
    rintro _ ⟨q, hq, rfl⟩ hy
    obtain ⟨h₁, h₂⟩ := B.chart_coord q hq ((hM.mem_total q).1 hy)
    refine ⟨by rwa [hM.coord_eq], ?_⟩
    change F.chartMap (B.chart (ξ' (F.chartMap q, q.2), q.2), q.2) = _
    rw [hM.coord_eq, h₂]

end Map

section Critical

variable {k : Fin (n + 1) → ℕ} {D : FieldType (n + 1)} {R : FrameReading D}
  {x y : StructuredFamily (fieldStructure D) m k b}
  {W W' : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
  {ξ ξ' : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}
  {F : Move (n + 1) N (Canon.TopologicalSimplex b.len)}

/-- The last time in a moved box. -/
theorem IsMovedStraight.time_box (hM : IsMovedStraight R F x W ξ y W' ξ') (B : StraightBox x W ξ)
    (z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len) :
    (hM.box B).time z = B.time z + (F.change (B.chart z, z.2)).2 (Fin.last n) :=
  rfl

/-- A change supported over a closed set of times and parameters has no derivative along fibres
at points over times outside it. -/
theorem fibreDeriv_eq_zero_of_notMem {g : Coords (n + 1) N × Canon.TopologicalSimplex b.len →
      Coords (n + 1) N} {K : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len)}
    (hK : IsClosed K) (hsupp : ∀ q, (q.1.2, q.2) ∉ K → g q = 0)
    {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len} (hq : (q.1.2, q.2) ∉ K) :
    fibreDeriv g q = 0 := by
  have hev : (fun e ↦ g (e, q.2)) =ᶠ[𝓝 q.1] fun _ ↦ 0 :=
    ((hK.preimage (continuous_snd.prodMk continuous_const :
      Continuous fun e : Coords (n + 1) N ↦ (e.2, q.2))).isOpen_compl.eventually_mem hq).mono
      fun e he ↦ hsupp (e, q.2) he
  exact hev.fderiv_eq.trans (fderiv_const_apply 0)

/-- **Critical points under small moves.** A move supported over a compact part of the box with
small derivative along fibres moves every critical point from a given neighbourhood of the
critical points. -/
theorem exists_criticalSet_moved (R : FrameReading D) (hN : IsChartBound x.family N)
    {U : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)} (hU : IsOpen U)
    (hcrit : criticalSet x N ⊆ U)
    {K : Set ((Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len)} (hK : IsCompact K)
    (hKbox : K ⊆ x.family.intervals.box) :
    ∃ η > 0, ∀ (F : Move (n + 1) N (Canon.TopologicalSimplex b.len)) (hF : F.Fits x.1),
      (∀ q, (q.1.2, q.2) ∉ K → F.change q = 0) → (∀ q, ‖fibreDeriv F.change q‖ < η) →
      ∀ q' ∈ criticalSet (Move.moveField x hF) N, ∃ q ∈ U, (F.chartMap q, q.2) = q' := by
  let co : Point (n + 1) b.len → Coords (n + 1) N × Canon.TopologicalSimplex b.len := fun p ↦
    (projLinear (n + 1) N p.1, p.2)
  have hco : Continuous co :=
    ((projLinear (n + 1) N).continuous.comp continuous_fst).prodMk continuous_snd
  let C : Set x.family.total :=
    Subtype.val ⁻¹' (x.family.total ∩ timeParam ⁻¹' K ∩ (co ⁻¹' U)ᶜ)
  have hC : IsCompact C := Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((x.family.isBordismFamily_total.proper K hK hKbox).inter_right
      (hU.preimage hco).isClosed_compl) fun p hp ↦ ⟨⟨p, hp.1.1⟩, rfl⟩
  let v : Fin (n + 1) → x.family.total → Ambient (n + 1) := fun i p ↦ R.frame (value x p) i
  let g : Fin (n + 1) →
      (Coords (n + 1) N →L[ℝ] Coords (n + 1) N) × x.family.total → ℝ := fun i z ↦
    (v i z.2).2 (Fin.last n) + (z.1 (projLinear (n + 1) N (v i z.2))).2 (Fin.last n)
  have hg : ∀ i, Continuous (g i) := fun i ↦ by
    have hv : Continuous fun z : (Coords (n + 1) N →L[ℝ] Coords (n + 1) N) × x.family.total ↦
        v i z.2 :=
      ((continuous_apply i).comp (R.continuous_frame.comp
        (x.str : TangentField D x.family.total).continuous_value)).comp continuous_snd
    exact ((continuous_apply _).comp (continuous_snd.comp hv)).add
      ((continuous_apply _).comp (continuous_snd.comp
        (continuous_fst.clm_apply ((projLinear (n + 1) N).continuous.comp hv))))
  have hfar : ∀ p ∈ C, ∀ᶠ z in 𝓝 ((0 : Coords (n + 1) N →L[ℝ] Coords (n + 1) N), p),
      ∃ i, g i z ≠ 0 := fun p hp ↦ by
    have e : inclPoint N (co p.1) = p.1 := inclPoint_projLinear (hN.zero _ p.2)
    obtain ⟨i, hi⟩ : ∃ i, (R.frame (value x p) i).2 (Fin.last n) ≠ 0 := by
      refine not_forall.1 fun h ↦ hp.2 (hcrit ?_)
      change inclPoint N (co p.1) ∈ CobordismLow.DimensionTwo.criticalPoints x.family (Fin.last n)
      rw [e]
      exact (mem_criticalPoints_iff_frame R p).2 h
    have h0 : g i ((0 : Coords (n + 1) N →L[ℝ] Coords (n + 1) N), p) =
        (R.frame (value x p) i).2 (Fin.last n) := by simp [g, v]
    exact ((isOpen_ne_fun (hg i) continuous_const).eventually_mem
      (show g i ((0 : Coords (n + 1) N →L[ℝ] Coords (n + 1) N), p) ≠ 0 by rw [h0]; exact hi)).mono
        fun z hz ↦ ⟨i, hz⟩
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (hC.eventually_forall_of_forall_eventually
    (P := fun L p ↦ ∃ i, g i (L, p) ≠ 0) hfar)
  refine ⟨η, hη, fun F hF hsupp hsmall q' hq' ↦ ?_⟩
  obtain ⟨h', hfr⟩ := (mem_criticalSet_iff R).1 hq'
  obtain ⟨p, hp, hpq⟩ := (hF.total_moveFamily ▸ h' : inclPoint N q' ∈ F.apply '' x.family.total)
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN.zero p hp)
  rw [F.apply_inclPoint] at hpq
  obtain rfl := inclPoint_injective hpq
  refine ⟨q, by_contra fun hqU ↦ ?_, rfl⟩
  have hzero : ∀ i, (R.frame (value x ⟨_, hp⟩) i).2 (Fin.last n) +
      (fibreDeriv F.change q (projLinear (n + 1) N (R.frame (value x ⟨_, hp⟩) i))).2 (Fin.last n) =
        0 := fun i ↦ by
    have h := hfr i
    rw [frame_moveField hN hF hp h', map_add] at h
    rw [← inclLinear_frameVector hN hp i, projLinear_inclLinear]
    exact h
  by_cases hqK : (q.1.2, q.2) ∈ K
  · have e : co (inclPoint N q) = q := by simp [co, inclPoint_eq, projLinear_inclLinear]
    obtain ⟨i, hi⟩ := hη' (y := fibreDeriv F.change q) (by simpa using hsmall q)
      ⟨inclPoint N q, hp⟩
      ⟨⟨hp, by simpa [timeParam, inclPoint_eq, inclLinear] using hqK⟩, fun hU' ↦ hqU (e ▸ hU')⟩
    exact hi (hzero i)
  · refine hqU (hcrit ((mem_criticalSet_iff R).2 ⟨hp, fun i ↦ ?_⟩))
    simpa [fibreDeriv_eq_zero_of_notMem hK.isClosed hsupp hqK] using hzero i

end Critical

section Position

variable {k : Fin (n + 1) → ℕ} {L : Type} [TopologicalSpace L]
  {x y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}
  {W W' : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
  {ξ ξ' : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}
  {F : Move (n + 1) N (Canon.TopologicalSimplex b.len)}

/-- **Position where nothing changes.** Where a move does nothing near a point along its member
and the label is kept, the moved point is critical or positioned when the point is. -/
theorem IsMovedStraight.isPositionedAt_iff (hM : IsMovedStraight (labelReading L) F x W ξ y W' ξ')
    (hN : IsChartBound x.family N) (hξ : IsStraightMap (labelReading L) x W ξ)
    {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len} (hqW : q ∈ W)
    (hx : inclPoint N q ∈ x.family.total) (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0)
    (hlab : ∀ hy, (value y ⟨inclPoint N (F.chartMap q, q.2), hy⟩).2 = (value x ⟨_, hx⟩).2) :
    IsPositionedAt κ y ξ' (F.chartMap q, q.2) ↔ IsPositionedAt κ x ξ q := by
  obtain ⟨B, -, hqB⟩ := exists_straightBox hN hξ hx hqW isOpen_univ (mem_univ q)
  obtain ⟨hz, hch⟩ := B.chart_coord q hqB hx
  have hq : q = (B.chart (ξ q, q.2), q.2) := Prod.ext hch.symm rfl
  have hev : (fun w ↦ (hM.box B).time (w, q.2)) =ᶠ[𝓝 (ξ q)] fun w ↦ B.time (w, q.2) := by
    have hc : ContinuousAt (fun w ↦ B.chart (w, q.2)) (ξ q) :=
      (B.isSmoothAlongFibres_chart.continuousOn.continuousAt (B.isOpen_source.mem_nhds hz)).comp'
        (x := ξ q) (f := fun w ↦ (w, q.2)) (Continuous.prodMk_left q.2).continuousAt
    filter_upwards [hc.eventually (hch.symm ▸ h0)] with w hw
    simp [hM.time_box, hw]
  have e₁ : fibreDeriv (hM.box B).time (ξ q, q.2) = fibreDeriv B.time (ξ q, q.2) := hev.fderiv_eq
  have e₂ : fibreDeriv (fibreDeriv (hM.box B).time) (ξ q, q.2) =
      fibreDeriv (fibreDeriv B.time) (ξ q, q.2) := hev.fderiv.fderiv_eq
  have e₃ : fibreDeriv (fibreDeriv (fibreDeriv (hM.box B).time)) (ξ q, q.2) =
      fibreDeriv (fibreDeriv (fibreDeriv B.time)) (ξ q, q.2) := hev.fderiv.fderiv.fderiv_eq
  have hy : (⟨_, (hM.box B).mem_total _ hz⟩ : y.family.total) =
      ⟨inclPoint N (F.chartMap q, q.2), (hM.mem_total q).2 hx⟩ :=
    Subtype.ext (show inclPoint N (F.chartMap (B.chart (ξ q, q.2), q.2), q.2) = _ by rw [← hq])
  have hx' : (⟨_, B.mem_total _ hz⟩ : x.family.total) = ⟨inclPoint N q, hx⟩ :=
    Subtype.ext (show inclPoint N (B.chart (ξ q, q.2), q.2) = _ by rw [← hq])
  have h₁ := (hM.box B).isPositionedAt_iff hM.straight hM.chartBound hz κ
  have h₂ := B.isPositionedAt_iff hξ hN hz κ
  rw [hy, hlab, e₁, e₂, e₃, show ((hM.box B).chart (ξ q, q.2), (ξ q, q.2).2) =
    (F.chartMap q, q.2) from (by
      change (F.chartMap (B.chart (ξ q, q.2), q.2), q.2) = _
      rw [← hq])] at h₁
  rw [hx', show (B.chart (ξ q, q.2), (ξ q, q.2).2) = q from hq.symm] at h₂
  exact h₁.trans h₂.symm

end Position

end CobordismGeneral.FramedFunctions
