import Canon.CobordismGeneral.FramedFunctions.Proofs.Adapted
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Box
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCompact

/-!
# Coordinates near the critical points

Coordinates of a labelled family are a straight map whose domain contains the critical points of
the last time.  At a point the family is in position in them when, in a chart of the member in
which the map is a translation, the jets of the last time and the label are in position, should
the point be critical.  In a box this is position of the time read in the chart.

## Main definitions

* `CobordismGeneral.FramedFunctions.criticalSet x N`: the critical points in coordinates.
* `CobordismGeneral.FramedFunctions.IsCoordinates x W ξ`: coordinates near the critical points.
* `CobordismGeneral.FramedFunctions.IsPositionedAt κ x ξ q`: position in coordinates, the covector
  being read off the label by `κ`.
* `CobordismGeneral.FramedFunctions.HasInjectiveClusters x N ξ`: the critical points over each
  interior parameter split into clusters on which `ξ` is injective.
* `CobordismGeneral.FramedFunctions.StraightBox.time`: the last time in a box.

## Main results

* `CobordismGeneral.FramedFunctions.mem_criticalSet_iff`: critical points by the frame.
* `CobordismGeneral.FramedFunctions.StraightBox.mem_criticalSet_iff`,
  `StraightBox.isPositionedAt_iff`: both conditions in a box.
* `CobordismGeneral.FramedFunctions.IsCoordinates.hasCriticalPointsIn`: data in position at all
  critical points.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {D : FieldType (n + 1)}
  {L : Type} [TopologicalSpace L]

/-- The coordinates of the critical points of the last time on the members. -/
def criticalSet (x : StructuredFamily (fieldStructure D) m k b) (N : ℕ) :
    Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len) :=
  inclPoint N ⁻¹' criticalPoints x.family (Fin.last n)

section Critical

variable {x : StructuredFamily (fieldStructure D) m k b}

/-- The frame spans the tangent space of the member. -/
theorem span_frame_eq (R : FrameReading D) (p : x.family.total) :
    Submodule.span ℝ (range (R.frame (value x p))) = verticalTangent x.family.total p.1 :=
  span_eq_verticalTangent_of_isAdmissible x p
    (R.isAdmissible ((x.str : TangentField D x.family.total).isAdmissible p))

/-- The tangent space does not map onto the last time exactly where no vector of the frame has a
component there. -/
theorem mem_criticalPoints_iff_frame (R : FrameReading D) (p : x.family.total) :
    p.1 ∈ criticalPoints x.family (Fin.last n) ↔
      ∀ i, (R.frame (value x p) i).2 (Fin.last n) = 0 := by
  let τ : Ambient (n + 1) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
      (LinearMap.snd ℝ (ℕ → ℝ) _)
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨p.2, fun hs ↦ ?_⟩⟩
  · by_contra hi
    refine h.2 fun w ↦
      ⟨(w (Fin.last n) / (R.frame (value x p) i).2 (Fin.last n)) • R.frame (value x p) i, ?_,
        fun j hj ↦ ?_⟩
    · rw [← span_frame_eq R p]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    · obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hj
      exact div_mul_cancel₀ (w _) hi
  · obtain ⟨e, he, hew⟩ := hs fun _ ↦ 1
    rw [← span_frame_eq R p] at he
    exact one_ne_zero ((hew _ le_rfl).symm.trans
      ((Submodule.span_le (p := LinearMap.ker τ)).2 (range_subset_iff.2 h) he))

/-- The critical set by the frame. -/
theorem mem_criticalSet_iff (R : FrameReading D)
    {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len} :
    q ∈ criticalSet x N ↔ ∃ h : inclPoint N q ∈ x.family.total,
      ∀ i, (R.frame (value x ⟨_, h⟩) i).2 (Fin.last n) = 0 :=
  ⟨fun h ↦ ⟨h.1, (mem_criticalPoints_iff_frame R ⟨_, h.1⟩).1 h⟩,
    fun ⟨hq, h⟩ ↦ (mem_criticalPoints_iff_frame R ⟨_, hq⟩).2 h⟩

/-- The critical set is compact. -/
theorem isCompact_criticalSet (hN : IsChartBound x.family N) : IsCompact (criticalSet x N) := by
  have he : criticalSet x N = (fun p : Point (n + 1) b.len ↦ (projLinear (n + 1) N p.1, p.2)) ''
      criticalPoints x.family (Fin.last n) := by
    refine Subset.antisymm (fun q hq ↦ ⟨_, hq, ?_⟩) ?_
    · simp only [inclPoint_eq, projLinear_inclLinear]
    · rintro _ ⟨p, hp, rfl⟩
      change inclPoint N (projLinear (n + 1) N p.1, p.2) ∈ criticalPoints x.family (Fin.last n)
      rwa [inclPoint_projLinear (hN.zero p hp.1)]
  rw [he]
  exact (isCompact_criticalPoints x.family Fin.le_last).image
    (((projLinear (n + 1) N).continuous.comp continuous_fst).prodMk continuous_snd)

/-- Each critical point over an interior parameter lies in a compact part of its slice of the
critical set, with compact rest, on which the coordinates are injective. -/
def HasInjectiveClusters (x : StructuredFamily (fieldStructure D) m k b) (N : ℕ)
    (ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ) : Prop :=
  ∀ q ∈ criticalSet x N, (∀ i, q.2 i ≠ 0) → ∃ C, q ∈ C ∧ IsCompact C ∧
    C ⊆ criticalSet x N ∩ Prod.snd ⁻¹' {q.2} ∧
    IsCompact ((criticalSet x N ∩ Prod.snd ⁻¹' {q.2}) \ C) ∧ InjOn ξ C

end Critical

section Box

variable {R : FrameReading D} {x : StructuredFamily (fieldStructure D) m k b}
  {W : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
  {ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}

/-- The last time read in a box. -/
def StraightBox.time (B : StraightBox x W ξ)
    (z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len) : ℝ :=
  (B.chart z).2 (Fin.last n)

/-- The last time in a box is smooth along fibres. -/
theorem StraightBox.isSmoothAlongFibres_time (B : StraightBox x W ξ) :
    IsSmoothAlongFibres B.time (B.source) :=
  B.isSmoothAlongFibres_chart.comp_left ((ContinuousLinearMap.proj (R := ℝ) (Fin.last n)).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)))

/-- The partial derivatives of the last time in a box are components of the frame. -/
theorem StraightBox.fibreDeriv_time (B : StraightBox x W ξ) (hξ : IsStraightMap R x W ξ)
    (hN : IsChartBound x.family N) {z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len}
    (hz : z ∈ B.source) (i : Fin (n + 1)) :
    fibreDeriv B.time z (Pi.single i 1) =
      (R.frame (value x ⟨_, B.mem_total z hz⟩) i).2 (Fin.last n) := by
  let τ : Coords (n + 1) N →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (Fin.last n)).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ))
  have hd : fibreDeriv B.time z = τ.comp (fibreDeriv B.chart z) :=
    (τ.hasFDerivAt.comp z.1 (B.isSmoothAlongFibres_chart.hasFDerivAt hz)).fderiv
  rw [hd, ContinuousLinearMap.comp_apply, B.fibreDeriv_chart hξ hN hz i]
  rfl

/-- **Critical points in a box** are the critical points of the time. -/
theorem StraightBox.mem_criticalSet_iff (B : StraightBox x W ξ) (hξ : IsStraightMap R x W ξ)
    (hN : IsChartBound x.family N) {z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len}
    (hz : z ∈ B.source) :
    (B.chart z, z.2) ∈ criticalSet x N ↔ fibreDeriv B.time z = 0 := by
  rw [FramedFunctions.mem_criticalSet_iff R]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨B.mem_total z hz, fun i ↦ ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [pi_eq_sum_univ' w]
    simp [B.fibreDeriv_time hξ hN hz, h]
  · rw [← B.fibreDeriv_time hξ hN hz i, h]
    rfl

end Box

variable {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}
  {W : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
  {ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}

/-- Coordinates near the critical points: a straight map whose domain contains them. -/
structure IsCoordinates (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (W : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len))
    (ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ) : Prop where
  /-- The first coordinates are enough. -/
  chartBound : IsChartBound x.family N
  /-- The map is straight. -/
  straight : IsStraightMap (labelReading L) x W ξ
  /-- The domain contains the critical points. -/
  criticalSet_subset : criticalSet x N ⊆ W

/-- Should the point be critical, the jets of the last time in a chart in which the coordinates are
a translation are in position with the covector of the label. -/
def IsPositionedAt (κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ)
    (q : Coords (n + 1) N × Canon.TopologicalSimplex b.len) : Prop :=
  ∀ (h : inclPoint N q ∈ x.family.total) (c : (Fin (n + 1) → ℝ) → Ambient (n + 1)),
    IsFrameChart (fibre x.family.total (inclPoint N q).2) (inclPoint N q).1
      (value x ⟨_, h⟩).1 c →
    (∀ᶠ z in 𝓝 0, ξ (projLinear (n + 1) N (c z), q.2) = ξ q + z) →
    fderiv ℝ (fun z ↦ (c z).2 (Fin.last n)) 0 = 0 →
    IsInPosition (chartJet c (value x ⟨_, h⟩).2).1 (chartJet c (value x ⟨_, h⟩).2).2.1
      (κ (value x ⟨_, h⟩).2) (n + 1)

/-- The chart of a box around a point of it, in the ambient coordinates. -/
def StraightBox.frameChart (B : StraightBox x W ξ)
    (z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len) (w : Fin (n + 1) → ℝ) :
    Ambient (n + 1) :=
  inclLinear (n + 1) N (B.chart (z.1 + w, z.2))

section FrameChart

variable (B : StraightBox x W ξ) (hξ : IsStraightMap (labelReading L) x W ξ)
  (hN : IsChartBound x.family N) {z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len}
  (hz : z ∈ B.source)

include hz

/-- Near a point of a box the translated coordinates stay in it. -/
theorem StraightBox.eventually_add_mem :
    ∀ᶠ w in 𝓝 (0 : Fin (n + 1) → ℝ), (z.1 + w, z.2) ∈ B.source :=
  (((continuous_const.add continuous_id).prodMk continuous_const).tendsto' 0 z
    (by simp) : Tendsto (fun w : Fin (n + 1) → ℝ ↦ (z.1 + w, z.2)) (𝓝 0) (𝓝 z)).eventually
    (B.isOpen_source.mem_nhds hz)

/-- Along the chart of a box the coordinates are a translation. -/
theorem StraightBox.coord_frameChart :
    ∀ᶠ w in 𝓝 0, ξ (projLinear (n + 1) N (B.frameChart z w), z.2) = ξ (B.chart z, z.2) + w :=
  (B.eventually_add_mem hz).mono fun w hw ↦ by
    simp only [StraightBox.frameChart, projLinear_inclLinear, B.coord_chart _ hw,
      B.coord_chart z hz]

include hξ hN

/-- **The chart of a box is a frame chart.** -/
theorem StraightBox.isFrameChart :
    IsFrameChart (fibre x.family.total z.2) (inclLinear (n + 1) N (B.chart z))
      (value x ⟨_, B.mem_total z hz⟩).1 (B.frameChart z) := by
  have h0 : z.1 + (0 : Fin (n + 1) → ℝ) = z.1 := add_zero _
  have hd : HasFDerivAt (fun w ↦ B.chart (z.1 + w, z.2)) (fibreDeriv B.chart z) 0 := by
    have h := B.isSmoothAlongFibres_chart.hasFDerivAt hz
    rw [← h0] at h
    exact (HasFDerivAt.comp (g := fun e ↦ B.chart (e, z.2)) (0 : Fin (n + 1) → ℝ) h
      ((hasFDerivAt_id (0 : Fin (n + 1) → ℝ)).const_add z.1)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  have hs : ContDiffAt ℝ ∞ (fun w ↦ B.chart (z.1 + w, z.2)) 0 :=
    ContDiffAt.comp (g := fun e ↦ B.chart (e, z.2)) 0
      (h0.symm ▸ B.isSmoothAlongFibres_chart.1 z hz) (contDiffAt_const.add contDiffAt_id)
  have happ : ∀ (Φ : Coords (n + 1) N →L[ℝ] ℝ) (w : Fin (n + 1) → ℝ),
      Φ (fibreDeriv B.chart z w) =
        ∑ i, w i * Φ (frameVector (labelReading L) x N ⟨_, B.mem_total z hz⟩ i) := fun Φ w ↦ by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_sum, map_smul, B.fibreDeriv_chart hξ hN hz]
  have hincl : ∀ i, inclLinear (n + 1) N (frameVector (labelReading L) x N
      ⟨_, B.mem_total z hz⟩ i) = (value x ⟨_, B.mem_total z hz⟩).1 i := fun i ↦
    inclLinear_frameVector hN (B.mem_total z hz) i
  refine ⟨by simp [StraightBox.frameChart], (B.eventually_add_mem hz).mono fun w hw ↦ ?_,
    fun j ↦ ?_, ?_, fun j w ↦ ?_, fun w ↦ funext fun j ↦ ?_⟩
  · change (inclLinear (n + 1) N _, z.2) ∈ x.family.total
    exact inclPoint_eq (B.chart (z.1 + w, z.2), z.2) ▸ B.mem_total _ hw
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp
        (inclLinear (n + 1) N))).contDiff.contDiffAt).comp 0 hs
  · exact (((ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp
      (inclLinear (n + 1) N)).contDiff.contDiffAt).comp 0 hs
  · let Φ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp (inclLinear (n + 1) N))
    rw [show (fun ζ ↦ (B.frameChart z ζ).1 j) = Φ ∘ fun ζ ↦ B.chart (z.1 + ζ, z.2) from rfl,
      (Φ.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) hd).fderiv, ContinuousLinearMap.comp_apply, happ]
    simp [Φ, hincl]
  · let Ψ := (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp (inclLinear (n + 1) N)
    rw [show (fun ζ ↦ (B.frameChart z ζ).2) = Ψ ∘ fun ζ ↦ B.chart (z.1 + ζ, z.2) from rfl,
      (Ψ.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) hd).fderiv, ContinuousLinearMap.comp_apply]
    change ((ContinuousLinearMap.proj (R := ℝ) j).comp Ψ) (fibreDeriv B.chart z w) = _
    rw [happ]
    simp [Ψ, hincl, Finset.sum_apply]

/-- **Position in a box** is position of the time read in it. -/
theorem StraightBox.isPositionedAt_iff (κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    IsPositionedAt κ x ξ (B.chart z, z.2) ↔ (fibreDeriv B.time z = 0 →
      IsInPosition (fibreDeriv (fibreDeriv B.time) z)
        (fibreDeriv (fibreDeriv (fibreDeriv B.time)) z)
        (κ (value x ⟨_, B.mem_total z hz⟩).2) (n + 1)) := by
  -- derivatives of the translated time
  have h₁ : (fderiv ℝ fun w ↦ B.time (z.1 + w, z.2)) =
      fun w ↦ fibreDeriv B.time (z.1 + w, z.2) :=
    funext fun w ↦ fderiv_comp_add_left (f := fun e ↦ B.time (e, z.2)) (x := w) z.1
  have h₂ : (fderiv ℝ (fderiv ℝ fun w ↦ B.time (z.1 + w, z.2))) =
      fun w ↦ fibreDeriv (fibreDeriv B.time) (z.1 + w, z.2) := by
    rw [h₁]
    exact funext fun w ↦
      fderiv_comp_add_left (f := fun e ↦ fibreDeriv B.time (e, z.2)) (x := w) z.1
  have e₁ : fderiv ℝ (fun w ↦ B.time (z.1 + w, z.2)) 0 = fibreDeriv B.time z := by simp [h₁]
  have e₂ : fderiv ℝ (fderiv ℝ fun w ↦ B.time (z.1 + w, z.2)) 0 =
      fibreDeriv (fibreDeriv B.time) z := by simp [h₂]
  have e₃ : fderiv ℝ (fderiv ℝ (fderiv ℝ fun w ↦ B.time (z.1 + w, z.2))) 0 =
      fibreDeriv (fibreDeriv (fibreDeriv B.time)) z := by
    rw [h₂, fderiv_comp_add_left (f := fun e ↦ fibreDeriv (fibreDeriv B.time) (e, z.2))]
    simp [fibreDeriv]
  have hfst : (inclPoint N (B.chart z, z.2)).1 = inclLinear (n + 1) N (B.chart z) :=
    congrArg Prod.fst (inclPoint_eq _)
  constructor
  · intro h hcrit
    have hc := B.isFrameChart hξ hN hz
    have := h (B.mem_total z hz) (B.frameChart z)
      { hc with apply_zero := hc.apply_zero.trans hfst.symm } (B.coord_frameChart hz)
      (e₁.trans hcrit)
    exact e₂ ▸ e₃ ▸ this
  · intro h hq c hc htr hcrit
    -- near the centre the chart is that of the box
    have hlim : Tendsto (fun w ↦ (projLinear (n + 1) N (c w), z.2)) (𝓝 0)
        (𝓝 (B.chart z, z.2)) := by
      have h' := ((projLinear (n + 1) N).continuous.continuousAt.comp hc.continuousAt).prodMk
        (continuousAt_const (y := z.2))
      simp only [ContinuousAt, Function.comp_def, hc.apply_zero, hfst, projLinear_inclLinear] at h'
      exact h'
    have he : (fun w ↦ (c w).2 (Fin.last n)) =ᶠ[𝓝 0] fun w ↦ B.time (z.1 + w, z.2) := by
      filter_upwards [hc.eventually_mem, htr,
        hlim.eventually (B.isOpen_domain.mem_nhds (B.mem_domain z hz))] with w hw hξw hd
      have hp : inclPoint N (projLinear (n + 1) N (c w), z.2) = (c w, z.2) :=
        inclPoint_projLinear (p := ((c w, z.2) : Point (n + 1) b.len)) (hN.zero _ hw)
      have h' := (B.chart_coord _ hd (hp.symm ▸ hw)).2
      rw [hξw, B.coord_chart z hz] at h'
      change _ = (B.chart (z.1 + w, z.2)).2 (Fin.last n)
      rw [h']
      rfl
    have h' := h (e₁ ▸ he.fderiv_eq.symm.trans hcrit)
    rw [← e₂, ← e₃, ← he.fderiv.fderiv_eq, ← he.fderiv.fderiv.fderiv_eq] at h'
    exact h'

end FrameChart

/-- **Position at all critical points** puts the data in each kernel-determined condition which
position implies. -/
theorem IsCoordinates.hasCriticalPointsIn (hξ : IsCoordinates x W ξ)
    {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (h : ∀ q ∈ criticalSet x N, IsPositionedAt κ x ξ q)
    {Q : CriticalData (n + 1) L → Prop} (hQ : IsKernelDetermined Q)
    (hPQ : ∀ J : CriticalJet (n + 1) L, IsInPosition J.1 J.2.1 (κ J.2.2.2) (n + 1) → Q (ofJet J)) :
    HasCriticalPointsIn Q x := by
  intro p c hc hcrit
  let q : Coords (n + 1) N × Canon.TopologicalSimplex b.len :=
    (projLinear (n + 1) N p.1.1, p.1.2)
  have hq : inclPoint N q = p.1 := inclPoint_projLinear (hξ.chartBound.zero _ p.2)
  have hqc : q ∈ criticalSet x N := by
    change inclPoint N q ∈ criticalPoints x.family (Fin.last n)
    rw [hq]
    exact mem_criticalPoints_of_isFrameChart hc hcrit
  have hqW := hξ.criticalSet_subset hqc
  obtain ⟨B, -, hqB⟩ := exists_straightBox hξ.chartBound hξ.straight hqc.1 hqW
    isOpen_univ (mem_univ q)
  obtain ⟨hz, hch⟩ := B.chart_coord q hqB hqc.1
  have hc₀ := B.isFrameChart hξ.straight hξ.chartBound hz
  have hpt : (⟨_, B.mem_total _ hz⟩ : x.family.total) = p := Subtype.ext (by
    change inclPoint N (B.chart (ξ q, q.2), q.2) = p.1
    rw [hch]
    exact hq)
  rw [hpt, hch, show inclLinear (n + 1) N q.1 = p.1.1 from
    congrArg Prod.fst ((inclPoint_eq q).symm.trans hq)] at hc₀
  have hcrit₀ : fderiv ℝ (fun w ↦ (B.frameChart (ξ q, q.2) w).2 (Fin.last n)) 0 = 0 := by
    have ht : fibreDeriv B.time (ξ q, q.2) = 0 :=
      (B.mem_criticalSet_iff hξ.straight hξ.chartBound hz).1 (by rwa [hch])
    rw [← ht]
    exact (fderiv_comp_add_left (f := fun e ↦ B.time (e, q.2)) (x := 0) (ξ q)).trans (by
      simp [fibreDeriv])
  have hP : Q (criticalData (B.frameChart (ξ q, q.2)) (value x p).2) := by
    rw [criticalData_eq_ofJet hc₀.contDiffAt_snd]
    refine hPQ _ ?_
    have hval : value x ⟨_, hqc.1⟩ = value x p := congrArg (value x) (Subtype.ext hq)
    have h' := h q hqc hqc.1 (B.frameChart (ξ q, q.2))
    rw [hval, show (inclPoint N q).1 = p.1.1 from congrArg Prod.fst hq,
      show (inclPoint N q).2 = p.1.2 from congrArg Prod.snd hq] at h'
    exact h' hc₀ (by simpa [hch] using B.coord_frameChart hz) hcrit₀
  obtain ⟨X, d, -, hpX, hd, -, -, hind⟩ := exists_frameCharts x p
  have h₁ := hind ⟨p, hpX⟩ _ hc₀ hcrit₀ hQ.not
  have h₂ := hind ⟨p, hpX⟩ c hc hcrit hQ
  exact h₂.2 (by_contra fun hn ↦ h₁.2 hn hP)

end CobordismGeneral.FramedFunctions
