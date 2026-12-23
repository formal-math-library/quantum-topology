import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Cell
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Coordinates

/-!
# The Euclidean family read in a cell

In a cell of a straight map the last time and the covector of the label are a labelled family of
functions on coordinates and parameters, in the sense of the Euclidean core.  Its critical points
and their position are those of the members, and on the window it is a setting of the core when
the wall has no critical point.

## Main definitions

* `CobordismGeneral.FramedFunctions.StraightCell.label`: the covector of the label in a cell.

## Main results

* `CobordismGeneral.FramedFunctions.StraightCell.mem_criticalSet_iff`, `isPositionedAt_iff`: the
  critical points and their position in a cell.
* `CobordismGeneral.FramedFunctions.StraightCell.isSetting`: the window is a setting.
* `CobordismGeneral.FramedFunctions.eventually_isPositionedAt`: position is relatively open on
  the critical set.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound Move)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  {x y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}
  {W W' : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
  {ξ ξ' : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}

namespace StraightCell

variable (C : StraightCell x W ξ)

open Classical in
/-- The covector of the label read in a cell, zero off the members. -/
def label (κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ) : Euclidean.Label (n + 1) b.len := fun z ↦
  if h : inclPoint N (C.point z) ∈ x.family.total then κ (value x ⟨_, h⟩).2 else 0

/-- On the source the label is that of the point of the members. -/
theorem label_of_mem (κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    {z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len} (hz : z ∈ C.source) :
    C.label κ z = κ (value x ⟨_, C.mem_total z hz⟩).2 :=
  dif_pos (C.mem_total z hz)

/-- The time of a cell is smooth along fibres. -/
theorem isSmoothAlongFibres_time : IsSmoothAlongFibres C.time C.source :=
  C.toStraightBox.isSmoothAlongFibres_time

/-- The label of a cell is continuous. -/
theorem continuousOn_label {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hκ : Continuous κ) :
    ContinuousOn (C.label κ) C.source := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hv : Continuous fun p ↦ ((value x p) : (Fin (n + 1) → Ambient (n + 1)) × L) :=
    (x.str : TangentField (labelType (n + 1) L) x.family.total).continuous_value
  have hp : Continuous fun z : C.source ↦
      (⟨inclPoint N (C.point z.1), C.mem_total z.1 z.2⟩ : x.family.total) :=
    ((continuous_inclPoint N).comp
      (continuousOn_iff_continuous_domRestrict.1 C.continuousOn_point)).subtype_mk _
  exact (hκ.comp (hv.comp hp).snd).congr fun z ↦ (C.label_of_mem κ z.2).symm

variable (hξ : IsStraightMap (labelReading L) x W ξ) (hN : IsChartBound x.family N)
  {z : (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex b.len}

include hξ hN

/-- The critical points in a cell are those of the time. -/
theorem mem_criticalSet_iff (hz : z ∈ C.source) :
    C.point z ∈ criticalSet x N ↔ fibreDeriv C.time z = 0 :=
  C.toStraightBox.mem_criticalSet_iff hξ hN hz

/-- **Position in a cell** is position of the family read in it. -/
theorem isPositionedAt_iff (κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hz : z ∈ C.source) :
    IsPositionedAt κ x ξ (C.point z) ↔
      (fibreDeriv C.time z = 0 →
        Euclidean.IsPositionedAt C.time (C.label κ) (n + 1) z) := by
  rw [Euclidean.IsPositionedAt, C.label_of_mem κ hz]
  exact C.toStraightBox.isPositionedAt_iff hξ hN hz κ

/-- **The window is a setting** of the core when the wall has no critical point. -/
theorem isSetting {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hκ : Continuous κ)
    (hwall : Disjoint (criticalSet x N) C.wall) :
    Euclidean.IsSetting C.time (C.label κ) C.window C.params where
  isOpen := C.isOpen_window
  isOpen_params := C.isOpen_params
  interior_params s hs := C.ne_zero s (subset_closure hs)
  smooth := C.isSmoothAlongFibres_time.mono C.window_subset_source
  continuous_label := (C.continuousOn_label hκ).mono C.window_subset_source
  proper K hKO hK := by
    have hsub : closure C.coords ×ˢ K ⊆ C.source :=
      (prod_mono le_rfl (hKO.trans subset_closure)).trans C.closure_subset
    have he : Euclidean.criticalOn C.time C.window ∩ Prod.snd ⁻¹' K =
        (closure C.coords ×ˢ K) ∩ fibreDeriv C.time ⁻¹' {0} := by
      ext z
      refine ⟨fun ⟨⟨hzw, h0⟩, hzK⟩ ↦ ⟨⟨subset_closure hzw.1, hzK⟩, h0⟩,
        fun ⟨⟨hc, hzK⟩, h0⟩ ↦ ⟨⟨⟨?_, hKO hzK⟩, h0⟩, hzK⟩⟩
      by_contra hn
      refine Set.disjoint_left.1 hwall ((C.mem_criticalSet_iff hξ hN (hsub ⟨hc, hzK⟩)).2 h0)
        ⟨z, ⟨⟨hc, ?_⟩, subset_closure (hKO hzK)⟩, rfl⟩
      rwa [C.isOpen_coords.interior_eq]
    rw [he]
    have hc : IsCompact (closure C.coords ×ˢ K) := C.isCompact_closure_coords.prod hK
    exact hc.of_isClosed_subset (((C.isSmoothAlongFibres_time.fibreDeriv
      C.isOpen_source).continuousOn.mono hsub).preimage_isClosed_of_isClosed hc.isClosed
        isClosed_singleton) inter_subset_left

end StraightCell

set_option maxSynthPendingDepth 3 in
/-- **Position is open on the critical set.** Near a critical point in position all critical
points are in position. -/
theorem eventually_isPositionedAt (hξ : IsStraightMap (labelReading L) x W ξ)
    (hN : IsChartBound x.family N) {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hκ : Continuous κ)
    {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len} (hq : q ∈ criticalSet x N)
    (hqW : q ∈ W) (h : IsPositionedAt κ x ξ q) :
    ∀ᶠ p in 𝓝[criticalSet x N] q, IsPositionedAt κ x ξ p := by
  obtain ⟨B, -, hqB⟩ := exists_straightBox hN hξ hq.1 hqW isOpen_univ (mem_univ q)
  obtain ⟨hzq, hch⟩ := B.chart_coord q hqB hq.1
  have hpt : (B.chart (ξ q, q.2), q.2) = q := Prod.ext hch rfl
  -- the jets and covectors in the box
  let J : B.source → FlagJet (n + 1) := fun z ↦
    (fibreDeriv (fibreDeriv B.time) z, fibreDeriv (fibreDeriv (fibreDeriv B.time)) z,
      κ (value x ⟨_, B.mem_total z.1 z.2⟩).2)
  have hv : Continuous fun p ↦ ((value x p) : (Fin (n + 1) → Ambient (n + 1)) × L) :=
    (x.str : TangentField (labelType (n + 1) L) x.family.total).continuous_value
  have h₁ := B.isSmoothAlongFibres_time.fibreDeriv B.isOpen_source
  have h₂ := h₁.fibreDeriv B.isOpen_source
  have h₃ := h₂.fibreDeriv B.isOpen_source
  have hJ : Continuous J :=
    (continuousOn_iff_continuous_domRestrict.1 h₂.continuousOn).prodMk
      ((continuousOn_iff_continuous_domRestrict.1 h₃.continuousOn).prodMk
        (hκ.comp (hv.comp (((continuous_inclPoint N).comp
          (continuousOn_iff_continuous_domRestrict.1
            (B.isSmoothAlongFibres_chart.continuousOn.prodMk continuousOn_snd))).subtype_mk
              fun z ↦ B.mem_total z.1 z.2)).snd))
  -- an open set of coordinates on which critical points are positioned
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1
    ((isOpen_setOf_isInPosition (n := n + 1) (n + 1)).preimage hJ)
  have hmem : (ξ q, q.2) ∈ O := by
    have hd : fibreDeriv B.time (ξ q, q.2) = 0 :=
      (B.mem_criticalSet_iff hξ hN hzq).1 (hpt.symm ▸ hq)
    have := (B.isPositionedAt_iff hξ hN hzq κ).1 (hpt.symm ▸ h) hd
    exact (Set.ext_iff.1 hOeq ⟨_, hzq⟩).2 this
  have hlim : ∀ᶠ p in 𝓝 q, p ∈ B.domain ∧ (ξ p, p.2) ∈ O :=
    (B.isOpen_domain.eventually_mem hqB).and
      ((((hξ.smooth.continuousOn.continuousAt (hξ.isOpen.mem_nhds hqW)).prodMk
        continuousAt_snd) : ContinuousAt (fun p ↦ (ξ p, p.2)) q).eventually (hO.mem_nhds hmem))
  filter_upwards [hlim.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p ⟨hpB, hpO⟩ hp
  obtain ⟨hzp, hchp⟩ := B.chart_coord p hpB hp.1
  rw [← show (B.chart (ξ p, p.2), p.2) = p from Prod.ext hchp rfl]
  exact (B.isPositionedAt_iff hξ hN hzp κ).2 fun _ ↦ (Set.ext_iff.1 hOeq ⟨_, hzp⟩).1 hpO

end CobordismGeneral.FramedFunctions
