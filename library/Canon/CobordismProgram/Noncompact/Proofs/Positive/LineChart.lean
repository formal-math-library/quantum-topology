import Canon.CobordismProgram.Noncompact.Proofs.Positive.Data
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCoords
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.Existence
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Cover

/-!
# Two charts of positive lines at the critical points

A frame extension with two open sets: on the first the second vector is positive and killed by the
label, and on the second so is a marked vector, which agrees with the second vector up to a factor
on the overlap.  Away from the critical points with adapted labels and the second set, sheet boxes
in the first set cover the critical points.

## Main definitions

* `CobordismProgram.Noncompact.labelledInterior`: near these points all labels are adapted.
* `CobordismProgram.Noncompact.markedVector`: the vector marked by two functions.
* `CobordismProgram.Noncompact.IsLineChart`, `IsLineCovered`.

## Main results

* `CobordismProgram.Noncompact.exists_isLineCovered`: the cover by sheet boxes.
-/

open CategoryTheory Set Filter Metric Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismProgram.Noncompact

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- The points near which all critical points of the family have adapted labels. -/
def labelledInterior (x : StructuredFamily (fieldStructure labelType) m k b) (N : ℕ) :
    Set (Coords N × TopologicalSimplex b.len) :=
  {q | ∀ᶠ p in 𝓝 q, ∀ h : inclPoint N p ∈ x.family.total,
    IsCriticalIn IsLabelled x ⟨inclPoint N p, h⟩}

/-- The vector marked by two functions, in the coordinates of the frame. -/
def markedVector (slope slope' : Coords N × TopologicalSimplex b.len → ℝ)
    (q : Coords N × TopologicalSimplex b.len) : ℝ × ℝ :=
  (1 - slope q * slope' q, slope' q)

/-- An extension of the frame, a set on which the label kills the positive second vector and a
set on which it kills a positive marked vector, which is along the second one on the overlap. -/
structure IsLineChart (x : StructuredFamily (fieldStructure labelType) m k b)
    (W : Set (Coords N × TopologicalSimplex b.len))
    (f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N)
    (A O : Set (Coords N × TopologicalSimplex b.len))
    (slope slope' : Coords N × TopologicalSimplex b.len → ℝ) : Prop where
  chartBound : IsChartBound x.family N
  extension : IsFrameExtension x W f
  criticalSet_subset : criticalSet x N ⊆ W
  isOpen_fst : IsOpen A
  fst_subset : A ⊆ W
  isOpen_snd : IsOpen O
  smooth_slope : IsSmoothAlongFibres slope univ
  smooth_slope' : IsSmoothAlongFibres slope' univ
  second : ∀ q ∈ A, ∀ h : inclPoint N q ∈ x.family.total,
    (value x ⟨_, h⟩).2.2 = 0 ∧ 0 < orbitSecond f q
  marked : ∀ q ∈ O, ∀ h : inclPoint N q ∈ x.family.total,
    labelValue (value x ⟨_, h⟩).2 (markedVector slope slope' q) = 0 ∧
      IsCriticalIn (fun J ↦
        0 < J.hessian (markedVector slope slope' q) (markedVector slope slope' q)) x ⟨_, h⟩
  overlap : ∀ q ∈ A ∩ O, slope q * slope' q = 1

/-- Some chart of positive lines, whose second set is empty if so required, and some number of
sheet boxes in its first set cover the critical points without adapted labels outside the second
set. -/
def IsLineCovered (x : StructuredFamily (fieldStructure labelType) m k b) (N : ℕ) (onlyFst : Prop)
    (j : ℕ) : Prop :=
  ∃ (W : Set (Coords N × TopologicalSimplex b.len))
    (f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N)
    (A O : Set (Coords N × TopologicalSimplex b.len))
    (slope slope' : Coords N × TopologicalSimplex b.len → ℝ),
    IsLineChart x W f A O slope slope' ∧ (onlyFst → O = ∅) ∧
      ∃ B : Fin j → SheetBox x W f, (∀ i, ∀ p ∈ (B i).params, ∀ l, p l ≠ 0) ∧
        (∀ i, ∀ q ∈ ball 0 (B i).radius ×ˢ (B i).params, ((B i).chart q, q.2) ∈ A) ∧
        criticalSet x N ⊆ labelledInterior x N ∪ O ∪ ⋃ i, (B i).core

variable {x : StructuredFamily (fieldStructure labelType) m k b}

/-- The labelled interior is open. -/
theorem isOpen_labelledInterior : IsOpen (labelledInterior x N) :=
  isOpen_setOfPred_eventually_nhds

/-- Points at which the labels are adapted are in the labelled interior. -/
theorem mem_labelledInterior {q : Coords N × TopologicalSimplex b.len}
    (hq : inclPoint N q ∈ x.family.total) (h : IsCriticalIn IsLabelled x ⟨_, hq⟩) :
    q ∈ labelledInterior x N :=
  eventually_forall_isCriticalIn isOpenCondition_isLabelled hq h

variable {W : Set (Coords N × TopologicalSimplex b.len)}
  {f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N}
  {A O : Set (Coords N × TopologicalSimplex b.len)}
  {slope slope' : Coords N × TopologicalSimplex b.len → ℝ}

/-- **The cover.** Where the first set, the second one and the adapted labels cover the critical
points, and the labels over the boundary are adapted, finitely many sheet boxes in the first set
over parameters away from the boundary replace it. -/
theorem exists_isLineCovered (hA : IsLineChart x W f A O slope slope') {onlyFst : Prop}
    (hO : onlyFst → O = ∅)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ l, s l = 0) →
      HasCriticalPointsIn IsLabelled (atParam x s))
    (hcov : criticalSet x N ⊆ labelledInterior x N ∪ O ∪ A) :
    ∃ j, IsLineCovered x N onlyFst j := by
  classical
  let C := criticalSet x N \ (labelledInterior x N ∪ O)
  have hC : IsCompact C :=
    (isCompact_criticalSet hA.chartBound).diff (isOpen_labelledInterior.union hA.isOpen_snd)
  have hfA : IsFrameExtension x A f :=
    ⟨hA.isOpen_fst, hA.extension.2.1.mono hA.fst_subset,
      fun q hq ↦ hA.extension.2.2 q (hA.fst_subset hq)⟩
  have hbox : ∀ q : C, ∃ B : SheetBox x W f, (∀ p ∈ B.params, ∀ l, p l ≠ 0) ∧
      (∀ z ∈ ball 0 B.radius ×ˢ B.params, (B.chart z, z.2) ∈ A) ∧ q.1 ∈ B.core := by
    rintro ⟨q, hq, hq'⟩
    have hqA : q ∈ A := (hcov hq).resolve_left hq'
    have hint : ∀ l, q.2 l ≠ 0 := fun l hl ↦ hq' <| Or.inl <|
      mem_labelledInterior hq.1 (isCriticalIn_of_atParam (hbd _ ⟨l, by
        simpa [inclPoint_eq] using hl⟩))
    obtain ⟨B₀, hB₀, hqB₀⟩ := exists_orbitBox hA.chartBound hfA hq.1 hqA
      (U := {p : TopologicalSimplex b.len | ∀ l, p l ≠ 0})
      (by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun l ↦
          isOpen_ne_fun ((continuous_apply l).comp continuous_subtype_val) continuous_const) hint
    have h₂ := (hA.second q hqA hq.1).2
    obtain ⟨B, hBB, hqB⟩ := B₀.exists_sheetBox hfA hq hqB₀ h₂.ne' fun h ↦ absurd h h₂.not_gt
    let B' : SheetBox x W f :=
      { B with
        domain_subset := B.domain_subset.trans hA.fst_subset
        sign := B.sign
        sign_eq := B.sign_eq
        curved := B.curved
        label_ne_zero := B.label_ne_zero
        edges := B.edges }
    exact ⟨B', fun p hp ↦ hB₀ (hBB hp), fun z hz ↦ B.domain_subset (B.mem_domain z hz), hqB⟩
  choose B hB hBA hqB using hbox
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun q : C ↦ (B q).core)
    (fun q ↦ (B q).isOpen_core) fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hqB _⟩
  refine ⟨t.card, W, f, A, O, slope, slope', hA, hO, fun i ↦ B (t.equivFin.symm i).1,
    fun i ↦ hB _, fun i ↦ hBA _, fun q hq ↦ ?_⟩
  by_cases h : q ∈ labelledInterior x N ∪ O
  · exact Or.inl h
  · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (ht ⟨hq, h⟩)
    exact Or.inr (mem_iUnion.2 ⟨t.equivFin ⟨i, hi⟩, by simpa using hqi⟩)

/-- A line chart covered by no box has adapted labels at the critical points outside its second
set. -/
theorem IsLineCovered.subset {onlyFst : Prop} (h : IsLineCovered x N onlyFst 0) :
    ∃ (W : Set (Coords N × TopologicalSimplex b.len))
      (f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N)
      (A O : Set (Coords N × TopologicalSimplex b.len))
      (slope slope' : Coords N × TopologicalSimplex b.len → ℝ),
      IsLineChart x W f A O slope slope' ∧ (onlyFst → O = ∅) ∧
        criticalSet x N ⊆ labelledInterior x N ∪ O := by
  obtain ⟨W, f, A, O, slope, slope', hA, hO, B, -, -, hcov⟩ := h
  refine ⟨W, f, A, O, slope, slope', hA, hO, fun q hq ↦ (hcov hq).resolve_right fun h ↦ ?_⟩
  obtain ⟨i, -⟩ := mem_iUnion.1 h
  exact i.elim0

end CobordismProgram.Noncompact
