import Canon.CobordismProgram.Wall.Proofs.Continuous.Comparison
import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.ClosedTimes

/-!
# A closed framed curve as a family in two times

A framed bordism of dimension two which is a closed curve is, at a point, a family in two times
none of whose points lies over a cut of the first time.

## Main definitions

* `HigherFusion.Sheets.cellCurve`: the family of a framed bordism at the level of a curve.

## Main results

* `HigherFusion.Sheets.isClosedCurve_cellCurve`: for a closed cell it is a closed curve.
* `HigherFusion.Sheets.mem_cell_iff_cellCurve`: the triples of the bordism from the family.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open CobordismLow (Opens.value)
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {K : Fin 2 → SimplexCategory} (hK : ∀ i, (![1, 0] : Fin 2 → ℕ) i = (K i).len)

/-- The numbers of steps of a curve read at the level of a bordism. -/
def curveSteps (i : Fin 2) : Fin ((![1, 0] : Fin 2 → ℕ) i + 1) →o Fin ((K i).len + 1) :=
  ⟨Fin.cast (congrArg (· + 1) (hK i)), fun _ _ h ↦ h⟩

variable (q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op K)) _⦋0⦌)

/-- The family of a framed bordism at the level of a curve. -/
def cellCurve : StructuredFamily (fieldStructure (frameType 2 2)) 1 ![1, 0] ⦋0⦌ :=
  StructuredFamily.reindex
    (⟨(FramedTuple.toOfDim (a := ⦋0⦌) q).family,
      Framing.toTangentField (FramedTuple.toOfDim (a := ⦋0⦌) q).str⟩ :
        StructuredFamily (fieldStructure (frameType 2 2)) 1 (fun i ↦ (K i).len) ⦋0⦌)
    some (curveSteps hK) (𝟙 ⦋0⦌)

/-- The intervals of the family are those of the bordism. -/
theorem intervals_cellCurve (i : Fin 2) (j : Fin ((![1, 0] : Fin 2 → ℕ) i + 1)) :
    ((cellCurve hK q).family.intervals i).lo j default =
        (q.1.1 i).a (curveSteps hK i j) (ExtSimplex.vertex 0) ∧
      ((cellCurve hK q).family.intervals i).hi j default =
        (q.1.1 i).b (curveSteps hK i j) (ExtSimplex.vertex 0) :=
  ⟨congrArg ((q.1.1 i).a _) (Subsingleton.elim _ _),
    congrArg ((q.1.1 i).b _) (Subsingleton.elim _ _)⟩

/-- The box of the family is that of the bordism. -/
theorem box_cellCurve :
    (cellCurve hK q).family.intervals.box =
      (FramedTuple.toOfDim (a := ⦋0⦌) q).family.intervals.box := by
  ext x
  refine forall_congr' fun i ↦ ?_
  have h₁ : curveSteps hK i (Fin.last _) = Fin.last (K i).len :=
    Fin.ext (hK i)
  have h₀ : curveSteps hK i 0 = 0 := Fin.ext rfl
  have hs : TopologicalSimplex.map (𝟙 ⦋0⦌) x.2 = x.2 :=
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  show x.1 i ∈ Ioo
      (((FramedTuple.toOfDim (a := ⦋0⦌) q).family.intervals i).lo (curveSteps hK i 0)
        (TopologicalSimplex.map (𝟙 ⦋0⦌) x.2))
      (((FramedTuple.toOfDim (a := ⦋0⦌) q).family.intervals i).hi (curveSteps hK i (Fin.last _))
        (TopologicalSimplex.map (𝟙 ⦋0⦌) x.2)) ↔ _
  rw [h₀, h₁, hs]

/-- **The triples of the bordism** lie over the points of the family, with the combinations of
its vectors there. -/
theorem mem_cell_iff_cellCurve
    (z : GraphInf (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0) :
    z ∈ q.1.2 0 ↔
      ∃ hp : (((z.1.1.1, z.1.1.2.1), default) : Point 2 0) ∈ (cellCurve hK q).family.total,
        z.1.2 = ∑ j, (z.2.2 : EuclideanSpace ℝ (Fin 2)) j •
          Opens.value (cellCurve hK q) ⟨_, hp⟩ j := by
  let σ := FramedTuple.toOfDim (a := ⦋0⦌) q
  have hs : ∀ s : TopologicalSimplex 0, stdIncl 0 s = z.1.1.2.2 :=
    fun _ ↦ Subsingleton.elim _ _
  refine (FramedTuple.mem_graph_iff q).trans ⟨fun ⟨hq, e⟩ ↦ ?_, fun ⟨hp, e⟩ ↦ ?_⟩
  · have hσ : (((z.1.1.1, z.1.1.2.1), default) : Point 2 0) ∈ σ.family.part 0 := by
      show ((z.1.1.1, z.1.1.2.1), stdIncl 0 default) ∈ q.forget.toFamily.part 0
      rw [hs]
      exact hq
    have hT : (((z.1.1.1, z.1.1.2.1), default) : Point 2 0) ∈ (cellCurve hK q).family.total := by
      refine mem_iUnion.2 ⟨0, ?_, 0, rfl, ?_⟩
      · exact (Set.ext_iff.1 (box_cellCurve hK q) _).2 ((σ.family.isBordismFamily 0).mem_box _ hσ)
      · rw [TopologicalSimplex.map_id]
        exact hσ
    refine ⟨hT, e.trans (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)⟩
    refine Eq.trans ?_ (show Framing.vec (σ.str : Framing σ.family.total)
      ⟨_, mem_iUnion.2 ⟨0, hσ⟩⟩ j = _ from ?_)
    · simp only [← hs default]
      rfl
    · show _ = Framing.vec (σ.str : Framing σ.family.total) _ j
      congr 1
      exact Subtype.ext (Prod.ext rfl (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _))
  · obtain ⟨β, -, β', -, hσ'⟩ := mem_iUnion.1 hp
    obtain rfl : β' = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hσ : (((z.1.1.1, z.1.1.2.1), default) : Point 2 0) ∈ σ.family.part 0 := by
      rw [TopologicalSimplex.map_id] at hσ'
      exact hσ'
    have hq : ((z.1.1.1, z.1.1.2.1), z.1.1.2.2) ∈ q.forget.toFamily.part 0 := by
      rw [← hs default]
      exact hσ
    refine ⟨hq, e.trans (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)⟩
    refine Eq.trans (show _ = Framing.vec (σ.str : Framing σ.family.total)
      ⟨_, mem_iUnion.2 ⟨0, hσ⟩⟩ j from ?_) ?_
    · show Framing.vec (σ.str : Framing σ.family.total) _ j = _
      congr 1
      exact Subtype.ext (Prod.ext rfl (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _))
    · simp only [← hs default]
      rfl

/-- **The family of a closed cell is a closed curve.** -/
theorem isClosedCurve_cellCurve (hq : IsClosedCell 1 q) : IsClosedCurve (cellCurve hK q) where
  cuts_eq_zero := rfl
  notMem_cut p hp j := by
    obtain ⟨-, -, -, hclosed⟩ := hq
    let z : GraphInf (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0 :=
      (((p.1.1, p.1.2, ExtSimplex.vertex 0), (fun _ ↦ 0, fun _ ↦ 0)), ⟨PUnit.unit, 0⟩)
    have hpd : p = (((p.1.1, p.1.2), default) : Point 2 0) :=
      Prod.ext rfl (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)
    have hz : z ∈ q.1.2 0 := (mem_cell_iff_cellCurve hK q z).2 ⟨hpd ▸ hp, by
      simp [z]
      exact ⟨rfl, rfl⟩⟩
    obtain ⟨h₁, h₂⟩ := hclosed z hz 0 Nat.zero_lt_one
    intro hj
    rw [(intervals_cellCurve hK q 0 j).1, (intervals_cellCurve hK q 0 j).2] at hj
    have h01 : curveSteps hK 0 j = 0 ∨ curveSteps hK 0 j = Fin.last _ := by
      have h := (curveSteps hK 0 j).2
      have hK0 : (K 0).len = 1 := (hK 0).symm
      rcases Nat.eq_zero_or_pos (curveSteps hK 0 j : ℕ) with e | e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext (by simp [Fin.val_last]; omega))
    rcases h01 with e | e <;> rw [e] at hj
    · exact absurd hj.2 (not_le.2 h₁)
    · exact absurd hj.1 (not_le.2 h₂)

end HigherFusion.Sheets
