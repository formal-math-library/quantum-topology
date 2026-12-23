import Canon.CobordismLow.DimensionTwo.Proofs.Framed.PositiveBirths
import Canon.CobordismLow.DimensionTwo.Proofs.LipsStage.BoxShift
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.PlaneChart

/-!
# The last time in a box, read for the lips

In plane coordinates of a box of orbits validity along the lines is validity along the orbits at
critical points, and validity at the lips is positivity of births.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.isOrbitGood_time_iff`.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.isLipsValid_time_iff`.
-/

open Set Metric Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  (B : OrbitBox x W f) {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len}

/-- Validity along the lines in a box is validity along the orbits at critical points. -/
theorem OrbitBox.isOrbitGood_time_iff (hf : IsFrameExtension x W f)
    (hN : IsChartBound x.family N) (hq : q ∈ ball 0 B.radius ×ˢ B.params) (g : ℝ) :
    IsOrbitGood (fun z ↦ B.time (z, q.2)) g q.1 ↔
      ((B.planeChart q, q.2) ∈ criticalSet x N → IsGoodJet 0
        (orbitSecond f (B.planeChart q, q.2)) (orbitThird f (B.planeChart q, q.2)) g) := by
  obtain ⟨-, e₂, e₃⟩ :=
    B.mixedPartial_time hf hq (G := fun z ↦ B.time (z, q.2)) Filter.EventuallyEq.rfl
  rw [IsOrbitGood, e₂, e₃, B.mem_criticalSet_iff hN hf hq]

/-- Validity at the lips in a box is positivity of births. -/
theorem OrbitBox.isLipsValid_time_iff (hf : IsFrameExtension x W f)
    (hN : IsChartBound x.family N) (hq : q ∈ ball 0 B.radius ×ˢ B.params)
    (hx : inclPoint N (B.planeChart q, q.2) ∈ x.family.total) :
    IsLipsValid (fun z ↦ B.time (z, q.2)) q.1 ↔
      IsCriticalIn CriticalData.HasPositiveBirth x ⟨_, hx⟩ :=
  (hf.isCriticalIn_hasPositiveBirth_iff hN B.isSmoothAlongFibres_planeChart
    (isOpen_ball.prod B.isOpen_params) hq
    (fun e he ↦ B.planeChart_mem_total (q := (e, q.2)) he)
    (B.domain_subset (B.planeChart_mem_domain hq)) (B.injective_fibreDeriv_planeChart hq)
    (B.fibreDeriv_planeChart hq) hx).symm

end CobordismLow.DimensionTwo.Framed
