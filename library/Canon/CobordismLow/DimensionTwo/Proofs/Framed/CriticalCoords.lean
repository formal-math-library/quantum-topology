import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Lifting
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical

/-!
# Conditions at critical points in coordinates

In coordinates of a chart bound an open condition on critical data holds at a neighbourhood of
each point of the family where it holds, a class of critical data asks it at the critical set
only, and it holds over a parameter when the member there is in the class.

## Main results

* `CobordismLow.DimensionTwo.Framed.eventually_forall_isCriticalIn`: the condition is open.
* `CobordismLow.DimensionTwo.Framed.hasCriticalPointsIn_iff_forall_criticalSet`.
* `CobordismLow.DimensionTwo.Framed.isCriticalIn_of_atParam`: at a member in the class.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (atParam IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b} {Q : CriticalData → Prop}

/-- **Open conditions in coordinates.** Near a point of the family where an open condition on
critical data holds, it holds at every point of the family. -/
theorem eventually_forall_isCriticalIn (hQ : IsOpenCondition Q)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : inclPoint N q ∈ x.family.total)
    (h : IsCriticalIn Q x ⟨inclPoint N q, hq⟩) :
    ∀ᶠ p in 𝓝 q, ∀ hp : inclPoint N p ∈ x.family.total, IsCriticalIn Q x ⟨inclPoint N p, hp⟩ := by
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 ((isPointProperty_isCriticalIn hQ).isOpen x)
  have hmem : inclPoint N q ∈ O := (Set.ext_iff.1 hOeq ⟨_, hq⟩).2 h
  filter_upwards [(continuous_inclPoint N).continuousAt.eventually (hO.mem_nhds hmem)] with p hpO hp
  exact (Set.ext_iff.1 hOeq ⟨_, hp⟩).1 hpO

/-- A class of critical data asks its condition at the critical set only. -/
theorem hasCriticalPointsIn_iff_forall_criticalSet (hN : IsChartBound x.family N) :
    HasCriticalPointsIn Q x ↔ ∀ q ∈ criticalSet x N, ∀ h : inclPoint N q ∈ x.family.total,
      IsCriticalIn Q x ⟨inclPoint N q, h⟩ := by
  refine ⟨fun hx q _ h ↦ hx ⟨_, h⟩, fun hx p c hc hcrit ↦ ?_⟩
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN.zero _ hp)
  exact hx q ⟨hp, (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit⟩ hp c hc hcrit

/-- A point of a family whose member at the parameter is in the class has data in it. -/
theorem isCriticalIn_of_atParam {p : x.family.total}
    (h : HasCriticalPointsIn Q (atParam x p.1.2)) : IsCriticalIn Q x p :=
  fun _ hc hcrit ↦ criticalData_of_atParam h hc hcrit

end CobordismLow.DimensionTwo.Framed
