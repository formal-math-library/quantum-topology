import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic

/-!
# Frame charts through patches

At a point of a patch the plane of the coordinates of the frame is a frame chart, and what a
condition reads off the data is the same in any critical frame chart.

## Main results

* `CobordismGeneral.Generation.criticalData_congr`: any two critical frame charts at a point.
* `CobordismGeneral.Sites.IsPatchOf.isFrameChart_planeChart`: charts through a patch.
-/

open CategoryTheory Set Filter Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- Two critical frame charts at a point of a family have the same data for a condition which
reads the cubic term only on the kernel. -/
theorem criticalData_congr {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
    {Q : CriticalData (n + 1) → Prop} (hQ : IsKernelDetermined Q) (p : σ.family.total)
    {c c' : Coord (n + 1) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hc' : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c')
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hcrit' : fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0) :
    Q (criticalData c (value σ p).2) ↔ Q (criticalData c' (value σ p).2) := by
  obtain ⟨X, d, -, hpX, -, -, -, hind⟩ := exists_frameCharts σ p
  have key : ∀ {e : Coord (n + 1) → Ambient (n + 1)},
      IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 e →
      fderiv ℝ (fun ξ ↦ (e ξ).2 (Fin.last n)) 0 = 0 →
      (Q (criticalData (d ⟨p, hpX⟩) (value σ p).2) ↔ Q (criticalData e (value σ p).2)) :=
    fun he he' ↦ ⟨(hind ⟨p, hpX⟩ _ he he' hQ).2,
      fun h ↦ not_not.1 fun hn ↦ (hind ⟨p, hpX⟩ _ he he' hQ.not).2 hn h⟩
  exact (key hc hcrit).symm.trans (key hc' hcrit')

variable {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  {W : Set (Point (n + 1) a.len)}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin (n + 1) → ℝ)}

/-- **Charts through a patch.** The plane of the coordinates of a frame is a frame chart, and
these coordinates are independent. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.isFrameChart_planeChart
    (hφ : IsPatchOf σ.family.total W dom φ)
    {q : Coord (n + 1) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    {x : σ.family.total} (hx : inclPoint N (φ q, q.2) = x.1) {M : Fin (n + 1) → Coord (n + 1)}
    (hM : ∀ i, inclLinear (n + 1) N (fibreDeriv φ q (M i)) = (value σ x).1 i) :
    IsFrameChart (fibre σ.family.total x.1.2) x.1.1 (value σ x).1 (planeChart φ q M) ∧
      LinearIndependent ℝ M := by
  refine ⟨?_, ?_⟩
  · rw [← hx, show (inclPoint N (φ q, q.2)).1 = inclLinear (n + 1) N (φ q) by simp [inclPoint_eq],
      show (inclPoint N (φ q, q.2)).2 = q.2 by simp [inclPoint_eq]]
    refine CobordismGeneral.isFrameChart_planeChart hφ.smooth hφ.isOpen hq (fun e he ↦ ?_) hM
    have := (hφ.mem_inter he).2
    rwa [inclPoint_eq] at this
  · refine LinearIndependent.of_comp ((inclLinear (n + 1) N).comp (fibreDeriv φ q)).toLinearMap ?_
    convert ((σ.str : TangentField (labelType (n + 1)) σ.family.total).isAdmissible x).1 using 1
    exact funext hM

end CobordismGeneral.Generation
