import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCoords
import Canon.CobordismLow.DimensionTwo.Proofs.LipsStage.Step
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.Cover

/-!
# Positive births everywhere

A family valid along orbits and framed over the boundary of the simplex deforms, fixing the
boundary, to one which is still valid along orbits and at whose critical points with vanishing
Hessian on the second vector the data are framed: finitely many boxes cover the critical points
without a positive birth, and one after the other they are made redundant.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_isLipsCovered`: finitely many boxes cover.
* `CobordismLow.DimensionTwo.Framed.exists_lipsStage`: the stage.
-/

open Set Filter Canon.Bordism
open CobordismLow.Generic (atParam)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}

/-- Finitely many boxes cover a family valid along orbits and framed over the boundary. -/
theorem exists_isLipsCovered (hx : IsOrbitValidOver x N univ)
    (hbd : ∀ s ∈ {s : Canon.TopologicalSimplex b.len | ∃ i, s i = 0},
      HasCriticalPointsIn CriticalData.IsFramed (atParam x s)) :
    ∃ j, IsLipsCovered x N j := by
  obtain ⟨hN, W, f, hf⟩ := hx
  obtain ⟨S, n, B, -, hS, hB, hcov⟩ := exists_orbitCover hN hf.1 hf.2.1
    (good := {q | HasPositiveBirthAt x q}) fun q hq hbq ↦
      eventually_forall_isCriticalIn isOpenCondition_hasPositiveBirth hq.1
        fun c hc h0 ↦ CriticalData.IsFramed.hasPositiveBirth
          (isCriticalIn_of_atParam (hbd _ (by simpa [inclPoint_eq] using hbq)) c hc h0)
  exact ⟨n, hN, W, f, hf, B, hB, fun q hq ↦
    (hcov hq).imp (fun h ↦ hS (interior_subset h)) mem_iUnion.1⟩

/-- **The stage at the lips.** A family valid along orbits and framed over the boundary deforms,
fixing the boundary, to one valid along orbits all of whose critical points with vanishing Hessian
on the second vector are framed. -/
theorem exists_lipsStage (hx : IsOrbitValidOver x N univ)
    (hbd : ∀ s ∈ {s : Canon.TopologicalSimplex b.len | ∃ i, s i = 0},
      HasCriticalPointsIn CriticalData.IsFramed (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.FixesOver {s | ∃ i, s i = 0} ∧ ∃ N', IsOrbitValidOver y N' univ ∧
        HasCriticalPointsIn (fun J ↦ J.hessVV = 0 → J.IsFramed) y := by
  obtain ⟨j, hj⟩ := exists_isLipsCovered hx hbd
  obtain ⟨y, G, hG, hy⟩ := Tower.exists_fixesOver_induction
    (P := fun i z ↦ IsLipsCovered z N i) (fun i z hz ↦ exists_lipsBoxStep hz) j x hj
  exact ⟨y, G, hG, N, hy.hasCriticalPointsIn⟩

end CobordismLow.DimensionTwo.Framed
