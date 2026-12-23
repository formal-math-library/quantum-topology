/-
The SO(3) surgery values of framed links and manifolds in the two developments.
-/
import Canon.Bridge.Proofs.WRT.SO3Diagram
import Canon.Lemmas.WRT.SO3PairTools
import Canon.WRT.SO3

/-!
# The SO(3) values in the two developments

`WRT.IsSO3Value` colours a surgery diagram by the Kirby colour of all colours at
`A = exp(π i / r)`, scaled by `μ`; the other development uses the even colours, scaled by `2 μ`.
The two values agree.

## Main results

* `WRT.IsSO3Value.isSO3RTInvariant`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Diagram

namespace WRT

/-- The root `exp(π i / r)` is a primitive `2r`-th root of unity. -/
theorem IsSO3Value.isPrimitiveRoot_root {r : ℕ} (h3 : 3 ≤ r) :
    IsPrimitiveRoot ((IsSO3Value.root r : ℂˣ) : ℂ) (2 * r) :=
  isPrimitiveRoot_of_eq_exp h3 rfl

variable {r n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {P : PD} {o : P.Orientation} {f : P.Component → ℤ}

/-- The number of a surgery diagram is the value `⟨·⟩'_r` of a framed link of period one with the
same link and framings. -/
theorem exists_diagramValue_eq_so3RTValue (hr : Odd r) (h3 : 3 ≤ r)
    (hP : P.IsFramedDiagramOfSphere o f L) :
    ∃ (F : SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
      F.IsSO3RTValue r (IsSO3Value.root r) (IsSO3Value.diagramValue r P o f) :=
  exists_isSO3RTValue_of_isFramedDiagramOfSphere hr h3 rfl rfl hP

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {z : ℂ}

/-- A value of the SO(3) invariant of a manifold is a value of the other development on every
orientation-preservingly homeomorphic closed oriented manifold. -/
theorem IsSO3Value.isSO3RTInvariant (h : IsSO3Value r M oM z) {T : ClosedOrientedManifold 3}
    (hT : AreOrientedHomeomorphic oM.toOther T.orientation) :
    T.IsSO3RTInvariant r (IsSO3Value.root r) z := by
  obtain ⟨hr, h3, D, o, f, ⟨n, L, hD, hL⟩, rfl⟩ := h
  obtain ⟨F, e, hiso, hv⟩ := exists_diagramValue_eq_so3RTValue hr h3 hD
  obtain ⟨N, hN, hLN⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation hiso
  refine ⟨⟨h3, hr, IsSO3Value.isPrimitiveRoot_root h3⟩, F, ⟨N, hN, ?_⟩, hv⟩
  exact (hL.areOrientedHomeomorphic_of_isSurgeryPresentation hN hiso).symm.trans hT

end WRT

end
