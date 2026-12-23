import Canon.Export.Skein.VerticalLift

/-!
# Vertical lifts of crossingless diagrams

Pairwise disjoint simple curves have no double point, so bands over them are a vertical lift.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open Skein.HomotopicMulticurves (MarkedCurve.domain)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- Vertical bands of one width over pairwise disjoint smooth simple immersed curves are a
vertical lift of these curves. -/
theorem isVerticalLift_of_crossingless {T : Skein.StatedSurfaceTangle I S} {n : ℕ}
    {loop : Fin n → Bool} {y : Fin n → ℝ → S}
    (hy : ∀ i, ContMDiffOn 𝓘(ℝ) I ∞ (y i) (MarkedCurve.domain (loop i)) ∧
      (∀ t ∈ MarkedCurve.domain (loop i),
        mfderivWithin 𝓘(ℝ) I (y i) (MarkedCurve.domain (loop i)) t ≠ 0) ∧
      (loop i = true → Function.Periodic (y i) 1))
    (hinj : ∀ i, ∀ s ∈ MarkedCurve.domain (loop i), ∀ j, ∀ t ∈ MarkedCurve.domain (loop j),
      y i s = y j t → i = j ∧ (s = t ∨ loop i = true ∧ ∃ z : ℤ, t = s + z))
    {η : Fin n → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hη : ∀ i, ContDiffOn ℝ ∞ (η i) (MarkedCurve.domain (loop i)) ∧
      (loop i = true → Function.Periodic (η i) 1))
    (hT : T.1.1 = ⋃ i, Skein.verticalBand (y i) (η i) r ''
      (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1)) :
    IsVerticalLift T loop y :=
  ⟨hy, fun i s hs j t ht e hne => absurd (hinj i s hs j t ht e) hne, η, r, hr, hη, hT⟩

end Export
