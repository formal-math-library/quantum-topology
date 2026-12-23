/-
Greene's lens space realisation theorem: the reduction to positive slopes.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.Reductions

/-!
# The realisation theorem for lens spaces from positive slopes

If every surgery with slope `n ≥ 2` that gives an oriented `L(n, q)` is realised by a doubly
primitive knot, then the oriented lens spaces that are integral surgeries on knots are those that
are integral surgeries on doubly primitive knots.

## Main results

* `Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_pos_slope`
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open SphereTunnel (S3)

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- **Greene's lens space realisation theorem from its positive case.**

Route: `Knot.exists_isDoublyPrimitive_surgery_of_pos_slope`; the converse forgets that the knot is
doubly primitive. -/
theorem exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_pos_slope
    (hpos : ∀ (K : Link (𝓡 3) S3 1) (T : Tube K), T.IsZeroFramed → ∀ (n : ℕ) (q : ℤ), 2 ≤ n →
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM →
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
        [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L),
      Manifold3.IsOrientedLensSpace n q oL → ∀ h : M ≃ₜ L, oM.HomeomorphPreserves oL h →
      ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
        (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
        IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
          oM'.HomeomorphPreserves oL h')
    (p : ℕ) (q : ℤ) (hp : 2 ≤ p)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace p q oL) :
    (∃ (K : Link (𝓡 3) S3 1) (T : Tube K) (n : ℤ) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₜ L),
        T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧
          oM.HomeomorphPreserves oL h) ↔
      ∃ (B : Link (𝓡 3) S3 1) (T : Tube B) (m : ℤ) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₜ L),
        IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![m] ![1] oM ∧
          oM.HomeomorphPreserves oL h := by
  constructor
  · rintro ⟨K, T, n, M, _, _, _, oM, h, hT, hM, hh⟩
    obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh'⟩ :=
      exists_isDoublyPrimitive_surgery_of_pos_slope hpos K T hT n hM p q (by omega) hL h hh
    exact ⟨B, T', n, M', i₁, i₂, i₃, oM', h'.trans h, hB, hT', hM',
      hh'.trans_of_isInteriorPoint hh fun y _ => BoundarylessManifold.isInteriorPoint⟩
  · rintro ⟨B, T, m, M, i₁, i₂, i₃, oM, h, -, hT, hM, hh⟩
    exact ⟨B, T, m, M, i₁, i₂, i₃, oM, h, hT, hM, hh⟩

end Knot

end
