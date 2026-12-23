/-
The positive slopes of Greene's lens space realisation theorem.
-/
import Canon.Knot.DoublyPrimitive.Proofs.Assembly
import Canon.Knot.DoublyPrimitive.Proofs.RealisedList

/-!
# Positive slopes of lens space surgeries

A surgery of slope `p ≥ 2` that gives a lens space has a Berge parameter, and each pair of the
Berge list is realised by a doubly primitive knot.

* `Knot.exists_isDoublyPrimitive_surgery_of_berge_list`: the realisation for these slopes.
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

/-- **The positive slopes of Greene's theorem**, from the knots of the Berge list. -/
theorem exists_isDoublyPrimitive_surgery_of_berge_list
    (K : Link (𝓡 3) S3 1) (T : Tube K) (hT : T.IsZeroFramed) (n : ℕ) (q : ℤ) (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace n q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
      (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' := by
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', -⟩ :=
    FloerLinks.Greene.exists_isDoublyPrimitive_alexander_of_pos_slope
      (fun _ _ => FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter) K T hT n q hn
      (hL.2.elim fun _ h => h.1.isCoprime (by omega)) oM hM oL hL h hh
  exact ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh'⟩

end Knot

end
