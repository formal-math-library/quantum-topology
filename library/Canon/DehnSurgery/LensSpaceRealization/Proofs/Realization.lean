/-
Greene's realisation of lens space surgeries by Berge knots: the proof.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.PositiveSlopes
import Canon.DehnSurgery.LensSpaceRealization.Proofs.Reductions
import Canon.DehnSurgery.LensSpaceRealization.Statements

/-!
# Lens space surgeries are realised by Berge knots

The theorem for the slopes `p ≥ 2`, with the reduction of the others to these.

* `Knot.exists_isDoublyPrimitive_surgery_of_lensSpace_surgery_proved`: Greene's realisation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- The proof of `Knot.exists_isDoublyPrimitive_surgery_of_lensSpace_surgery`.

Route: Greene's two halves, joined by `Knot.exists_isDoublyPrimitive_surgery_of_pos_slope`. The
slope is `± n` and a negative one is that of the mirror image (`Knot.exists_mirror_surgery`).
Ozsváth and Szabó's shape of the Alexander polynomial is
`FloerLinks.Greene.exists_shape_of_surgery`. Departure: for their formula for correction terms
stand the torsion of the lens space (`FloerLinks.Greene.exists_torsion_identity`) and Walker's
formula (`FloerLinks.Greene.gamma_eq_of_lensSpace_surgery`). Departure: for Donaldson's theorem
stands Elkies' `QuadraticForm.Elkies.exists_orthonormal_basis` on the glued lattice; the changemaker
is `Greene.exists_isChangemaker_of_correctionTerms`, its structure theorems are
`Greene.LinearModel.hasBergeBasis`, Gerstein's theorem on linear lattices is
`Greene.LinearLatticeData.num_eq_and_den_of_isometry`, and the class of the dual knot is put on the
list by `FloerLinks.Greene.homologyClass_congr_of_chains`. Rasmussen's theorems on knots in lens
spaces, which the source uses for knot Floer homology, are not needed. Berge's knots are
`FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter`, on a surface of genus two, and the
orientation of the lens space follows from the class
(`FloerLinks.Greene.exists_homeomorphPreserves_of_exponent`). -/
theorem exists_isDoublyPrimitive_surgery_of_lensSpace_surgery_proved
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (p : ℤ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oM)
    (n : ℕ) (q : ℤ) (hn : 1 ≤ n) (_hnq : IsCoprime (n : ℤ) q)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace n q oL)
    (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Tube B)
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ M),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![p] ![1] oM' ∧
        oM'.HomeomorphPreserves oM h' :=
  exists_isDoublyPrimitive_surgery_of_pos_slope
    (fun K T hT m r hm {M} _ _ _ oM hM {L} _ _ _ oL hL h hh =>
      exists_isDoublyPrimitive_surgery_of_berge_list K T hT m r hm oM hM oL hL h hh)
    K T hT p hM n q hn hL h hh

end Knot

end
