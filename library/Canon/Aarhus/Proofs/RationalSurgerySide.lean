/-
The manifold side of rational surgery on a knot.
-/
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere

/-!
# Rational surgery on a knot of space

Surgery on a knot with coefficient `p / q`, `p ≥ 1`, along a zero-framed tube exists and gives a
rational homology sphere, so also a result of integral surgery on a framed link with invertible
linking matrix.

## Main results

* `Aarhus.exists_dehnSurgery`: the surgery.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Aarhus

/-- A knot of space has a zero-framed tube in the sphere whose surgery with coefficient `p / q`,
`p ≥ 1`, is a rational homology sphere. -/
theorem exists_dehnSurgery (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {p : ℕ} {q : ℤ}
    (hp : 1 ≤ p) (hpq : IsCoprime (p : ℤ) q) :
    ∃ (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation ∧
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hT, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K.toSphere
    isOpen_univ (Set.subset_univ _)
  obtain ⟨N, _, _, _, o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => (p : ℤ)) (q := fun _ => q) fun _ => hpq
  have hN := hs.isRationalHomologySphere hT (Int.natCast_ne_zero.2 (by omega))
  have := hN.2.1
  have := hN.2.2.1
  exact ⟨T, { carrier := N, orientation := o }, hT, hs, hN⟩

end Aarhus

end
