/-
Existence of values of the Århus integral.
-/
import Canon.Aarhus.Integral
import Canon.Aarhus.Proofs.RationalSurgerySide
import Canon.Aarhus.Proofs.ValueExistence.Surgery
import Canon.Lemmas.Tangle.Closure.Existence

/-!
# Existence of values of the Århus integral

A rational homology sphere is surgery on a framed link of space with invertible linking matrix,
and this link is the closure of a Morse string link, so the sphere has a value of the Århus
integral.

## Main results

* `Aarhus.exists_isValue`: every rational homology sphere has a value.
* `Aarhus.exists_dehnSurgery_isValue`: so have rational surgeries on knots.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Aarhus

/-- The surgery with coefficient `p / q`, `p ≥ 1`, on a knot of space exists, is a rational
homology sphere and has a value of the Århus integral. -/
theorem exists_dehnSurgery_isValue (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {p : ℕ}
    {q : ℤ} (hp : 1 ≤ p) (hpq : IsCoprime (p : ℤ) q) :
    ∃ (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation ∧
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ ∃ z, IsValue M z := by
  obtain ⟨T, M, hT, hs, hM⟩ := exists_dehnSurgery K hp hpq
  exact ⟨T, M, hT, hs, hM, exists_isValue M hM⟩

end Aarhus

end
