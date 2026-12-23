/-
Equal vectors of 3-manifolds with tangles in the spaces of surfaces with banded points.
-/
import Canon.Bridge.Proofs.BHMV.ExtendedValue
import Canon.Lemmas.WRT.PointStateSpace.Vectors

/-!
# Diffeomorphic 3-manifolds with tangles have one vector

The glued values of a 3-manifold with a tangle are unique, as `θ_p` has one value on every closed
extended bordism and gluings are unique up to diffeomorphism.  So 3-manifolds with tangles which
are diffeomorphic near and away from the boundary, with one weight, have one vector in `V_p`.

## Main results

* `WRT.PointFilling.isGluedValue_unique`: glued values are unique.
* `WRT.PointStateSpace.mk_eq_mk_of_diffeomorph`: diffeomorphic 3-manifolds have one vector.
* `WRT.PointStateSpace.mk_eq_mk_of_isGluing`: two gluings of the same pieces have one vector.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- At a root of unity of order `2p` every closed extended bordism has at most one value. -/
theorem hasUniqueValues (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    HasUniqueValues p A := by
  intro E E' X L z z' hz hz'
  have : IsEmpty E.surface.carrier := hz.1
  have : IsEmpty E'.surface.carrier := hz.2.1
  exact (existsUnique_isExtendedValue hp hA X L).unique hz hz'

namespace PointFilling

/-- The glued value of a 3-manifold with a tangle and a test manifold is unique. -/
theorem isGluedValue_unique (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F : PointFilling P) {E' : ExtendedSurface} [IsEmpty E'.surface.carrier]
    {N : ExtendedBordismB S E'} {K : Set N.toBordismB.carrier} {z z' : ℂ}
    (h : F.IsGluedValue p A N K z) (h' : F.IsGluedValue p A N K z') : z = z' :=
  (hasUniqueValues hp hA).isGluedValue_unique F h h'

end PointFilling

namespace PointStateSpace

/-- 3-manifolds with tangles which are diffeomorphic, with one weight, the diffeomorphism
respecting the collar near the boundary and the tangles, have one vector. -/
theorem mk_eq_mk_of_diffeomorph (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F : PointFilling P) {X : ExtendedBordismB F.1.1 S}
    {LX : Set X.toBordismB.carrier} {hLX : P.IsTangle X.toBordismB.outCollar LX}
    (φ : F.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)
    (hφ : F.2.1.toBordismB.orientation.Preserves X.toBordismB.orientation φ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      φ (F.2.1.toBordismB.outCollar q) = X.toBordismB.outCollar q)
    (hw : X.weight = F.2.1.weight) (hL : LX = φ '' F.2.2.1) :
    mk p A F = mk p A (⟨F.1, X, LX, hLX⟩ : PointFilling P) :=
  (hasUniqueValues hp hA).mk_eq_mk_of_diffeomorph F φ hφ hout hw hL

/-- Two gluings of a 3-manifold with a tangle and one bordism, with the tangles the unions of
the images, have one vector. -/
theorem mk_eq_mk_of_isGluing (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {S₀ : ExtendedSurface} {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}}
    {W : ExtendedBordismB E.1 S₀} {L : Set W.toBordismB.carrier} {C : ExtendedBordismB S₀ S}
    {K : Set C.toBordismB.carrier} {X X' : ExtendedBordismB E.1 S}
    {LX : Set X.toBordismB.carrier} {hLX : P.IsTangle X.toBordismB.outCollar LX}
    {LX' : Set X'.toBordismB.carrier} {hLX' : P.IsTangle X'.toBordismB.outCollar LX'}
    {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : C.toBordismB.carrier → X.toBordismB.carrier}
    {i₁ : W.toBordismB.carrier → X'.toBordismB.carrier}
    {i₂ : C.toBordismB.carrier → X'.toBordismB.carrier}
    (h : W.IsGluing C X j₁ j₂) (h' : W.IsGluing C X' i₁ i₂) (hX : LX = j₁ '' L ∪ j₂ '' K)
    (hX' : LX' = i₁ '' L ∪ i₂ '' K) :
    mk p A (⟨E, X, LX, hLX⟩ : PointFilling P) = mk p A (⟨E, X', LX', hLX'⟩ : PointFilling P) :=
  (hasUniqueValues hp hA).mk_eq_mk_of_isGluing h h' hX hX'

end PointStateSpace

end WRT
