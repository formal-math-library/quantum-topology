/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComparisonTheorems.OrientedPL.Determinant
import Canon.FurtherNotions.OrientedPL.Statements
import Canon.SimplicialComplex.Stellar.Proofs.Alexander

/-!
# Stellar moves and piecewise linear homeomorphisms: proof

The library holds the theorem for piecewise linear homeomorphisms that come with a piecewise linear
inverse, and with the orientations read at any four points of an affine piece
(`FurtherNotions.OrientedPL.orientedPLHomeomorphic_iff`).  What remains is to pass to the maps and to
the determinants of the affine pieces on a fine subdivision.
-/

universe u v

namespace ComparisonTheorems.OrientedPL

/-- **Alexander's theorem with orientations.**  Two oriented finite singular 3-manifolds are stellar
equivalent exactly when some piecewise linear homeomorphism between their realisations preserves the
orientations.

Route: Barrett and Westbury quote Alexander's theorem (their Theorem 4.5); here it is proved. From
moves to maps, `FurtherNotions.OrientedPL.exists_isOrientationPreserving`: a renaming is linear, and a
stellar subdivision is undone by the linear map that sends the new vertex to the barycentre of the
subdivided simplex. From maps to moves, `Canon.Stellar.exists_common_subdivision`: both complexes
are joined by starrings of edges to one common subdivision, on which
`FurtherNotions.OrientedPL.push_eq_of_carriesChain` compares the two orientations. The two directions
are put together in `FurtherNotions.OrientedPL.orientedPLHomeomorphic_iff`. That the inverse of a
piecewise linear bijection is piecewise linear is
`Geometry.SimplicialComplex.exists_subdivision_inverse`, that a fine subdivision exists is
`ComparisonTheorems.OrientedPL.exists_subdivision_into`, and that the signs of the determinants do not
depend on its choice is `ComparisonTheorems.OrientedPL.forall_det_pos_iff_isOrientationPreserving`.
Departure: a common subdivision is reached through the cells cut out by finitely many linear
functionals and their visible faces, not through Alexander's induction on the dimension. -/
theorem isOrientedStellarEquivalent_iff_exists_isPLHomeomorphism_proved {V : Type u} {W : Type v}
    [DecidableEq V] [DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    {L : PreAbstractSimplicialComplex W} {Q : Set (Fin 4 → W)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hL : L.IsSingularManifold) (hQ : L.IsOrientation Q) :
    IsOrientedStellarEquivalent K P L Q ↔
      ∃ h : K.realization.space → L.realization.space,
        IsPLHomeomorphism h ∧ PreservesOrientation h P Q := by
  refine (FurtherNotions.OrientedPL.orientedPLHomeomorphic_iff hK hL hP hQ).trans ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    exact ⟨e.toEquiv, (isPLHomeomorphism_iff hL.1).2 ⟨e, rfl⟩,
      (preservesOrientation_iff hP hQ e).2 he⟩
  · rintro ⟨h, hh, hPQ⟩
    obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hL.1).1 hh
    exact ⟨e, (preservesOrientation_iff hP hQ e).1 hPQ⟩

end ComparisonTheorems.OrientedPL
