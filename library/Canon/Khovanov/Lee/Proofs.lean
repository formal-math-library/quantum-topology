import Canon.Khovanov.Lee.Statements
import Canon.Lemmas.Lee.PlanarCube
import Canon.Lemmas.Lee.HomologicalGrading

/-!
# Lee's theorem on the rank of Lee homology

Proof of Lee's theorem on the rank of Lee homology.
-/

open scoped DirectSum

namespace KhovanovB

/-- **Lee's theorem**: Lee homology of an oriented diagram of a link with `n` components, all
homological degrees together, has dimension `2 ^ n` over `ℚ`.

Route: the source quotes Theorem 5.1 of Lee and does not prove it; it is proved here as
`KhovanovB.finrank_lee_homology_of_isPlanar`.  As in Lee's proof the basis `a = v₋ + v₊`,
`b = v₋ - v₊` of `V` diagonalises `m′` and `Δ′` (`KhovanovB.LeeCube.leeMatrix_mul_charMatrix`), and
the generators that survive are the states whose two arcs at every crossing carry different
labels `a`, `b` (`KhovanovB.LeeCube.finrank_homology`); these are Lee's canonical generators, and
there are `2 ^ n` of them (`Diagram.PD.IsPlanar.card_alternating_states`).  Departures: the
Hodge-theoretic argument of Lee, with the adjoint of the differential, is replaced by the
cancellation of a matching of the other generators (`KhovanovB.LeeCube.finrank_homology_wMatrix`);
the canonical generators are counted as the colourings of the arcs that change along both strands
at every crossing, through a checkerboard colouring of the faces
(`Diagram.PD.IsPlanar.card_alternating`), in place of the bijection with the orientations of the
link.  The homology of the complex is the direct sum of its parts in the homological degrees
(`KhovanovB.isInternal_leeHomologyDegree`), since `d′` raises the homological grading by one. -/
theorem finrank_leeHomology_proved (D : Diagram.PD) (o : D.Orientation) :
    Module.finrank ℚ (⨁ i, leeHomologyDegree D o i) = 2 ^ D.numComponentsB := by
  rw [(LinearEquiv.ofBijective (DirectSum.coeLinearMap (leeHomologyDegree D o))
    (isInternal_leeHomologyDegree D o)).finrank_eq]
  exact finrank_lee_homology_of_isPlanar D.isPlanar leeMulCoeff leeComulCoeff (by decide)
    (by decide) _ (fun _ _ => rfl)

end KhovanovB
