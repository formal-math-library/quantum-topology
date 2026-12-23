import Canon.CobordismSingularities.Proofs.CobordismHypothesis
import Canon.CobordismSingularities.Reduction.Proofs.OneSingularity

/-!
# The cobordism hypothesis with one kind of singularity: proof
-/

open CategoryTheory Simplicial HigherCat HigherBord CobordismProgram

namespace CobordismSingularities

/-- Proof of `CobordismSingularities.cobordism_hypothesis_one_singularity`.

Route: the source gives Proposition 4.3.1 as the case of Theorem 4.3.11 with one label and no
strata in between. Here the theorem for any length is applied to the datum of the link
(`cobordism_hypothesis_framed_singularities_proved`), and the levels without labels are reduced by
`Link.isWeakEquivalence_evalPairs_of_datum`. -/
theorem cobordism_hypothesis_one_singularity_proved {n : ℕ} {i : Fin n} (Y : Link n i)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun Y.datum.bord C) ∧
      IsWeakEquivalence (Y.evalPairs C) :=
  let h := cobordism_hypothesis_framed_singularities_proved Y.datum C hC hD
  ⟨h.1, Link.isWeakEquivalence_evalPairs_of_datum hC h.2⟩

end CobordismSingularities
