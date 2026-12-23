import Canon.CobordismSingularities.Proofs.OneSingularity

/-!
# The cobordism hypothesis with point singularities: proof
-/

open CategoryTheory Simplicial HigherCat HigherBord CobordismProgram

namespace CobordismSingularities

/-- Proof of `CobordismSingularities.cobordism_hypothesis_point_singularities`.

Route: the case of one singularity of codimension equal to the dimension, by
`cobordism_hypothesis_one_singularity_proved`. -/
theorem cobordism_hypothesis_point_singularities_proved {n : ℕ} (Y : Link (n + 1) (Fin.last n))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun Y.datum.bord C) ∧
      IsWeakEquivalence (Y.evalPairs C) :=
  cobordism_hypothesis_one_singularity_proved Y C hC hD

end CobordismSingularities
