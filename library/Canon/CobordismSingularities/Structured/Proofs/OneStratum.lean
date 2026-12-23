import Canon.CobordismSingularities.Structured.Proofs.CobordismHypothesis

/-!
# The cobordism hypothesis with one singular stratum and tangential structures: proof

The case with no strata strictly between the regular and the deepest one.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord

noncomputable section

namespace CobordismSingularities

/-- Proof of `CobordismSingularities.cobordism_hypothesis_singularities_one_stratum`.

Route: the source gives Proposition 4.3.1 as a case of Theorem 4.3.11. Likewise this is the
theorem for any datum (`cobordism_hypothesis_singularities_proved`), which does not need the
strata in between to be empty. -/
theorem cobordism_hypothesis_singularities_one_stratum_proved {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
    (_hk : ∀ j : Fin (k + 2), j ≠ 0 → j ≠ Fin.last (k + 1) → IsEmpty (X.bundle j).Base)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    (IsWeakEquivalence (evalLoopPoint k (n - (k + 1)) X.length_eq C) ∧
      IsWeakEquivalence (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C)) ∧
    IsEssentiallyConstant (symmMonoidalFun X.bord C) ∧
    IsWeakEquivalence X.forgetSmoothing ∧
    IsWeakEquivalence (X.forgetFramed C) ∧
    IsWeakEquivalence (X.forgetBoundary C) ∧
    IsWeakEquivalence (X.forgetPairs C) ∧
    IsWeakEquivalence (X.evalPairs C) :=
  cobordism_hypothesis_singularities_proved X hX C hC hD

end CobordismSingularities
