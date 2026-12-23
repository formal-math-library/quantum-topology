import Canon.CobordismSingularities.Proofs.Structured.Assembly.DatumLifts
import Canon.CobordismSingularities.Proofs.Structured.Assembly.Deduction
import Canon.CobordismSingularities.Structured.Statements

/-!
# The cobordism hypothesis with singularities: proof

Functors out of the bordisms of manifolds with singularities over CW complexes of labels into a
target with duals form an `∞`-groupoid and are the pairs of a functor out of the bordisms of the
shorter datum and an equivariant family, over the frames of the deepest bundle, of theories with
free boundary.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord

noncomputable section

namespace CobordismSingularities

/-- Proof of `CobordismSingularities.cobordism_hypothesis_singularities`.

Route: the source deduces the theorem from the cobordism hypothesis with structure (Theorem
2.4.18), from the relative cobordism hypothesis for the cone of a functor (Theorem 4.3.19, proof
omitted there) and from the observation that the bordisms of the datum are that cone. For the
first, theories with values in the looping are its objects and its arrows out of the unit
(`Looping.isWeakEquivalence_evalLoopPoint`, `Looping.isWeakEquivalence_evalLoopHalfInterval`).
For the second, a cocartesian square of orbits of products with the links makes functors pairs
with equivariant families (`Structured.isWeakEquivalence_evalPairs`). For the observation, that
square is cocartesian (`Structured.isCocartesianFor_datum_products_bord`): bordisms are
configurations with collars (`Structured.Excision.isEquivFor_encodeConfig`, smoothing by
`Structured.Excision.hasConfigSmoothing_ofShape`), excision leaves the collar families
(`Structured.Excision.isCocartesianFor_of_collarLifts`), and these are the orbits of
configurations of the point with smoothed frames
(`Collar.isCocartesianFor_topCollarLifts`). The frames with smoothings replace the frames by
`StrataSmoothing.isWeakEquivalence_forgetSmoothing`. The `∞`-groupoid, part (a) of Remark 2.4.7,
is `Structured.isEssentiallyConstant_symmMonoidalFun_datum`: objects come from framed ones.
Departures: Theorem 2.4.18 is not quoted for the structures over the space of labels, which are
reached by descent over its cells (`Descent.isLocal_of_descent`); no cone category and no general
relative hypothesis are formed; the square is cocartesian only as seen by targets with duals. -/
theorem cobordism_hypothesis_singularities_proved {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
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
  have := (hX (Fin.last k).succ).some
  Structured.cobordism_hypothesis_singularities_of_square X hC hD
    (Structured.isCocartesianFor_datum_products_bord X hC hD)

end CobordismSingularities
