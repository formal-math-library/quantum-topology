import Canon.DouglasReutter.SingularManifold.Proofs
import Canon.FurtherTheorems.SkeletonIndependence.Statements

/-!
# The state sum of Douglas and Reutter does not depend on the simplicial skeleton: proof

The invariance of the state sum under oriented bistellar moves allows different skeletons on the
two sides, so it contains the independence of the skeleton.
-/

namespace FurtherTheorems.SkeletonIndependence

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter
open PreAbstractSimplicialComplex (IsSingularCombinatorialManifold)

universe w' w v u u₁

attribute [local instance 2000] CategoryStruct.toQuiver Bicategory.toCategoryStruct

variable {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {M : SemistrictMonoidal B} {P : M.PlanarPivotal}

/-- **The state sum is independent of the simplicial skeleton**, proof of
`FurtherTheorems.SkeletonIndependence.exists_isStateSum_isStateSum`.

Route: the invariance of the state sum under bistellar equivalence, proved in
`DouglasReutter.exists_isStateSum_of_isOrientedBistellarEquivalent_proved`, allows a skeleton on each
side; the statement is the case in which no move is made.  Departure: the source proves the
independence of the skeleton before the invariance (§4.1, Lemma 4.1.5); here it is deduced from the
identities of the moves and from exchanges of vertices. -/
theorem exists_isStateSum_isStateSum_proved (S : Pivotal P) (h : M.IsPrefusion k)
    (hS : S.IsSpherical) {X : Type u₁} [TopologicalSpace X] (T : TriangulationB X)
    (hT : IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4)
    (o : T.Orientation 4) (ω ω' : Skeleton M) :
    ∃ z : k, IsStateSum h S ω o z ∧ IsStateSum h S ω' o z :=
  (exists_isStateSum_of_isOrientedBistellarEquivalent_proved S h hS).2 T T hT hT o o .refl ω ω'

end FurtherTheorems.SkeletonIndependence
