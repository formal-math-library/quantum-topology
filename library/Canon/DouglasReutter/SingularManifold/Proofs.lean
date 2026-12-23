import Canon.Bridge.Proofs.DouglasReutter.Locality.Identities
import Canon.Bridge.Proofs.DouglasReutter.Locality.Reduction
import Canon.Bridge.Proofs.DouglasReutter.Locality.RotateLast
import Canon.Bridge.Proofs.DouglasReutter.Locality.Transposition
import Canon.DouglasReutter.SingularManifold.Statements
import Canon.Lemmas.DouglasReutter.GraphStateSum

/-!
# Invariance of the state sum of Douglas and Reutter: proofs

The state sum is a sum over labellings of the simplices by representatives of simple objects,
simple 1-morphisms and basis 2-morphisms.  The three identities of the bistellar moves and the
invariance under exchanges of consecutive vertices give the invariance under bistellar
equivalence for any skeletons; piecewise linearly homeomorphic singular combinatorial
4-manifolds are bistellar equivalent, so the state sum is independent of the triangulation.

* `DouglasReutter.exists_isStateSum_of_isOrientedBistellarEquivalent_proved`
* `DouglasReutter.exists_isStateSum_of_isOrientedPLHomeomorphic_proved`
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal TriangulationB
open PreAbstractSimplicialComplex (IsSingularCombinatorialManifold)

universe w' w v u u₁ u₂

/- The statements are read with the arrows of a bicategory itself, as they are found in
`Canon.DouglasReutter.SingularManifold.Statements`; the imports here would give those of its
category of strict cells, equal by definition but not in form. -/
attribute [local instance 2000] CategoryStruct.toQuiver Bicategory.toCategoryStruct

variable {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {M : SemistrictMonoidal B} {P : M.PlanarPivotal}

/-- The state sum is invariant under bistellar equivalence.

Route: Lemma 4.3.1 of Douglas and Reutter, by cutting the manifold along the boundary of the
replaced ball (Lemma 4.3.3: `Locality.complexSum_union`), the identities of the (3,3), (2,4) and
(1,5) moves (Lemmas 4.3.4, 4.3.5, 4.3.6: `Moves.identityThreeThree`, `Moves.identityTwoFour_of`,
`Moves.identityOneFive_of`, which use the cancellation of Corollary 4.3.10,
`Moves.isCancelling`, and the sums of Appendix B, `Moves.isBalanced_of`) and the independence
of the vertex order (§4.2, `Locality.isTranspositionInvariant_of_finRotate`).  Departure:
independence of the skeleton (§4.1) is deduced from the moves and the exchanges, by starring one
edge at a time (`Locality.hasValue_complexSum`), not by Lemma 4.1.5. -/
theorem exists_isStateSum_of_isOrientedBistellarEquivalent_proved (S : Pivotal P)
    (h : M.IsPrefusion k) (hS : S.IsSpherical) :
    Nonempty (Skeleton M) ∧
      ∀ {X : Type u₁} [TopologicalSpace X] {Y : Type u₂} [TopologicalSpace Y]
        (T : TriangulationB X) (T' : TriangulationB Y),
        IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4 →
        IsSingularCombinatorialManifold T'.complex.toPreAbstractSimplicialComplex 4 →
        ∀ (o : T.Orientation 4) (o' : T'.Orientation 4),
          IsOrientedBistellarEquivalent o o' →
          ∀ Ω Ω' : Skeleton M, ∃ z : k, IsStateSum h S Ω o z ∧ IsStateSum h S Ω' o' z :=
  ⟨nonempty_skeleton_semistrictMonoidal M, fun _ _ hm hm' _ _ he Ω Ω' =>
    Locality.exists_isStateSum_of_bistellar hS (Locality.hasLocalIdentities h S hS)
      (Locality.isTranspositionInvariant_of_finRotate hS fun n =>
        Locality.isRelabelling_finRotate h hS n) hm hm' he Ω Ω'⟩

/-- Independence of the triangulation.

Route: Theorem 3.3.13 of Douglas and Reutter, from the invariance under bistellar equivalence
(Lemma 4.3.1: `Locality.exists_isStateSum_of_bistellar`) and Pachner's theorem for singular
combinatorial manifolds (Theorem 3.2.4:
`SingularPachner.isOrientedBistellarEquivalent_of_isOrientedPLHomeomorphic`).

The former uses the cut along the boundary of the replaced ball (Lemma 4.3.3:
`Locality.complexSum_union`), the identities of the moves (Lemmas 4.3.4, 4.3.5, 4.3.6:
`Locality.hasLocalIdentities`), which rest on the composites round the pentagon (Lemmas 4.3.7,
4.3.8: `dim_mul_tracePairing_composeShort`, `Moves.longSum_eq_tracePairing`), and the independence
of the vertex order (Lemma 4.2.1: `Locality.isTranspositionInvariant_of_finRotate`,
`Locality.isRelabelling_finRotate`).

The latter uses stellar equivalence (Theorem 3.2.1, of Alexander, Newman and Lickorish:
`Canon.Stellar.exists_common_subdivision`).  The link of an edge is a sphere and is exhausted by
discs, and so starring the edge is a chain of bistellar moves
(`Canon.Pachner.IsGoodFacets.transGen_starFacets`).

The dimension of the 2-category is non-zero by `IsPrefusion.bicategoryDim_ne_zero`.  Departure:
independence of the skeleton (Corollary 4.1.3) is deduced from the moves and the exchanges of
vertices (`Locality.hasValue_complexSum`), not from equivalent states (Lemma 4.1.2). -/
theorem exists_isStateSum_of_isOrientedPLHomeomorphic_proved (S : Pivotal P)
    (h : M.IsPrefusion k) (hS : S.IsSpherical) :
    Bicategory.dim B k ≠ 0 ∧ Nonempty (Skeleton M) ∧
      ∀ {X : Type u₁} [TopologicalSpace X] {Y : Type u₂} [TopologicalSpace Y]
        (T : TriangulationB X) (T' : TriangulationB Y),
        IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4 →
        IsSingularCombinatorialManifold T'.complex.toPreAbstractSimplicialComplex 4 →
        ∀ (o : T.Orientation 4) (o' : T'.Orientation 4),
          IsOrientedPLHomeomorphic o o' →
          ∀ Ω Ω' : Skeleton M, ∃ z : k, IsStateSum h S Ω o z ∧ IsStateSum h S Ω' o' z :=
  ⟨h.bicategoryDim_ne_zero P, nonempty_skeleton_semistrictMonoidal M,
    fun _ _ hm hm' _ _ he Ω Ω' =>
      Locality.exists_isStateSum_of_plHomeomorphic hS (Locality.hasLocalIdentities h S hS)
        (Locality.isTranspositionInvariant_of_finRotate hS fun n =>
        Locality.isRelabelling_finRotate h hS n) hm hm' he Ω Ω'⟩

end DouglasReutter
