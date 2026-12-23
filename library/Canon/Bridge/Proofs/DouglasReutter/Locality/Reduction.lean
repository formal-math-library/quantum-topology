/-
The two invariance results reduced to the local identities and the transpositions.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Assembly
import Canon.Bridge.Proofs.DouglasReutter.Pachner.Main
import Canon.Lemmas.DouglasReutter.Locality.StateSum

/-!
# Invariance of the state sum from the local identities

The state sum of a skeleton is the sum over labellings, so it is unchanged by bistellar moves
and, as piecewise linearly homeomorphic singular combinatorial 4-manifolds are bistellar
equivalent, independent of the triangulation, as soon as the three local identities and the
invariance under transpositions hold.

* `DouglasReutter.Locality.isStateSum_stateSum`: singular combinatorial manifolds have a value.
* `DouglasReutter.Locality.exists_isStateSum_of_bistellar`: bistellar equivalence.
* `DouglasReutter.Locality.exists_isStateSum_of_plHomeomorphic`: triangulation independence.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal TriangulationB
open PreAbstractSimplicialComplex (IsSingularCombinatorialManifold)

universe w' w v u u₁ u₂

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : B, Linear k (a ⟶ b)]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P}
  {X : Type u₁} [TopologicalSpace X] {Y : Type u₂} [TopologicalSpace Y]
  {T : TriangulationB X} {T' : TriangulationB Y}

/-- A singular combinatorial 4-manifold with an orientation has a state sum. -/
theorem isStateSum_stateSum (hS : S.IsSpherical)
    (hm : IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4)
    (o : T.Orientation 4) (Ω : Skeleton M) :
    IsStateSum h S Ω o (stateSum h S hS (card_simplex_le_two hm o) Ω o) :=
  ⟨hS, card_simplex_le_two hm o, rfl⟩

open scoped Classical in
/-- **Bistellar equivalent oriented singular combinatorial 4-manifolds have one state sum**,
whatever the skeletons. -/
theorem exists_isStateSum_of_bistellar (hS : S.IsSpherical) (hI : HasLocalIdentities h S)
    (hT : IsTranspositionInvariant h S)
    (hm : IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4)
    (hm' : IsSingularCombinatorialManifold T'.complex.toPreAbstractSimplicialComplex 4)
    {o : T.Orientation 4} {o' : T'.Orientation 4} (he : IsOrientedBistellarEquivalent o o')
    (Ω Ω' : Skeleton M) : ∃ z : k, IsStateSum h S Ω o z ∧ IsStateSum h S Ω' o' z := by
  refine ⟨_, isStateSum_stateSum hS hm o Ω, ?_⟩
  convert isStateSum_stateSum hS hm' o' Ω' using 1
  obtain ⟨l⟩ := nonempty_label_ofSkeleton h Ω
  obtain ⟨l'⟩ := nonempty_label_ofSkeleton h Ω'
  let σ : Finset (Fin T.numVertices) → ℤˣ := fun s =>
    if hs : s ∈ T.complex.faces ∧ s.card = 4 + 1 then o.sign ⟨s, hs⟩ else 1
  let σ' : Finset (Fin T'.numVertices) → ℤˣ := fun s =>
    if hs : s ∈ T'.complex.faces ∧ s.card = 4 + 1 then o'.sign ⟨s, hs⟩ else 1
  have hσ : ∀ s : T.Simplex 4, σ s.1 = o.sign s := fun s => dif_pos s.2
  have hσ' : ∀ s : T'.Simplex 4, σ' s.1 = o'.sign s := fun s => dif_pos s.2
  have hD : ∀ s, s ∈ Finset.univ.filter (fun s => s ∈ T.complex.faces) ↔ s ∈ T.complex.faces :=
    fun s => by simp
  have hD' : ∀ s, s ∈ Finset.univ.filter (fun s => s ∈ T'.complex.faces) ↔ s ∈ T'.complex.faces :=
    fun s => by simp
  rw [stateSum_eq_complexSum h S hS (card_simplex_le_two hm o) Ω o hσ hD fun _ => l,
    stateSum_eq_complexSum h S hS (card_simplex_le_two hm' o') Ω' o' hσ' hD' fun _ => l']
  exact complexSum_eq_of_isOrientedBistellarEquivalent hI hT hm hm' he Ω Ω' hσ hσ' hD hD' _ _

/-- **The state sum is independent of the triangulation**: orientation-preserving piecewise
linearly homeomorphic singular combinatorial 4-manifolds have one state sum. -/
theorem exists_isStateSum_of_plHomeomorphic (hS : S.IsSpherical) (hI : HasLocalIdentities h S)
    (hT : IsTranspositionInvariant h S)
    (hm : IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4)
    (hm' : IsSingularCombinatorialManifold T'.complex.toPreAbstractSimplicialComplex 4)
    {o : T.Orientation 4} {o' : T'.Orientation 4} (he : IsOrientedPLHomeomorphic o o')
    (Ω Ω' : Skeleton M) : ∃ z : k, IsStateSum h S Ω o z ∧ IsStateSum h S Ω' o' z :=
  exists_isStateSum_of_bistellar hS hI hT hm hm'
    (SingularPachner.isOrientedBistellarEquivalent_of_isOrientedPLHomeomorphic hm hm' he) Ω Ω'

end DouglasReutter.Locality
