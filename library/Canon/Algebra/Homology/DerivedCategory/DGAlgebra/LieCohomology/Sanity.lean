import Canon.Algebra.Homology.DerivedCategory.DGAlgebra.LieCohomology

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace LieAlgebra.Sanity

variable {k : Type u} [Field k] {h : Type u} [LieRing h] [LieAlgebra k h] {ι : Type u}
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {P : ProfiniteStructure k h ι}
  {V : SSet.Vect.{u} k}

/-- The heart of `h-mod` is discrete uniformly on finite sets: finitely many vectors of a heart
object are killed by one `h_i` (the family `h_i` being directed and decreasing).
Catalogue: rt-con-lie-algebra-cohomology. -/
theorem exists_ideal_smul_eq_zero (D : CohomologyFunctor P V)
    (X : SSet.hoFunctor.obj D.tStructure.heart.toSSet)
    (s : Finset (D.heartEquiv.functor.obj X).obj) :
    ∃ i, ∀ m ∈ s, ∀ x ∈ P.ideal i, UniversalEnvelopingAlgebra.ι k x • m = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, fun _ hm => absurd hm (Finset.notMem_empty _)⟩
  | insert m s _ ih =>
    obtain ⟨i, hi⟩ := (D.heartEquiv.functor.obj X).property m
    obtain ⟨j, hj⟩ := ih
    obtain ⟨l, hil, hjl⟩ := directed_of (· ≤ ·) i j
    refine ⟨l, fun m' hm' x hx => ?_⟩
    rcases Finset.mem_insert.1 hm' with rfl | hm'
    · exact hi x (P.antitone hil hx)
    · exact hj m' hm' x (P.antitone hjl hx)

/-- The trivial representation is non-zero and one-dimensional: any non-zero vector of its image
in the heart spans it over `k`.
Catalogue: rt-con-lie-algebra-cohomology. -/
theorem triv_span (D : CohomologyFunctor P V) :
    Nontrivial (D.heartEquiv.functor.obj ((SSet.hoFunctor.obj.equiv _).symm
      ⟨_, D.triv_mem_heart⟩)).obj ∧
    ∀ m ≠ (0 : (D.heartEquiv.functor.obj ((SSet.hoFunctor.obj.equiv _).symm
      ⟨_, D.triv_mem_heart⟩)).obj), ∀ m', ∃ c : k,
        m' = algebraMap k (UniversalEnvelopingAlgebra k h) c • m := by
  obtain ⟨m₀, hm₀, hspan⟩ := D.heartEquiv_triv
  refine ⟨⟨m₀, 0, hm₀⟩, fun m hm m' => ?_⟩
  obtain ⟨⟨c, rfl⟩, -⟩ := hspan m
  obtain ⟨⟨c', rfl⟩, -⟩ := hspan m'
  have hc : c ≠ 0 := by
    rintro rfl
    exact hm (by rw [map_zero, zero_smul])
  refine ⟨c' * c⁻¹, ?_⟩
  rw [smul_smul, ← map_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- `h-mod` has a small set of compact generators containing the trivial representation `k`.
Catalogue: rt-con-lie-algebra-cohomology. -/
theorem exists_compact_generators_triv (D : CohomologyFunctor P V) :
    ∃ S : Set (D.cat.carrier _⦋0⦌), Small.{u} S ∧ D.triv ∈ S ∧
      (∀ s ∈ S, SSet.IsCompactObject.{u} s) ∧
      ∀ c : D.cat.carrier _⦋0⦌, (∀ s ∈ S, ∀ t, Relation.ReflTransGen D.cat.carrier.IsLoop s t →
        SSet.trivialFibrations
          (SemiCartesianMonoidalCategory.toUnit (D.cat.carrier.homSpace t c))) →
        D.cat.carrier.IsZeroObject c := by
  obtain ⟨-, -, S, hS, hc, hgen⟩ := D.isCompactlyGenerated
  refine ⟨insert D.triv S, inferInstance, Set.mem_insert _ _, ?_, fun c hc' => ?_⟩
  · rintro s (rfl | hs)
    · exact D.isCompactObject_triv
    · exact hc s hs
  · exact hgen c fun s hs => hc' s (Set.mem_insert_of_mem _ hs)

end LieAlgebra.Sanity

