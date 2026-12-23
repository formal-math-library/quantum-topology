import Canon.Algebra.Homology.DerivedCategory.DGAlgebra

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
universe v u

namespace LieAlgebra
variable {k : Type u} [Field k] {h : Type u} [LieRing h] [LieAlgebra k h] {ι : Type u}
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

/-- Lie algebra cohomology `C^•(h, -) = Hom_{h-mod}(k, -) : h-mod ⟶ Vect`, for `h = lim h/h_i`
profinite-dimensional (`P`): a compactly generated DG category `h-mod` with heart the discrete
modules `P.moduleCat`, a compact `k` in the heart going to the trivial one-dimensional module, and
the mapping complex of `k` (the right adjoint of `- · k`).
See more: Raskin, *W-algebras and Whittaker categories*, §A.27, unnumbered.
Catalogue: rt-con-lie-algebra-cohomology. -/
structure CohomologyFunctor (P : ProfiniteStructure k h ι) (V : SSet.Vect.{u} k) where
  /-- The DG category `h-mod`. -/
  cat : SSet.DGCatCont.{u, u + 1} V.carrier V.monoidal
  /-- `h-mod` is compactly generated. -/
  isCompactlyGenerated : SSet.IsCompactlyGenerated.{u} cat.carrier
  tStructure : cat.carrier.TStructure
  /-- The heart of `h-mod` is the category of discrete `U(h)`-modules. -/
  heartEquiv : SSet.hoFunctor.obj tStructure.heart.toSSet ≌
    (ProfiniteStructure.moduleCat.{u, u, u, u} P).FullSubcategory
  /-- The trivial representation `k`. -/
  triv : cat.carrier _⦋0⦌
  triv_mem_heart : triv ∈ tStructure.heart.obj (op ⦋0⦌)
  heartEquiv_triv : ∃ m₀ : (heartEquiv.functor.obj ((SSet.hoFunctor.obj.equiv _).symm
      ⟨_, triv_mem_heart⟩)).obj, m₀ ≠ 0 ∧ ∀ m, (∃ c : k, m = algebraMap k
        (UniversalEnvelopingAlgebra k h) c • m₀) ∧ ∀ x : h, UniversalEnvelopingAlgebra.ι k x • m = 0
  isCompactObject_triv : SSet.IsCompactObject.{u} triv
  /-- `C^•(h, -) := Hom_{h-mod}(k, -)`. -/
  cochains : SSet.MonoidalData.LeftAction.MappingComplex cat.action triv

end LieAlgebra
