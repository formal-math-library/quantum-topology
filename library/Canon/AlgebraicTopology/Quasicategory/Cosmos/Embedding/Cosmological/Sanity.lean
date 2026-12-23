import Canon.AlgebraicTopology.Quasicategory.Cosmos.Embedding.Cosmological
import Canon.AlgebraicTopology.Quasicategory.Cosmos.Embedding.Sanity
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

universe w w' v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite MonoidalCategory
  HomotopicalAlgebra

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A cosmologically embedded ∞-cosmos is closed under isomorphism. -/
theorem _root_.CategoryTheory.Subcategory.IsCosmologicallyEmbedded.obj_of_iso
    [CategoryWithFibrations C]
    [InfinityCosmos C] {S : Subcategory C} (hS : S.IsCosmologicallyEmbedded) {A B : C}
    (e : A ≅ B) (hA : A ∈ S.obj) : B ∈ S.obj :=
  (hS.isReplete.obj_hom_of_iso e hA).1

/-- The whole ∞-cosmos is cosmologically embedded in itself. -/
theorem wholeSubcategory_isCosmologicallyEmbedded [CategoryWithFibrations C] [InfinityCosmos C] :
    (wholeSubcategory C).IsCosmologicallyEmbedded :=
  ⟨wholeSubcategory_isReplete, fun _ _ _ _ _ _ _ _ ↦
    ⟨Set.mem_univ _, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩

end CategoryTheory.InfinityCosmos

namespace EmbeddingSanity

open SSet InfinityCosmos Bicategory

section PtCosmos

open CartesianMonoidalCategory

/-- Degenerate witness: the terminal ∞-cosmos `PtCat` is cosmologically embedded in itself. -/
theorem ptCosmos_embedded : (wholeSubcategory PtCat).IsCosmologicallyEmbedded :=
  wholeSubcategory_isCosmologicallyEmbedded

end PtCosmos

end EmbeddingSanity

