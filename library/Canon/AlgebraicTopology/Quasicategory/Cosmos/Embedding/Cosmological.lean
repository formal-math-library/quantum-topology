import Canon.AlgebraicTopology.Quasicategory.Cosmos.Embedding
import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms

universe w w' v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite MonoidalCategory
  HomotopicalAlgebra

namespace CategoryTheory.Subcategory

open InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `ℒ ⊂ K` is a cosmologically embedded ∞-cosmos (`ℒ ↪ K` a cosmological embedding): replete
in the ∞-cosmos `K` and closed under flexible weighted limits.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 196.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, after Remark 4.5.
Catalogue: ht-def-cosmologically-embedded-cosmos-and-cosmological-embedding. -/
structure IsCosmologicallyEmbedded [CategoryWithFibrations C] [InfinityCosmos C]
    (S : Subcategory C) : Prop where
  /-- `ℒ` is replete in `K`. -/
  isReplete : S.IsReplete
  /-- `ℒ` is closed under flexible weighted limits in `K`. -/
  isClosedUnderFlexibleLimits : S.IsClosedUnderFlexibleLimits

end CategoryTheory.Subcategory
