import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms
import Canon.AlgebraicTopology.Quasicategory.Cosmos.HomotopyTwoCategory


universe w v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory HomotopicalAlgebra

/-- The isofibrations of quasi-categories are the fibrations of the Joyal model structure. -/
local instance SSet.QCat.categoryWithFibrations : CategoryWithFibrations SSet.QCat.{u} :=
  ⟨fun _ _ f ↦ SSet.joyalFibrations f.hom⟩

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]

/-- The *biequivalences* among the quasi-pseudofunctors to an ∞-cosmos: every functor space maps by
an equivalence, and each object of the ∞-cosmos is equivalent to a value (Riehl–Verity, *Elements of
∞-category theory*, Definition 10.4.8). The domain need not be an ∞-cosmos, only enriched in
quasi-categories (Remark 10.4.9). -/
def QuasiPseudofunctor.IsCosmosBiequivalence [CategoryWithFibrations D]
    (G : QuasiPseudofunctor C D) : Prop :=
  IsQuasicategoricallyEnriched C ∧ InfinityCosmos D ∧ G.IsBiequivalence

structure SimplicialCatWithIsofibrations where
  carrier : Type (v + 1)
  [category : Category.{v} carrier]
  [simplicial : SimplicialCategory carrier]
  [fibrations : CategoryWithFibrations carrier]

attribute [instance] SimplicialCatWithIsofibrations.category
  SimplicialCatWithIsofibrations.simplicial SimplicialCatWithIsofibrations.fibrations

namespace SimplicialCatWithIsofibrations

def CosmoBiequivalent (X Y : SimplicialCatWithIsofibrations.{v}) : Prop :=
  InfinityCosmos X.carrier ∧ InfinityCosmos Y.carrier ∧
    Relation.EqvGen (fun X Y : SimplicialCatWithIsofibrations.{v} ↦
      InfinityCosmos X.carrier ∧ InfinityCosmos Y.carrier ∧
        ∃ F : EnrichedFunctor SSet.{v} X.carrier Y.carrier, F.IsCosmologicalBiequivalence) X Y

def qcatCosmos : SimplicialCatWithIsofibrations.{u} := ⟨SSet.QCat.{u}⟩

def IsCosmosOfInfinityOneCategories (X : SimplicialCatWithIsofibrations.{u}) : Prop :=
  X.CosmoBiequivalent qcatCosmos

end SimplicialCatWithIsofibrations

end CategoryTheory.SimplicialCategory
