import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory
import Mathlib.CategoryTheory.PathCategory.Basic


universe u v

open CategoryTheory Opposite Simplicial

namespace SSet.stdSimplex

def spine (n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex :=
  face {0} ⊔ ⨆ i : Fin n, face {i.castSucc, i.succ}

end SSet.stdSimplex

namespace HomotopicalAlgebra

structure ModelStructureClasses (C : Type u) [Category.{v} C] where
  weakEquivalences : MorphismProperty C
  cofibrations : MorphismProperty C
  fibrations : MorphismProperty C

end HomotopicalAlgebra

namespace CategoryTheory

namespace SimplicialPresheaf

open HomotopicalAlgebra SSet.modelCategoryQuillen

variable (J : Type u) [Category.{v} J]

def projectiveFibrations : MorphismProperty (J ⥤ SSet.{u}) :=
  (fibrations SSet.{u}).functorCategory J

def projectiveCofibrations : MorphismProperty (J ⥤ SSet.{u}) :=
  (projectiveFibrations J ⊓ injectiveWeakEquivalences J).llp

def injectiveModelStructure : ModelStructureClasses (J ⥤ SSet.{u}) :=
  ⟨injectiveWeakEquivalences J, injectiveCofibrations J, injectiveFibrations J⟩

def projectiveModelStructure : ModelStructureClasses (J ⥤ SSet.{u}) :=
  ⟨injectiveWeakEquivalences J, projectiveCofibrations J, projectiveFibrations J⟩

def segalSpineMaps : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.ofHoms fun n : ℕ => discrete.map (SSet.stdSimplex.spine n).ι

def segalInjectiveModelStructure : ModelStructureClasses (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  ⟨localWeakEquivalences segalSpineMaps, injectiveCofibrations _, localFibrations segalSpineMaps⟩

def segalProjectiveModelStructure : ModelStructureClasses (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  ⟨localWeakEquivalences segalSpineMaps, projectiveCofibrations _,
    (projectiveCofibrations _ ⊓ localWeakEquivalences segalSpineMaps).rlp⟩

end SimplicialPresheaf

def MorphismProperty.IsSaturatedIff {C : Type u} [Category.{v} C] (W : MorphismProperty C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f ↔ IsIso (W.Q.map f)

namespace SimplicialObject

variable (X : SimplicialObject TopCat.{u})

def MappingQuiver : Type u := X _⦋0⦌

instance : Quiver (MappingQuiver X) where
  Hom x y := ZerothHomotopy (X.MappingSpace x y)

abbrev CompleteSegalSpace : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : SimplicialObject TopCat.{u} => X.IsCompleteSegalSpace

def CompleteSegalSpace.levelwiseWeakEquivalences : MorphismProperty CompleteSegalSpace.{u} :=
  fun _ _ f => ∀ n,
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (f.hom.app n))

def CompleteSegalSpace.inftyCat : SimplicialObject SSet.{u + 1} :=
  levelwiseWeakEquivalences.classificationDiagram

end SimplicialObject

end CategoryTheory
