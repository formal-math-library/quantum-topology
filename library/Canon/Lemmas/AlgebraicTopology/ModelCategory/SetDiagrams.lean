import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Canon.Lemmas.AlgebraicTopology.ModelCategory.SetArrows
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# A model structure on diagrams of sets

Diagrams of sets on a small category have a model structure with every morphism a weak
equivalence, the componentwise surjections as fibrations, and the morphisms lifting against
these as cofibrations.
-/

namespace HomotopicalAlgebra.SetArrows

open CategoryTheory Limits MorphismProperty

/-- The projective model structure on diagrams of sets on a small category, for the structure on
sets whose cofibrations are the injections and whose fibrations are the surjections. -/
@[reducible] def diagrams (I : Type) [SmallCategory I] : ModelCategory (I ⥤ Type) :=
  letI := monoEpi
  { categoryWithFibrations := ⟨diagramFibrations I⟩
    categoryWithCofibrations := ⟨diagramCofibrations I⟩
    categoryWithWeakEquivalences := ⟨⊤⟩
    cm2 := inferInstanceAs (⊤ : MorphismProperty (I ⥤ Type)).HasTwoOutOfThreeProperty
    cm3a := ⟨fun _ _ ↦ trivial⟩
    cm3b := ⟨fun h hg j ↦
      (fibrations Type).of_retract (h.map ((evaluation I Type).obj j)) (hg j)⟩
    cm3c := inferInstanceAs
      (diagramFibrations I ⊓ diagramWeakEquivalences I).llp.IsStableUnderRetracts
    cm4a := fun _ p hi _ hp ↦ hi.mem p ⟨hp.mem, fun _ ↦ trivial⟩
    cm4b := fun _ p hi hp _ ↦ hi.mem p ⟨hp.mem, fun _ ↦ trivial⟩
    cm5a := ⟨fun f ↦ ⟨⟨_, toMiddle _ _, fromMiddle f, toMiddle_fromMiddle f,
      ⟨fun _ _ p hp ↦ hasLiftingProperty_toMiddle p hp.1, trivial⟩,
      epi_fromMiddle_app f⟩⟩⟩
    cm5b := ⟨fun f ↦ ⟨⟨_, toMiddle _ _, fromMiddle f, toMiddle_fromMiddle f,
      fun _ _ p hp ↦ hasLiftingProperty_toMiddle p hp.1,
      ⟨epi_fromMiddle_app f, trivial⟩⟩⟩⟩ }

end HomotopicalAlgebra.SetArrows
