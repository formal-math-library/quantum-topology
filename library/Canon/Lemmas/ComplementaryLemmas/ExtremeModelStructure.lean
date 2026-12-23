import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

/-!
# A model structure with few fibrations

Every category with finite limits and colimits has a model structure in which all maps are weak
equivalences and cofibrations, and only the isomorphisms are fibrations. It serves for examples of
objects that are not fibrant.
-/

universe v u

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace ComplementaryLemmas

variable (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]

/-- The model structure in which all maps are weak equivalences and cofibrations. -/
@[instance_reducible]
def allCofibrations : ModelCategory C where
  categoryWithWeakEquivalences := ⟨⊤⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithFibrations := ⟨isomorphisms C⟩
  cm2 := by
    change (⊤ : MorphismProperty C).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    exact ⟨fun _ _ => trivial⟩
  cm3b := by
    change (isomorphisms C).IsStableUnderRetracts
    infer_instance
  cm3c := by
    exact ⟨fun _ _ => trivial⟩
  cm4a _ p _ _ h := by
    have : IsIso p := h.1
    infer_instance
  cm4b _ p _ h _ := by
    have : IsIso p := h.1
    infer_instance
  cm5a := by
    exact ⟨fun f => ⟨⟨_, f, 𝟙 _, Category.comp_id f, ⟨trivial, trivial⟩,
      (inferInstance : IsIso (𝟙 _))⟩⟩⟩
  cm5b := by
    exact ⟨fun f => ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
      ⟨(inferInstance : IsIso (𝟙 _)), trivial⟩⟩⟩⟩

attribute [local instance] allCofibrations

variable {C}

theorem isCofibrant_allCofibrations (X : C) : IsCofibrant X :=
  ⟨trivial⟩

/-- Only the terminal objects are fibrant. -/
theorem isIso_terminal_from_of_isFibrant (X : C) [h : IsFibrant X] : IsIso (terminal.from X) :=
  h.1

end ComplementaryLemmas
