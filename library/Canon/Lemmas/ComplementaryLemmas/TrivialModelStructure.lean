import Canon.CategoryTheory.SmallObject.RelativeSmall
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Trivial model structures

* `isoModelCategory`: the weak equivalences are the isomorphisms, and all maps are cofibrations and
  fibrations.
* `allModelCategory`: all maps are weak equivalences and fibrations, and the cofibrations are the
  isomorphisms.
* `isSmallRelativeTo`: a set is small relative to every class of maps.
-/

namespace ComplementaryLemmas.TrivialModelStructure

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

variable (C : Type u) [Category.{v} C] [HasFiniteLimits C] [HasFiniteColimits C]

/-- The model structure with the isomorphisms as weak equivalences, in which all maps are
cofibrations and fibrations. -/
abbrev isoModelCategory : ModelCategory C where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithWeakEquivalences := ⟨isomorphisms C⟩
  cm2 := inferInstanceAs (isomorphisms C).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms C).IsStableUnderRetracts
  cm3b := ⟨fun _ _ => trivial⟩
  cm3c := ⟨fun _ _ => trivial⟩
  cm4a i _ _ h _ := have : IsIso i := h.mem; inferInstance
  cm4b _ p _ _ h := have : IsIso p := h.mem; inferInstance
  cm5a := ⟨fun f => ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f => ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

/-- The model structure in which all maps are weak equivalences and fibrations, with the
isomorphisms as cofibrations. -/
abbrev allModelCategory : ModelCategory C where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨isomorphisms C⟩
  categoryWithWeakEquivalences := ⟨⊤⟩
  cm2 :=
    { comp_mem _ _ _ _ := trivial
      of_postcomp _ _ _ _ := trivial
      of_precomp _ _ _ _ := trivial }
  cm3a := ⟨fun _ _ => trivial⟩
  cm3b := ⟨fun _ _ => trivial⟩
  cm3c := inferInstanceAs (isomorphisms C).IsStableUnderRetracts
  cm4a i _ h _ _ := have : IsIso i := h.mem; inferInstance
  cm4b i _ h _ _ := have : IsIso i := h.mem; inferInstance
  cm5a := ⟨fun f => ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨isomorphisms.infer_property (𝟙 _), trivial⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f => ⟨⟨_, 𝟙 _, f, Category.id_comp f, isomorphisms.infer_property (𝟙 _),
    ⟨trivial, trivial⟩⟩⟩⟩

/-- A set is small relative to every class of maps of sets. -/
theorem isSmallRelativeTo (W : MorphismProperty (Type u)) (X : Type u) :
    IsSmallRelativeTo.{u} W X := by
  obtain ⟨κ, hκ, hX⟩ := HasCardinalLT.exists_regular_cardinal X
  have : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨κ, ⟨hκ⟩, fun μ _ hμ F _ _ => ?_⟩
  have := hX.isCardinalPresentable
  have : IsCardinalFiltered μ.ord.ToType κ := .of_le _ hμ
  have := (coyoneda.obj (Opposite.op X)).preservesColimitsOfShape_of_isCardinalAccessible κ
    μ.ord.ToType
  infer_instance

end ComplementaryLemmas.TrivialModelStructure
