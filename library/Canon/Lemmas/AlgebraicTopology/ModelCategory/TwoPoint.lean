import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Three model structures on the order `false ≤ true`

The two-element order `Bool`, seen as a category, has exactly one morphism that is not an
isomorphism, the arrow `false ⟶ true`. It carries two model structures in which every morphism
is a cofibration, and one, `cofIso`, in which the cofibrations are the isomorphisms and every
morphism is a fibration and a weak equivalence. The first two are:

* `fibIso`: every morphism is a weak equivalence and the fibrations are the isomorphisms;
* `weqIso`: the weak equivalences are the isomorphisms and every morphism is a fibration.

They are small models in which a class of the structure is proper, used to separate definitions
of classes of morphisms in diagram categories from wrong variants.
-/

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.TwoPoint

/-- The morphism `false ⟶ true` of the order `Bool`. -/
def arrow : (false : Bool) ⟶ true :=
  homOfLE (Bool.false_le true)

/-- The morphism `false ⟶ true` of `Bool` is not an isomorphism. -/
theorem not_isIso_arrow : ¬ IsIso arrow := fun h ↦
  absurd (leOfHom (inv arrow)) (by decide)

/-- The morphism `false ⟶ true` of `Bool` does not lift on the left against itself. -/
theorem not_hasLiftingProperty_arrow : ¬ HasLiftingProperty arrow arrow := fun h ↦
  absurd (leOfHom (CommSq.mk (Subsingleton.elim (𝟙 _ ≫ arrow) (arrow ≫ 𝟙 _))).lift) (by decide)

/-- The model structure on `Bool` in which every morphism is a cofibration and a weak
equivalence, and the fibrations are the isomorphisms. -/
@[reducible] def fibIso : ModelCategory Bool where
  categoryWithFibrations := ⟨isomorphisms _⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithWeakEquivalences := ⟨⊤⟩
  cm2 := inferInstanceAs (⊤ : MorphismProperty Bool).HasTwoOutOfThreeProperty
  cm3a := ⟨fun _ _ ↦ trivial⟩
  cm3b := inferInstanceAs (isomorphisms Bool).IsStableUnderRetracts
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm4b i p _ hp _ := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, by simp, ⟨trivial, trivial⟩, isomorphisms.infer_property _⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, by simp, trivial, ⟨isomorphisms.infer_property _, trivial⟩⟩⟩⟩

/-- The model structure on `Bool` in which every morphism is a cofibration and a fibration, and
the weak equivalences are the isomorphisms. -/
@[reducible] def weqIso : ModelCategory Bool where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithWeakEquivalences := ⟨isomorphisms _⟩
  cm2 := inferInstanceAs (isomorphisms Bool).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Bool).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i p _ hi _ := by
    have : IsIso i := hi.mem
    infer_instance
  cm4b i p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, by simp, ⟨trivial, isomorphisms.infer_property _⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, by simp, trivial, ⟨trivial, isomorphisms.infer_property _⟩⟩⟩⟩

/-- The model structure on `Bool` in which every morphism is a fibration and a weak equivalence
and the cofibrations are the isomorphisms. -/
@[reducible] def cofIso : ModelCategory Bool where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨isomorphisms _⟩
  categoryWithWeakEquivalences := ⟨⊤⟩
  cm2 := inferInstanceAs (⊤ : MorphismProperty Bool).HasTwoOutOfThreeProperty
  cm3a := ⟨fun _ _ ↦ trivial⟩
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := inferInstanceAs (isomorphisms Bool).IsStableUnderRetracts
  cm4a i p hi _ _ := by
    have : IsIso i := hi.mem
    infer_instance
  cm4b i p hi _ _ := by
    have : IsIso i := hi.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, by simp, ⟨isomorphisms.infer_property _, trivial⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, by simp, isomorphisms.infer_property _, ⟨trivial, trivial⟩⟩⟩⟩

/-- The diagram on the discrete category `Bool` with both values `false`. -/
def source : Discrete Bool ⥤ Bool :=
  Discrete.functor fun _ ↦ false

/-- The diagram on the discrete category `Bool` with the values `false` and `true`. -/
def target : Discrete Bool ⥤ Bool :=
  Discrete.functor id

/-- The morphism of diagrams with components the identity of `false` and the arrow
`false ⟶ true`. -/
def mixed : source ⟶ target :=
  Discrete.natTrans fun b ↦ homOfLE (Bool.false_le b.as)

/-- The component of `mixed` at `false` is an isomorphism. -/
theorem isIso_mixed_false : IsIso (mixed.app ⟨false⟩) :=
  ⟨homOfLE (le_refl false), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The component of `mixed` at `true` is not an isomorphism. -/
theorem not_isIso_mixed_true : ¬ IsIso (mixed.app ⟨true⟩) :=
  not_isIso_arrow

end HomotopicalAlgebra.TwoPoint
