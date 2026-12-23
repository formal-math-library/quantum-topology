/-
The nerve of a category on which a monoidal category acts.
-/
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Tensor
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Actions of monoidal categories on nerves

The action of a monoidal category on a category is a map of nerves, and its associativity and its
unitality are homotopies.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.nerveAct`: the action on the nerve.
* `ComplementaryLemmas.NerveMonoidal.nerveActAssociator`, `nerveActUnitor`: the homotopies of its
  associativity and its unitality.
* `ComplementaryLemmas.NerveMonoidal.nerveActAssociator_component`, `nerveActUnitor_component`: their
  components are the structure isomorphisms of the action.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  MonoidalLeftAction

namespace ComplementaryLemmas.NerveMonoidal

variable (C M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
  [MonoidalLeftAction C M]

/-- The action `(c, m) ↦ c · m` as a functor of the pair. -/
@[simps]
def actionFunctor : C × M ⥤ M where
  obj p := p.1 ⊙ₗ p.2
  map f := f.1 ⊙ₗₘ f.2

/-- The functor `(c, c', m) ↦ (c ⊗ c') · m`. -/
@[simps]
def tensorActionFunctor : C × C × M ⥤ M where
  obj p := (p.1 ⊗ p.2.1) ⊙ₗ p.2.2
  map f := (f.1 ⊗ₘ f.2.1) ⊙ₗₘ f.2.2
  map_comp f g := by
    rw [← actionHom_comp, tensorHom_comp_tensorHom]
    rfl

/-- The functor `(c, c', m) ↦ c · (c' · m)`. -/
@[simps]
def iteratedActionFunctor : C × C × M ⥤ M where
  obj p := p.1 ⊙ₗ p.2.1 ⊙ₗ p.2.2
  map f := f.1 ⊙ₗₘ f.2.1 ⊙ₗₘ f.2.2

/-- The associativity of an action, natural in all three variables. -/
@[simps!]
def actionAssociator : tensorActionFunctor C M ≅ iteratedActionFunctor C M :=
  NatIso.ofComponents (fun p => αₗ p.1 p.2.1 p.2.2) fun f =>
    actionAssocIso_hom_naturality f.1 f.2.1 f.2.2

/-- The action of a monoidal category on a category, as a map of nerves. -/
def nerveAct : nerve C ⊗ nerve M ⟶ nerve M :=
  pairMap C M ≫ nerveMap (actionFunctor C M)

/-- The associativity of an action, as a homotopy of maps of nerves. -/
noncomputable def nerveActAssociator : Homotopy
    ((α_ (nerve C) (nerve C) (nerve M)).inv ≫ nerveTensor C ▷ nerve M ≫ nerveAct C M)
    (nerve C ◁ nerveAct C M ≫ nerveAct C M) :=
  natHomotopy (tripleMap C C M) (actionAssociator C M).hom rfl rfl

/-- The action of the unit, as a map of nerves. -/
theorem nerveMap_actionLeft_unit : 𝟙 (nerve M) ≫ nerveMap (actionLeft M (𝟙_ C)) =
    lift (const (nerveUnit C)) (𝟙 _) ≫ nerveAct C M := by
  ext n x
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (id_actionHom (𝟙_ C) _).symm

/-- The unitality of an action, as a homotopy of maps of nerves. -/
noncomputable def nerveActUnitor :
    Homotopy (lift (const (nerveUnit C)) (𝟙 _) ≫ nerveAct C M) (𝟙 (nerve M)) :=
  natHomotopy (𝟙 _) (actionUnitNatIso C M).hom (nerveMap_actionLeft_unit C M) rfl

section Edges

variable {C M}

/-- The action of an object on an object, on vertices of the nerve. -/
theorem nerveAct_mk₀ (c : C) (m : M) : (nerveAct C M).app (op ⦋0⦌)
    ((ComposableArrows.mk₀ c, ComposableArrows.mk₀ m) : (nerve C ⊗ nerve M) _⦋0⦌) =
      ComposableArrows.mk₀ (c ⊙ₗ m) :=
  ComposableArrows.ext₀ rfl

/-- The action of a morphism on a morphism, on edges of the nerve. -/
theorem nerveAct_mk₁ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    (nerveAct C M).app (op ⦋1⦌)
      ((ComposableArrows.mk₁ f, ComposableArrows.mk₁ g) : (nerve C ⊗ nerve M) _⦋1⦌) =
      ComposableArrows.mk₁ (f ⊙ₗₘ g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The components of the homotopy of associativity. -/
theorem nerveActAssociator_component (c c' : C) (m : M) :
    ((nerveActAssociator C M).component ((ComposableArrows.mk₀ c, ComposableArrows.mk₀ c',
      ComposableArrows.mk₀ m) : (nerve C ⊗ nerve C ⊗ nerve M) _⦋0⦌)).edge =
      ComposableArrows.mk₁ (αₗ c c' m).hom :=
  natHomotopy_component ..

/-- The components of the homotopy of unitality. -/
theorem nerveActUnitor_component (m : M) :
    ((nerveActUnitor C M).component (ComposableArrows.mk₀ m)).edge =
      ComposableArrows.mk₁ (λₗ m : 𝟙_ C ⊙ₗ m ≅ m).hom :=
  natHomotopy_component ..

end Edges

end ComplementaryLemmas.NerveMonoidal
