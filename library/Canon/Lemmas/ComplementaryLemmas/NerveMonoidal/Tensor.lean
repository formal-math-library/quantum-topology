/-
The nerve of a monoidal category.
-/
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Homotopy

/-!
# The tensor product on the nerve of a monoidal category

The tensor product of a monoidal category is a map of nerves, and the associator and the unitors are
homotopies.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.nerveTensor`: the tensor product on the nerve.
* `ComplementaryLemmas.NerveMonoidal.nerveAssociator`, `nerveLeftUnitor`, `nerveRightUnitor`: the
  homotopies of its associativity and its unitality.
* `ComplementaryLemmas.NerveMonoidal.nerveAssociator_component`, `nerveLeftUnitor_component`,
  `nerveRightUnitor_component`: their components are the associators and the unitors.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace ComplementaryLemmas.NerveMonoidal

section Product

variable (C D E : Type u) [Category.{v} C] [Category.{v} D] [Category.{v} E]

/-- A pair of chains of two categories as a chain of the product. -/
def pairMap : nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app _ := ↾fun p => p.1.prod' p.2
  naturality _ _ _ := rfl

/-- A triple of chains of three categories as a chain of the product. -/
def tripleMap : nerve C ⊗ nerve D ⊗ nerve E ⟶ nerve (C × D × E) where
  app _ := ↾fun p => p.1.prod' (p.2.1.prod' p.2.2)
  naturality _ _ _ := rfl

end Product

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a monoidal category on its nerve. -/
def nerveTensor : nerve C ⊗ nerve C ⟶ nerve C :=
  pairMap C C ≫ nerveMap (tensor C)

/-- The unit object of a monoidal category as a vertex of its nerve. -/
abbrev nerveUnit : (nerve C) _⦋0⦌ :=
  ComposableArrows.mk₀ (𝟙_ C)

/-- The tensor product with the unit on the left, as a map of nerves. -/
theorem nerveMap_tensorUnitLeft : 𝟙 (nerve C) ≫ nerveMap (tensorUnitLeft C) =
    lift (const (nerveUnit C)) (𝟙 _) ≫ nerveTensor C := by
  ext n x
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (id_tensorHom (𝟙_ C) _).symm

/-- The tensor product with the unit on the right, as a map of nerves. -/
theorem nerveMap_tensorUnitRight : 𝟙 (nerve C) ≫ nerveMap (tensorUnitRight C) =
    lift (𝟙 _) (const (nerveUnit C)) ≫ nerveTensor C := by
  ext n x
  exact CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (tensorHom_id _ (𝟙_ C)).symm

/-- The associator of a monoidal category, as a homotopy of maps of nerves. -/
noncomputable def nerveAssociator : Homotopy
    ((α_ (nerve C) (nerve C) (nerve C)).inv ≫ nerveTensor C ▷ nerve C ≫ nerveTensor C)
    (nerve C ◁ nerveTensor C ≫ nerveTensor C) :=
  natHomotopy (tripleMap C C C) (associatorNatIso C).hom rfl rfl

/-- The left unitor of a monoidal category, as a homotopy of maps of nerves. -/
noncomputable def nerveLeftUnitor :
    Homotopy (lift (const (nerveUnit C)) (𝟙 _) ≫ nerveTensor C) (𝟙 (nerve C)) :=
  natHomotopy (𝟙 _) (leftUnitorNatIso C).hom (nerveMap_tensorUnitLeft C) rfl

/-- The right unitor of a monoidal category, as a homotopy of maps of nerves. -/
noncomputable def nerveRightUnitor :
    Homotopy (lift (𝟙 _) (const (nerveUnit C)) ≫ nerveTensor C) (𝟙 (nerve C)) :=
  natHomotopy (𝟙 _) (rightUnitorNatIso C).hom (nerveMap_tensorUnitRight C) rfl

section Edges

variable {C}

/-- The tensor product of two objects, on vertices of the nerve. -/
theorem nerveTensor_mk₀ (x y : C) : (nerveTensor C).app (op ⦋0⦌)
    ((ComposableArrows.mk₀ x, ComposableArrows.mk₀ y) : (nerve C ⊗ nerve C) _⦋0⦌) =
      ComposableArrows.mk₀ (x ⊗ y) :=
  ComposableArrows.ext₀ rfl

/-- The tensor product of two morphisms, on edges of the nerve. -/
theorem nerveTensor_mk₁ {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') : (nerveTensor C).app (op ⦋1⦌)
    ((ComposableArrows.mk₁ f, ComposableArrows.mk₁ g) : (nerve C ⊗ nerve C) _⦋1⦌) =
      ComposableArrows.mk₁ (f ⊗ₘ g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The tensor product with a fixed object on the right, on edges of the nerve. -/
theorem tensorRight_mk₁ {x x' : C} (f : x ⟶ x') (y : C) :
    (lift (𝟙 _) (const (ComposableArrows.mk₀ y)) ≫ nerveTensor C).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (f ▷ y) :=
  ComposableArrows.ext₁ rfl rfl
    ((tensorHom_id f y).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The tensor product with a fixed object on the left, on edges of the nerve. -/
theorem tensorLeft_mk₁ (x : C) {y y' : C} (f : y ⟶ y') :
    (lift (const (ComposableArrows.mk₀ x)) (𝟙 _) ≫ nerveTensor C).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (x ◁ f) :=
  ComposableArrows.ext₁ rfl rfl
    ((id_tensorHom x f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The components of the homotopy of associativity are the associators. -/
theorem nerveAssociator_component (x y z : C) :
    ((nerveAssociator C).component ((ComposableArrows.mk₀ x, ComposableArrows.mk₀ y,
      ComposableArrows.mk₀ z) : (nerve C ⊗ nerve C ⊗ nerve C) _⦋0⦌)).edge =
      ComposableArrows.mk₁ (α_ x y z).hom :=
  natHomotopy_component ..

/-- The components of the homotopy of left unitality are the left unitors. -/
theorem nerveLeftUnitor_component (x : C) :
    ((nerveLeftUnitor C).component (ComposableArrows.mk₀ x)).edge =
      ComposableArrows.mk₁ (λ_ x).hom :=
  natHomotopy_component ..

/-- The components of the homotopy of right unitality are the right unitors. -/
theorem nerveRightUnitor_component (x : C) :
    ((nerveRightUnitor C).component (ComposableArrows.mk₀ x)).edge =
      ComposableArrows.mk₁ (ρ_ x).hom :=
  natHomotopy_component ..

end Edges

end ComplementaryLemmas.NerveMonoidal
