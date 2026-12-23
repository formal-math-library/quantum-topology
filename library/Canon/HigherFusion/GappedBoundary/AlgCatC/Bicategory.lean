/-
The bicategories of 1-morphisms of the Morita 3-category of finitely cocomplete categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Cells
import Canon.TensorCat.BimoduleFunctorCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# 2-morphisms and 3-morphisms of `Alg₁(Cat_k)`

For tensor categories `A` and `B`, the bimodule categories from `A` to `B`, the right exact
bimodule functors between them and the bimodule transformations form a bicategory.

* `HigherFusion.BimodCatC.bicategory`: the bicategory structure.
* `HigherFusion.BimodCatC.HasAdjointChain f`: a 2-morphism is part of an infinite chain of
  adjunctions.
-/

namespace HigherFusion

open CategoryTheory TensorCat

universe w

variable {k : Type w} [Field k] {A B : TensorCatC k}

namespace BimodCatC

/-- The bicategory of 1-morphisms from `A` to `B` of `Alg₁(Cat_k)`: a 2-morphism is a functor
between bimodule categories that is linear, right exact and commutes coherently with both
actions, a 3-morphism a natural transformation compatible with these structures, and
composition of 2-morphisms is composition of functors.

See more: freed-teleman-gapped-boundary-3d p.4 -/
instance bicategory : Bicategory (BimodCatC k A B) where
  Hom M N := BimoduleFunctor k B.carrier A.carrier M.carrier N.carrier
  id M := BimoduleFunctor.id k B.carrier A.carrier M.carrier
  comp F G := BimoduleFunctor.comp F G
  homCategory _ _ := BimoduleFunctor.category
  whiskerLeft F _ _ η := BimoduleFunctor.whiskerLeft F η
  whiskerRight η H := BimoduleFunctor.whiskerRight η H
  associator F G H := BimoduleFunctor.associator F G H
  leftUnitor F := BimoduleFunctor.leftUnitor F
  rightUnitor F := BimoduleFunctor.rightUnitor F

section Components

open Bicategory

variable {M N P Q : BimodCatC k A B}

@[simp]
theorem id₂_val_app (f : M ⟶ N) (m : M.carrier) :
    (𝟙 f : f ⟶ f).1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem comp₂_val_app {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h) (m : M.carrier) :
    (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  rfl

@[simp]
theorem whiskerLeft_val_app (f : M ⟶ N) {g h : N ⟶ P} (η : g ⟶ h) (m : M.carrier) :
    (f ◁ η).1.app m = η.1.app (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem whiskerRight_val_app {f g : M ⟶ N} (η : f ⟶ g) (h : N ⟶ P) (m : M.carrier) :
    (η ▷ h).1.app m = h.toFunctor.map (η.1.app m) :=
  rfl

@[simp]
theorem associator_hom_val_app (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) (m : M.carrier) :
    (α_ f g h).hom.1.app m = 𝟙 (h.toFunctor.obj (g.toFunctor.obj (f.toFunctor.obj m))) :=
  rfl

@[simp]
theorem associator_inv_val_app (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) (m : M.carrier) :
    (α_ f g h).inv.1.app m = 𝟙 (h.toFunctor.obj (g.toFunctor.obj (f.toFunctor.obj m))) :=
  rfl

@[simp]
theorem leftUnitor_hom_val_app (f : M ⟶ N) (m : M.carrier) :
    (λ_ f).hom.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem leftUnitor_inv_val_app (f : M ⟶ N) (m : M.carrier) :
    (λ_ f).inv.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem rightUnitor_hom_val_app (f : M ⟶ N) (m : M.carrier) :
    (ρ_ f).hom.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

@[simp]
theorem rightUnitor_inv_val_app (f : M ⟶ N) (m : M.carrier) :
    (ρ_ f).inv.1.app m = 𝟙 (f.toFunctor.obj m) :=
  rfl

end Components

/-- A 2-morphism `f` of `Alg₁(Cat_k)` is part of an infinite chain of adjunctions
`⋯ ⊣ fᴸ ⊣ f ⊣ fᴿ ⊣ ⋯` in the bicategory of bimodule categories: there are 2-morphisms `F n`
parallel to `f` and `G n` in the other direction, with `F 0 = f` and adjunctions `F n ⊣ G n`
and `G n ⊣ F (n + 1)` for every integer `n`, the units and counits being 3-morphisms.

See more: dsps-dualizable-tensor-categories p.21 -/
def HasAdjointChain {M N : BimodCatC k A B} (f : M ⟶ N) : Prop :=
  ∃ (F : ℤ → (M ⟶ N)) (G : ℤ → (N ⟶ M)), F 0 = f ∧
    ∀ n : ℤ, Nonempty (Bicategory.Adjunction (F n) (G n)) ∧
      Nonempty (Bicategory.Adjunction (G n) (F (n + 1)))

end BimodCatC

end HigherFusion
