import Canon.CategoryTheory.Enriched.BasedSpace
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Free enriched diagrams

* `CategoryTheory.EnrichedDiagram.evaluation`: evaluation of enriched diagrams at an object.
* `CategoryTheory.EnrichedDiagram.free`: the free functor `A ↦ A ⊗ J(a, -)`, with its adjunction
  `freeAdjunction` to evaluation at `a`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.EnrichedDiagram

variable {V : Type*} [Category V] [MonoidalCategory V] {J : Type*} [EnrichedCategory V J]

/-- Evaluation at an object `a`. -/
@[simps]
def evaluation (a : J) : EnrichedDiagram V J ⥤ V where
  obj Y := Y.obj a
  map f := Hom.app f a

/-- The free diagram on `A` at `a`: its value at `b` is `A ⊗ J(a, b)`, acted on by composition. -/
def freeObj (a : J) (A : V) : EnrichedDiagram V J where
  obj b := A ⊗ (a ⟶[V] b)
  act b c := (α_ A _ _).hom ≫ A ◁ eComp V a b c
  act_id b := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
      ← cancel_epi (ρ_ (A ⊗ (a ⟶[V] b))).inv, Iso.inv_hom_id]
    have := e_comp_id V a b
    rw [rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, this,
      whiskerLeft_id]
  act_comp b c d := by
    simp only [comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, associator_naturality_right_assoc]
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← e_assoc V a b c d]
    simp only [whiskerLeft_comp]
    monoidal

/-- The free functor at `a`. -/
def free (a : J) : V ⥤ EnrichedDiagram V J where
  obj A := freeObj a A
  map {A B} f :=
    { app b := f ▷ _
      comm b c := by
        change ((α_ A _ _).hom ≫ A ◁ eComp V a b c) ≫ f ▷ _ =
          f ▷ _ ▷ _ ≫ (α_ B _ _).hom ≫ B ◁ eComp V a b c
        rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc] }
  map_id A := by
    ext b
    exact id_whiskerRight A _
  map_comp f g := by
    ext b
    exact comp_whiskerRight f g _

/-- A map out of `A ⊗ J(a, -)` is determined by its restriction along the identity of `a`. -/
def freeHomEquiv (a : J) (A : V) (Y : EnrichedDiagram V J) :
    (freeObj a A ⟶ Y) ≃ (A ⟶ Y.obj a) where
  toFun f := (ρ_ A).inv ≫ A ◁ eId V a ≫ (Hom.app f a : A ⊗ (a ⟶[V] a) ⟶ Y.obj a)
  invFun g :=
    { app b := g ▷ (a ⟶[V] b) ≫ Y.act a b
      comm b c := by
        change ((α_ A _ _).hom ≫ A ◁ eComp V a b c) ≫ g ▷ _ ≫ Y.act a c =
          (g ▷ _ ≫ Y.act a b) ▷ _ ≫ Y.act b c
        rw [comp_whiskerRight, Category.assoc, Category.assoc, whisker_exchange_assoc,
          Y.act_comp, associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc] }
  left_inv f := by
    ext b
    have key : ∀ (φ : A ⊗ (a ⟶[V] a) ⟶ Y.obj a) (ψ : A ⊗ (a ⟶[V] b) ⟶ Y.obj b),
        ((α_ A _ _).hom ≫ A ◁ eComp V a a b) ≫ ψ = φ ▷ _ ≫ Y.act a b →
          ((ρ_ A).inv ≫ A ◁ eId V a ≫ φ) ▷ _ ≫ Y.act a b = ψ := by
      intro φ ψ h
      have e : (ρ_ A).inv ▷ (a ⟶[V] b) ≫ (α_ A (𝟙_ V) (a ⟶[V] b)).hom =
          A ◁ (λ_ (a ⟶[V] b)).inv := by monoidal
      rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← h, Category.assoc,
        associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, reassoc_of% e,
        ← whiskerLeft_comp_assoc, e_id_comp, whiskerLeft_id, Category.id_comp]
    exact key _ _ (Hom.comm f a b)
  right_inv g := by
    change (ρ_ A).inv ≫ A ◁ eId V a ≫ g ▷ _ ≫ Y.act a a = g
    rw [whisker_exchange_assoc, Y.act_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The free functor at `a` is left adjoint to evaluation at `a`. -/
def freeAdjunction (a : J) : free (V := V) a ⊣ evaluation a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv a
      homEquiv_naturality_left_symm {A B Y} f g := by
        ext b
        exact comp_whiskerRight_assoc f g _ _
      homEquiv_naturality_right {A Y Z} f g := by
        have key : ∀ (φ : A ⊗ (a ⟶[V] a) ⟶ Y.obj a) (ψ : Y.obj a ⟶ Z.obj a),
            (ρ_ A).inv ≫ A ◁ eId V a ≫ φ ≫ ψ = ((ρ_ A).inv ≫ A ◁ eId V a ≫ φ) ≫ ψ :=
          fun _ _ => by simp only [Category.assoc]
        exact key _ _ }

end CategoryTheory.EnrichedDiagram
