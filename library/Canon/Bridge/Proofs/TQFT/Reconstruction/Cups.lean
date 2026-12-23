/-
Self-duality of products of self-dual objects.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Reversal

/-!
# Self-duality of products of self-dual objects

For a reversal of morphisms, a cup of an object is a symmetric morphism out of the unit which
satisfies the zigzag equation with its reversal.  Cups are kept by unitary isomorphisms and the
products of cups are cups, so every family of self-dual colours has a cup.

## Main definitions

* `TensorReconstruction.Reversal.IsCup`.

## Main results

* `TensorReconstruction.Reversal.IsCup.tensor`, `TensorReconstruction.Reversal.IsCup.transport`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorReconstruction

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A zigzag of a cup and a cap. -/
abbrev zigzag {A : C} (c : 𝟙_ C ⟶ A ⊗ A) (e : A ⊗ A ⟶ 𝟙_ C) : A ⟶ A :=
  (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom

/-- Monoidal functors keep zigzags. -/
theorem map_zigzag {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]
    {A : D} (c : 𝟙_ D ⟶ A ⊗ A) (e : A ⊗ A ⟶ 𝟙_ D) :
    zigzag (ε F ≫ F.map c ≫ δ F A A) (μ F A A ≫ F.map e ≫ η F) = F.map (zigzag c e) := by
  simp only [zigzag, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp, comp_whiskerRight]

variable [SymmetricCategory C]

/-- The interchange of middle factors in either convention is the same morphism. -/
theorem tensorδ_eq_tensorμ (A B : C) : tensorδ A B A B = tensorμ A A B B := by
  simp only [tensorμ, tensorδ, ← SymmetricCategory.braiding_swap_eq_inv_braiding]

namespace Reversal

variable (R : Reversal C)

/-- A symmetric morphism out of the unit which is a duality with its reversal. -/
structure IsCup {A : C} (x : 𝟙_ C ⟶ A ⊗ A) : Prop where
  braid : x ≫ (β_ A A).hom = x
  zig : zigzag x (R.dag x) = 𝟙 A

/-- The product of two cups. -/
def tensorCup {A B : C} (x : 𝟙_ C ⟶ A ⊗ A) (y : 𝟙_ C ⟶ B ⊗ B) :
    𝟙_ C ⟶ (A ⊗ B) ⊗ (A ⊗ B) :=
  (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ tensorδ A B A B

/-- The interchange of middle factors is unitary. -/
theorem isUnitary_tensorμ (A B A' B' : C) :
    R.dag (tensorμ A B A' B') = tensorδ A B A' B' := by
  simp only [tensorμ, tensorδ, R.dag_comp, ← id_tensorHom, ← tensorHom_id, R.dag_tensor, R.dag_id,
    R.dag_associator, R.dag_braiding, IsUnitary.dag_inv (R.dag_associator _ _ _), Category.assoc]

variable {R}

/-- The product of two cups is a cup. -/
theorem IsCup.tensor {A B : C} {x : 𝟙_ C ⟶ A ⊗ A} {y : 𝟙_ C ⟶ B ⊗ B} (hx : R.IsCup x)
    (hy : R.IsCup y) : R.IsCup (tensorCup x y) := by
  constructor
  · simp only [tensorCup, tensorδ_eq_tensorμ, Category.assoc]
    rw [SymmetricCategory.tensorμ_braid_swap, tensorHom_comp_tensorHom_assoc, hx.braid, hy.braid]
  · have h := map_zigzag (MonoidalCategory.tensor C) (A := ((A, B) : C × C))
      ((x, y) : 𝟙_ (C × C) ⟶ (A, B) ⊗ (A, B)) ((R.dag x, R.dag y) : (A, B) ⊗ (A, B) ⟶ 𝟙_ (C × C))
    have hd : R.dag (tensorCup x y) =
        tensorμ A B A B ≫ (R.dag x ⊗ₘ R.dag y) ≫ (λ_ (𝟙_ C)).hom := by
      rw [tensorCup, R.dag_comp, R.dag_comp, R.dag_tensor,
        IsUnitary.dag_inv (R.dag_leftUnitor _), ← R.isUnitary_tensorμ, R.dag_dag, Category.assoc]
    rw [hd]
    refine h.trans ?_
    show ((zigzag x (R.dag x)) ⊗ₘ (zigzag y (R.dag y))) = _
    rw [hx.zig, hy.zig, id_tensorHom_id]

/-- Cups are kept by unitary isomorphisms. -/
theorem IsCup.transport {A B : C} {x : 𝟙_ C ⟶ A ⊗ A} (hx : R.IsCup x) {e : A ≅ B}
    (he : R.IsUnitary e) : R.IsCup (x ≫ (e.hom ⊗ₘ e.hom)) := by
  constructor
  · rw [Category.assoc, BraidedCategory.braiding_naturality, reassoc_of% hx.braid]
  · have he' : R.dag e.hom = e.inv := he
    have key : zigzag (x ≫ (e.hom ⊗ₘ e.hom)) ((e.inv ⊗ₘ e.inv) ≫ R.dag x) =
        e.inv ≫ zigzag x (R.dag x) ≫ e.hom := by
      have h₁ : B ◁ (x ≫ (e.hom ⊗ₘ e.hom)) = B ◁ x ≫ (𝟙 B ⊗ₘ (e.hom ⊗ₘ e.hom)) := by
        rw [id_tensorHom, whiskerLeft_comp]
      have h₂ : (((e.inv ⊗ₘ e.inv) ≫ R.dag x) ▷ B) =
          ((e.inv ⊗ₘ e.inv) ⊗ₘ 𝟙 B) ≫ R.dag x ▷ B := by
        rw [tensorHom_id, comp_whiskerRight]
      have h₃ : ((𝟙 B ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ ((e.inv ⊗ₘ e.inv) ⊗ₘ 𝟙 B) =
          (e.inv ⊗ₘ 𝟙 A) ▷ A ≫ (A ⊗ A) ◁ e.hom := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          Iso.hom_inv_id, tensorHom_def]
      simp only [zigzag, h₁, h₂, Category.assoc]
      rw [associator_inv_naturality_assoc, reassoc_of% h₃, whisker_exchange_assoc, tensorHom_id,
        ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        ← rightUnitor_inv_naturality_assoc, leftUnitor_naturality]
    rw [R.dag_comp, R.dag_tensor, he', key, hx.zig, Category.id_comp, Iso.inv_hom_id]

end Reversal

end TensorReconstruction
