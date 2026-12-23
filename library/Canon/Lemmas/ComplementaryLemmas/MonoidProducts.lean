import Canon.Lemmas.ComplementaryLemmas.PlanarCoherence
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Ordered products in a monoid object

For a monoid object `A` of a monoidal category, an ordered tensor product of copies of `A` is
multiplied to `A`. Products of products are products, and for a commutative monoid object of a
symmetric monoidal category the order of the factors does not matter.
-/

universe v w

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace ComplementaryLemmas.MonoidProducts

open PlanarCoherence SymmetricCoherence

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] {ι κ : Type*}

/-- The ordered product of copies of a monoid object. -/
def prod : ∀ l : List ι, listTensor (fun _ : ι => A) l ⟶ A
  | [] => η[A]
  | _ :: l => A ◁ prod l ≫ μ[A]

/-- The product of two ordered products is the product of the concatenation. -/
theorem appendIso_prod (l m : List ι) :
    (appendIso (fun _ : ι => A) l m).hom ≫ prod A (l ++ m) = (prod A l ⊗ₘ prod A m) ≫ μ[A] := by
  induction l with
  | nil =>
    have h {B : C} (f : B ⟶ A) : (λ_ B).hom ≫ f = (η[A] ⊗ₘ f) ≫ μ[A] := by
      rw [tensorHom_def', Category.assoc, one_mul, leftUnitor_naturality]
    exact h (prod A m)
  | cons i l ih =>
    have h {L M N : C} {f : L ⟶ A} {g : M ⟶ A} {k : N ⟶ A} {p : L ⊗ M ⟶ N}
        (e : p ≫ k = (f ⊗ₘ g) ≫ μ[A]) :
        ((α_ A L M).hom ≫ A ◁ p) ≫ A ◁ k ≫ μ[A] = ((A ◁ f ≫ μ[A]) ⊗ₘ g) ≫ μ[A] := by
      have e' : ((A ◁ f ≫ μ[A]) ⊗ₘ g) = ((𝟙 A ⊗ₘ f) ⊗ₘ g) ≫ μ[A] ▷ A := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, e, e', Category.assoc,
        mul_assoc, associator_naturality_assoc, id_tensorHom, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
    exact h ih

/-- The ordered product of ordered products is the product of the concatenation. -/
theorem listPres_prod (L : κ → List ι) (m : List κ) :
    (listPres (fun j => Iso.refl (listTensor (fun _ : ι => A) (L j))) m).hom ≫
        prod A (m.flatMap L) = listTensorMap (fun j => prod A (L j)) m ≫ prod A m := by
  induction m with
  | nil => exact (Category.id_comp _).trans (Category.id_comp _).symm
  | cons j m ih =>
    have h {L M M' N : C} {f : L ⟶ A} {g : M ⟶ A} {g' : M' ⟶ A} {p : M ⟶ M'} {q : L ⊗ M' ⟶ N}
        {k : N ⟶ A} (e : q ≫ k = (f ⊗ₘ g') ≫ μ[A]) (e' : p ≫ g' = g) :
        ((𝟙 L ⊗ₘ p) ≫ q) ≫ k = (f ⊗ₘ g) ≫ μ[A] := by
      rw [Category.assoc, e, tensorHom_comp_tensorHom_assoc, Category.id_comp, e']
    have h' {L M M' : C} (f : L ⟶ A) (g : M ⟶ M') (k : M' ⟶ A) :
        (f ⊗ₘ (g ≫ k)) ≫ μ[A] = (f ⊗ₘ g) ≫ A ◁ k ≫ μ[A] := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    exact (h (appendIso_prod A _ _) ih).trans (h' _ _ _)

/-- The ordered product of ordered products is the product of the concatenation. -/
theorem regroup_prod (L : κ → List ι) (m : List κ) :
    (PlanarCoherence.regroup (fun _ : ι => A) L m).hom ≫ listTensorMap (fun j => prod A (L j)) m ≫
      prod A m = prod A (m.flatMap L) :=
  (Iso.inv_comp_eq _).2 (listPres_prod A L m).symm

/-- The names of the factors do not matter. -/
theorem mapIso_prod (g : κ → ι) (l : List κ) :
    (mapIso (fun _ : ι => A) g l).hom ≫ prod A l = prod A (l.map g) := by
  induction l with
  | nil => exact Category.id_comp _
  | cons j l ih =>
    have h {L M : C} {p : L ⟶ M} {f : M ⟶ A} {g : L ⟶ A} (e : p ≫ f = g) :
        A ◁ p ≫ A ◁ f ≫ μ[A] = A ◁ g ≫ μ[A] := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, e]
    exact h ih

section Commutative

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : C)
  [MonObj A] [IsCommMonObj A] {ι : Type*}

/-- In a commutative monoid object two neighbouring factors can be interchanged. -/
theorem swapHead_prod {L : C} (f : L ⟶ A) :
    swapHead A A L ≫ A ◁ (A ◁ f ≫ μ[A]) ≫ μ[A] = A ◁ (A ◁ f ≫ μ[A]) ≫ μ[A] := by
  have h : A ◁ (A ◁ f ≫ μ[A]) ≫ μ[A] = (α_ A A L).inv ≫ μ[A] ▷ L ≫ A ◁ f ≫ μ[A] := by
    rw [← whisker_exchange_assoc, mul_assoc, associator_naturality_right_assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, swapHead_eq, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]

/-- In a commutative monoid object the order of the factors does not matter. -/
theorem pathHom_prod {l l' : List ι} (p : Path l l') :
    p.hom (fun _ : ι => A) ≫ prod A l' = prod A l := by
  induction p with
  | refl l => exact Category.id_comp _
  | cons a p ih =>
    have h {L M : C} {p : L ⟶ M} {f : M ⟶ A} {g : L ⟶ A} (e : p ≫ f = g) :
        A ◁ p ≫ A ◁ f ≫ μ[A] = A ◁ g ≫ μ[A] := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, e]
    exact h ih
  | swap a b l => exact swapHead_prod A (prod A l)
  | trans p q ih ih' => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ih').trans ih)

end Commutative

end ComplementaryLemmas.MonoidProducts
