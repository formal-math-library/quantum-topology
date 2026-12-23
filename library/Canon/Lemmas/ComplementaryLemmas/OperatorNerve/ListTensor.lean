import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Isomorphisms of ordered tensor products

The ordered tensor product over a list preserves composition and isomorphisms, and the one over a
list with one entry is its factor.
-/

universe v w

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.OperatorNerve

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] {ι : Type*} {X Y : ι → C}

/-- The tensor product of a list of isomorphisms. -/
def listTensorMapIso (φ : ∀ i, X i ≅ Y i) : ∀ l : List ι, listTensor X l ≅ listTensor Y l
  | [] => Iso.refl _
  | i :: l => φ i ⊗ᵢ listTensorMapIso φ l

/-- The tensor product of a list of isomorphisms consists of the tensor product of the morphisms. -/
theorem listTensorMapIso_hom (φ : ∀ i, X i ≅ Y i) (l : List ι) :
    (listTensorMapIso φ l).hom = listTensorMap (fun i => (φ i).hom) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg ((φ i).hom ⊗ₘ ·) ih

/-- Tensor products over a list preserve composition. -/
theorem listTensorMap_comp {Z : ι → C} (φ : ∀ i, X i ⟶ Y i) (ψ : ∀ i, Y i ⟶ Z i) (l : List ι) :
    listTensorMap (fun i => φ i ≫ ψ i) l = listTensorMap φ l ≫ listTensorMap ψ l := by
  induction l with
  | nil => exact (Category.comp_id _).symm
  | cons i l ih => exact (congrArg (_ ⊗ₘ ·) ih).trans (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The tensor product over a list with one entry is its factor. -/
def singletonIso (X : ι → C) {l : List ι} {j : ι} (hl : l = [j]) : listTensor X l ≅ X j :=
  eqToIso (congrArg (listTensor X) hl) ≪≫ ρ_ (X j)

/-- The map from the tensor product over a list with one entry to its factor is natural. -/
theorem listTensorMap_comp_singletonIso (φ : ∀ i, X i ⟶ Y i) {l : List ι} {j : ι} (hl : l = [j]) :
    listTensorMap φ l ≫ (singletonIso Y hl).hom = (singletonIso X hl).hom ≫ φ j := by
  subst hl
  have h (Z : ι → C) : (singletonIso Z (rfl : [j] = [j])).hom = (ρ_ (Z j)).hom :=
    Category.id_comp _
  rw [h, h]
  exact (congrArg (· ≫ (ρ_ (Y j)).hom) (tensorHom_id (φ j) (𝟙_ C))).trans
    (rightUnitor_naturality (φ j))

/-- Tensor products of objects of a monoidal full subcategory belong to it. -/
theorem prop_listTensor (Q : ObjectProperty C) [Q.IsMonoidal] (h : ∀ i, Q (X i)) :
    ∀ l, Q (listTensor X l)
  | [] => Q.prop_unit
  | i :: l => ObjectProperty.prop_tensor (h i) (prop_listTensor Q h l)

end ComplementaryLemmas.OperatorNerve
