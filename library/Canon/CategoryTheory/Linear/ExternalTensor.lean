/-
The external tensor product of two linear categories over a commutative ring.
-/
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The external tensor product of linear categories

For a commutative ring `R` and two `R`-linear categories `A` and `B`, the category of pairs has
the pairs `(M, M')` of an object of `A` and an object of `B` as objects and the tensor products
`Hom(M, N) ⊗_R Hom(M', N')` as morphism modules, with composition and identities taken factor
by factor. The external tensor product `A ⊗_R B` is its additive closure, an `R`-linear category
with finite direct sums.

## Main definitions

* `CategoryTheory.Linear.TensorPair R A B`: the pairs, with the structure of an `R`-linear
  category just described; `TensorPair.mk M M'` is the pair `(M, M')`, `TensorPair.Hom X Y` is
  the module of morphisms and `TensorPair.homMk f f'` is the morphism `f ⊗ f'`.
* `CategoryTheory.Linear.externalTensor R A B`: the external tensor product, as a bundled
  `R`-linear category.

The laws of the category of pairs are stated for the composition map `TensorPair.comp` before the
category is formed: `TensorPair.comp_tmul`, `TensorPair.unit_comp`, `TensorPair.comp_unit`,
`TensorPair.comp_comp`, `TensorPair.smul_comp` and `TensorPair.comp_smul`.
-/

universe w v v₂ u₁ u₂

open TensorProduct

namespace CategoryTheory.Linear

/-- The pairs `(M, M')` of an object `M` of `A` and an object `M'` of `B`, as the objects of
the category of pairs over the ring `R`. -/
def TensorPair (_R : Type w) (A : Type u₁) (B : Type u₂) : Type (max u₁ u₂) :=
  A × B

namespace TensorPair

variable {R : Type w} {A : Type u₁} {B : Type u₂}

/-- The pair `(M, M')`. -/
def mk (M : A) (M' : B) : TensorPair R A B :=
  (M, M')

/-- The first entry of a pair, an object of `A`. -/
def left (X : TensorPair R A B) : A :=
  (X : A × B).1

/-- The second entry of a pair, an object of `B`. -/
def right (X : TensorPair R A B) : B :=
  (X : A × B).2

variable [CommRing R] [Category.{v} A] [Preadditive A] [Linear R A] [Category.{v₂} B]
  [Preadditive B] [Linear R B]

/-- The module of morphisms from the pair `X` to the pair `Y`: the tensor product over `R` of
the morphisms between the first entries and the morphisms between the second entries. -/
abbrev Hom (X Y : TensorPair R A B) : Type (max v v₂) :=
  (X.left ⟶ Y.left) ⊗[R] (X.right ⟶ Y.right)

/-- Composition in the category of pairs, as a bilinear map: on pure tensors it is composition
in each factor. -/
noncomputable def comp (X Y Z : TensorPair R A B) : Hom X Y →ₗ[R] Hom Y Z →ₗ[R] Hom X Z :=
  TensorProduct.map₂ (Linear.comp X.left Y.left Z.left) (Linear.comp X.right Y.right Z.right)

/-- Pure tensors are composed factor by factor. -/
theorem comp_tmul (X Y Z : TensorPair R A B) (f : X.left ⟶ Y.left) (f' : X.right ⟶ Y.right)
    (g : Y.left ⟶ Z.left) (g' : Y.right ⟶ Z.right) :
    comp X Y Z (f ⊗ₜ f') (g ⊗ₜ g') = (f ≫ g) ⊗ₜ (f' ≫ g') := by
  simp only [comp, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, Linear.comp_apply,
    Linear.leftComp_apply]

/-- The tensor of the two identities is a left unit for the composition of pairs. -/
theorem unit_comp (X Y : TensorPair R A B) (φ : Hom X Y) :
    comp X X Y (𝟙 X.left ⊗ₜ 𝟙 X.right) φ = φ := by
  induction φ using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add φ ψ hφ hψ => rw [map_add, hφ, hψ]
  | tmul f f' => rw [comp_tmul, Category.id_comp, Category.id_comp]

/-- The tensor of the two identities is a right unit for the composition of pairs. -/
theorem comp_unit (X Y : TensorPair R A B) (φ : Hom X Y) :
    comp X Y Y φ (𝟙 Y.left ⊗ₜ 𝟙 Y.right) = φ := by
  induction φ using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add φ ψ hφ hψ => rw [map_add, LinearMap.add_apply, hφ, hψ]
  | tmul f f' => rw [comp_tmul, Category.comp_id, Category.comp_id]

/-- The composition of pairs is associative. -/
theorem comp_comp (W X Y Z : TensorPair R A B) (φ : Hom W X) (ψ : Hom X Y) (χ : Hom Y Z) :
    comp W Y Z (comp W X Y φ ψ) χ = comp W X Z φ (comp X Y Z ψ χ) := by
  induction φ using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add φ φ' hφ hφ' => simp only [map_add, LinearMap.add_apply, hφ, hφ']
  | tmul f f' =>
    induction ψ using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add ψ ψ' hψ hψ' => simp only [map_add, LinearMap.add_apply, hψ, hψ']
    | tmul g g' =>
      induction χ using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add χ χ' hχ hχ' => simp only [map_add, hχ, hχ']
      | tmul h h' => simp only [comp_tmul, Category.assoc]

/-- A scalar moves out of the first argument of the composition of pairs. -/
theorem smul_comp (X Y Z : TensorPair R A B) (r : R) (φ : Hom X Y) (ψ : Hom Y Z) :
    comp X Y Z (r • φ) ψ = r • comp X Y Z φ ψ :=
  LinearMap.congr_fun ((comp X Y Z).map_smul r φ) ψ

/-- A scalar moves out of the second argument of the composition of pairs. -/
theorem comp_smul (X Y Z : TensorPair R A B) (φ : Hom X Y) (r : R) (ψ : Hom Y Z) :
    comp X Y Z φ (r • ψ) = r • comp X Y Z φ ψ :=
  (comp X Y Z φ).map_smul r ψ

/-- The category of pairs: a morphism from `X` to `Y` is an element of
`Hom(X.left, Y.left) ⊗_R Hom(X.right, Y.right)`, the identity of `X` is the tensor of the two
identities, and composition is `TensorPair.comp`. -/
noncomputable instance category : Category.{max v v₂} (TensorPair R A B) where
  Hom X Y := Hom X Y
  id X := 𝟙 X.left ⊗ₜ 𝟙 X.right
  comp {X Y Z} φ ψ := comp X Y Z φ ψ
  id_comp {X Y} φ := unit_comp X Y φ
  comp_id {X Y} φ := comp_unit X Y φ
  assoc {W X Y Z} φ ψ χ := comp_comp W X Y Z φ ψ χ

/-- The morphisms of the category of pairs are added as elements of the tensor product. -/
noncomputable instance preadditive : Preadditive (TensorPair R A B) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp X Y Z φ φ' ψ := LinearMap.congr_fun ((comp X Y Z).map_add φ φ') ψ
  comp_add X Y Z φ ψ ψ' := (comp X Y Z φ).map_add ψ ψ'

/-- The category of pairs is linear over `R`, through the module structure of the tensor
product. -/
noncomputable instance linear : Linear R (TensorPair R A B) where
  homModule X Y := inferInstanceAs (Module R (Hom X Y))
  smul_comp X Y Z r φ ψ := TensorPair.smul_comp X Y Z r φ ψ
  comp_smul X Y Z φ r ψ := TensorPair.comp_smul X Y Z φ r ψ

/-- The morphism `f ⊗ f'` from the pair `(M, M')` to the pair `(N, N')`. -/
def homMk {M N : A} {M' N' : B} (f : M ⟶ N) (f' : M' ⟶ N') :
    (mk M M' : TensorPair R A B) ⟶ mk N N' :=
  f ⊗ₜ f'

end TensorPair

variable (R : Type w) [CommRing R] (A : Type u₁) [Category.{v} A] [Preadditive A] [Linear R A]
  (B : Type u₂) [Category.{v₂} B] [Preadditive B] [Linear R B]

/-- The external tensor product `A ⊗_R B` of two linear categories over a commutative ring `R`:
the additive closure of the category of pairs, as an `R`-linear category. An object is a finite
family of pairs `(M, M')` of an object `M` of `A` and an object `M'` of `B`. A morphism from
the family `(M_i, M'_i)` to the family `(N_j, N'_j)` is a matrix whose entry at `(i, j)` is an
element of `Hom(M_i, N_j) ⊗_R Hom(M'_i, N'_j)`. Matrices are multiplied with the composition
of pairs, which on pure tensors is `(f ⊗ f') ≫ (g ⊗ g') = (f ≫ g) ⊗ (f' ≫ g')`, and the
identity of a pair is the tensor of the two identities.

See more: rouquier-2-kac-moody p.6
Convention: the additive closure is taken in its matrix form, Mathlib's `Mat_`: finite families of pairs as objects, matrices of morphisms of pairs as morphisms; it is equivalent to the full additive subcategory generated by the representable functors. The category `A` need not be additive. -/
noncomputable def externalTensor : LinearCat R :=
  ⟨Mat_ (TensorPair R A B)⟩

end CategoryTheory.Linear
