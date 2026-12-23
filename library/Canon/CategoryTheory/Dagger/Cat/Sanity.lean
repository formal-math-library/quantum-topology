/-
Tests for bundled dagger categories: Hilbert spaces with the Hermitian adjoint, matrices with
the transpose, groups with the inverse, a category that carries no dagger, the first properties,
and the comparison with the unbundled class `CategoryTheory.DaggerCategory`.
-/
import Canon.CategoryTheory.Dagger.Cat
import Canon.CategoryTheory.Dagger.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic

namespace CategoryTheory.DaggerCatSanity

open CategoryTheory Opposite

universe v u

/-! ### First properties -/

/-- Taking adjoints is a bijection between the morphisms `A ⟶ B` and the morphisms `B ⟶ A`. -/
def adjEquiv (D : DaggerCat.{v, u}) (A B : D.Obj) : (A ⟶ B) ≃ (B ⟶ A) where
  toFun := D.adj
  invFun := D.adj
  left_inv := D.adj_adj
  right_inv := D.adj_adj

theorem adj_injective (D : DaggerCat.{v, u}) (A B : D.Obj) :
    Function.Injective (D.adj : (A ⟶ B) → (B ⟶ A)) :=
  (adjEquiv D A B).injective

theorem adj_surjective (D : DaggerCat.{v, u}) (A B : D.Obj) :
    Function.Surjective (D.adj : (A ⟶ B) → (B ⟶ A)) :=
  (adjEquiv D A B).surjective

/-- On the endomorphisms of one object, taking adjoints reverses products. -/
theorem adj_comp_endomorphism (D : DaggerCat.{v, u}) (A : D.Obj) (f g : A ⟶ A) :
    D.adj (f ≫ g) = D.adj g ≫ D.adj f :=
  D.adj_comp f g

/-- The composite of a morphism with its adjoint is its own adjoint. -/
theorem adj_comp_adj_self (D : DaggerCat.{v, u}) {A B : D.Obj} (f : A ⟶ B) :
    D.adj (f ≫ D.adj f) = f ≫ D.adj f := by
  rw [D.adj_comp, D.adj_adj]

/-- A threefold composite: the adjoint reverses the order of all three factors. -/
theorem adj_comp_comp (D : DaggerCat.{v, u}) {A B C E : D.Obj} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) : D.adj (f ≫ g ≫ h) = D.adj h ≫ D.adj g ≫ D.adj f := by
  rw [D.adj_comp, D.adj_comp, Category.assoc]

/-- The adjoint of an isomorphism is an isomorphism, whose inverse is the adjoint of the
inverse. -/
def adjIso (D : DaggerCat.{v, u}) {A B : D.Obj} (e : A ≅ B) : B ≅ A where
  hom := D.adj e.hom
  inv := D.adj e.inv
  hom_inv_id := by rw [← D.adj_comp, e.inv_hom_id, D.adj_id]
  inv_hom_id := by rw [← D.adj_comp, e.hom_inv_id, D.adj_id]

theorem adjIso_hom (D : DaggerCat.{v, u}) {A B : D.Obj} (e : A ≅ B) :
    (adjIso D e).hom = D.adj e.hom :=
  rfl

/-- Keeping identities follows from the other two laws: a map on morphisms that reverses
composition and is an involution keeps identities. -/
theorem adj_id_of_comp_of_adj {C : Type u} [Category.{v} C]
    (adj : ∀ {A B : C}, (A ⟶ B) → (B ⟶ A))
    (hcomp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), adj (f ≫ g) = adj g ≫ adj f)
    (hadj : ∀ {A B : C} (f : A ⟶ B), adj (adj f) = f) (A : C) : adj (𝟙 A) = 𝟙 A := by
  have h := hcomp (𝟙 A) (adj (𝟙 A))
  rw [Category.id_comp, hadj] at h
  rw [Category.id_comp] at h
  exact h.symm

/-- The dagger as a contravariant functor from the category to itself. -/
def daggerFunctor (D : DaggerCat.{v, u}) : (D.Obj)ᵒᵖ ⥤ D.Obj where
  obj A := A.unop
  map f := D.adj f.unop
  map_id A := D.adj_id A.unop
  map_comp f g := D.adj_comp g.unop f.unop

/-- The dagger functor fixes every object. -/
theorem daggerFunctor_obj (D : DaggerCat.{v, u}) (A : D.Obj) :
    (daggerFunctor D).obj (op A) = A :=
  rfl

theorem daggerFunctor_map (D : DaggerCat.{v, u}) {A B : D.Obj} (f : A ⟶ B) :
    (daggerFunctor D).map f.op = D.adj f :=
  rfl

/-- The dagger functor is involutive. -/
theorem daggerFunctor_map_map (D : DaggerCat.{v, u}) {A B : D.Obj} (f : A ⟶ B) :
    (daggerFunctor D).map ((daggerFunctor D).map f.op).op = f :=
  D.adj_adj f

/-! ### Hilbert spaces and bounded operators, with the Hermitian adjoint -/

/-- A complex Hilbert space. -/
structure HilbertSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

attribute [local instance] HilbertSpace.normedAddCommGroup HilbertSpace.innerProductSpace
  HilbertSpace.completeSpace

/-- The category of complex Hilbert spaces and bounded linear operators. -/
instance hilbertSpaceCategory : Category HilbertSpace where
  Hom H K := H.carrier →L[ℂ] K.carrier
  id H := ContinuousLinearMap.id ℂ H.carrier
  comp f g := g.comp f

/-- The dagger category `Hilb` of Hilbert spaces and bounded operators: the adjoint of an
operator is its Hermitian adjoint. -/
noncomputable def hilb : DaggerCat.{0, 1} where
  Obj := HilbertSpace
  adj := fun {A B : HilbertSpace} (f : A.carrier →L[ℂ] B.carrier) =>
    ContinuousLinearMap.adjoint f
  adj_id := fun _ : HilbertSpace => ContinuousLinearMap.adjoint_id
  adj_comp := fun {A B C : HilbertSpace} (f : A.carrier →L[ℂ] B.carrier)
    (g : B.carrier →L[ℂ] C.carrier) => ContinuousLinearMap.adjoint_comp g f
  adj_adj := fun {A B : HilbertSpace} (f : A.carrier →L[ℂ] B.carrier) =>
    ContinuousLinearMap.adjoint_adjoint f

/-- In `Hilb` the adjoint of an operator is its Hermitian adjoint. -/
theorem hilb_adj {H K : HilbertSpace} (f : H.carrier →L[ℂ] K.carrier) :
    hilb.adj (A := H) (B := K) f = ContinuousLinearMap.adjoint f :=
  rfl

/-- A morphism of the category of Hilbert spaces, as a bounded operator. -/
def operator {H K : HilbertSpace} (f : H ⟶ K) : H.carrier →L[ℂ] K.carrier := f

/-- In `Hilb` the adjoint is characterised by `⟪f† y, x⟫ = ⟪y, f x⟫`. -/
theorem hilb_adj_inner {H K : HilbertSpace} (f : H ⟶ K) (x : H.carrier) (y : K.carrier) :
    inner ℂ (operator (hilb.adj (A := H) (B := K) f) y) x = inner ℂ y (operator f x) :=
  ContinuousLinearMap.adjoint_inner_left (operator f) x y

/-- The complex line as a Hilbert space. -/
noncomputable def complexLine : HilbertSpace := ⟨ℂ⟩

/-- Multiplication by `z` on the complex line, as a morphism of `Hilb`. -/
noncomputable def scalar (z : ℂ) : complexLine ⟶ complexLine :=
  z • ContinuousLinearMap.id ℂ ℂ

theorem operator_scalar_apply (z w : ℂ) : operator (scalar z) w = z * w :=
  rfl

theorem scalar_injective : Function.Injective scalar := fun z w h => by
  have h1 : operator (scalar z) (1 : ℂ) = operator (scalar w) (1 : ℂ) := by rw [h]
  rwa [operator_scalar_apply, operator_scalar_apply, mul_one, mul_one] at h1

/-- On the complex line, the adjoint of multiplication by `z` is multiplication by the complex
conjugate of `z`. -/
theorem hilb_adj_scalar (z : ℂ) :
    hilb.adj (A := complexLine) (B := complexLine) (scalar z) = scalar ((starRingEnd ℂ) z) := by
  show ContinuousLinearMap.adjoint (z • ContinuousLinearMap.id ℂ ℂ) = _
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id]
  rfl

/-- The adjoint of multiplication by `i` is multiplication by `-i`. -/
theorem hilb_adj_scalar_I :
    hilb.adj (A := complexLine) (B := complexLine) (scalar Complex.I) = scalar (-Complex.I) := by
  rw [hilb_adj_scalar, Complex.conj_I]

/-- So the adjoint is not the identity on the endomorphisms of the complex line. -/
theorem hilb_adj_scalar_I_ne :
    hilb.adj (A := complexLine) (B := complexLine) (scalar Complex.I) ≠ scalar Complex.I := by
  rw [hilb_adj_scalar_I]
  intro h
  have h1 : -Complex.I = Complex.I := scalar_injective h
  have h2 : Complex.I = 0 := by linear_combination (-1 / 2 : ℂ) * h1
  exact Complex.I_ne_zero h2

/-! ### Matrices with the transpose -/

/-- An object of the category of matrices: a size. -/
structure MatObj where
  dim : ℕ

/-- The category whose objects are sizes and whose morphisms `m ⟶ n` are the rational matrices
with `n` rows and `m` columns, composed by the matrix product. -/
instance matObjCategory : Category MatObj where
  Hom m n := Matrix (Fin n.dim) (Fin m.dim) ℚ
  id m := (1 : Matrix (Fin m.dim) (Fin m.dim) ℚ)
  comp f g := g * f
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

/-- Rational matrices with the transpose form a dagger category. -/
def matTranspose : DaggerCat.{0, 0} where
  Obj := MatObj
  adj := fun {m n : MatObj} (f : Matrix (Fin n.dim) (Fin m.dim) ℚ) => f.transpose
  adj_id := fun _ : MatObj => Matrix.transpose_one
  adj_comp := fun {m n k : MatObj} (f : Matrix (Fin n.dim) (Fin m.dim) ℚ)
    (g : Matrix (Fin k.dim) (Fin n.dim) ℚ) => Matrix.transpose_mul g f
  adj_adj := fun {m n : MatObj} (f : Matrix (Fin n.dim) (Fin m.dim) ℚ) =>
    Matrix.transpose_transpose f

/-- A computed adjoint: the transpose of a `2 × 2` matrix. -/
theorem matTranspose_adj_value :
    (matTranspose.adj (A := ⟨2⟩) (B := ⟨2⟩) (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = !![1, 3; 2, 4] := by
  show (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ).transpose = _
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Groups with the inverse -/

/-- A group, seen as a category with one object, is a dagger category under the inverse. -/
def ofGroup (G : Type) [Group G] : DaggerCat.{0, 0} where
  Obj := SingleObj G
  adj := fun {_ _ : SingleObj G} (g : G) => (g⁻¹ : G)
  adj_id := fun _ : SingleObj G => inv_one (G := G)
  adj_comp := fun {_ _ _ : SingleObj G} (f g : G) => mul_inv_rev g f
  adj_adj := fun {_ _ : SingleObj G} (g : G) => inv_inv g

/-- In the dagger category of a group every morphism is unitary: composing it with its adjoint
gives the identity. -/
theorem ofGroup_comp_adj (G : Type) [Group G] (g : G) :
    (show SingleObj.star G ⟶ SingleObj.star G from g) ≫
        (ofGroup G).adj (A := SingleObj.star G) (B := SingleObj.star G) g =
      𝟙 (SingleObj.star G) :=
  inv_mul_cancel (G := G) g

/-! ### A category without a dagger -/

/-- In a dagger category, if there are no morphisms one way then there are none the other way. -/
theorem isEmpty_hom_symm (D : DaggerCat.{v, u}) (A B : D.Obj) (h : IsEmpty (A ⟶ B)) :
    IsEmpty (B ⟶ A) :=
  ⟨fun f => h.false (D.adj f)⟩

/-- The ordered set `0 < 1`, as a category, is not equivalent to the underlying category of any
dagger category: it has a morphism from `0` to `1` and none back. -/
theorem isEmpty_equivalence_fin_two (D : DaggerCat.{v, u}) : IsEmpty (D.Obj ≌ Fin 2) := by
  refine ⟨fun e => ?_⟩
  have f : e.inverse.obj 0 ⟶ e.inverse.obj 1 := e.inverse.map (homOfLE (by decide))
  have g : (1 : Fin 2) ⟶ 0 :=
    (e.counitIso.app 1).inv ≫ e.functor.map (D.adj f) ≫ (e.counitIso.app 0).hom
  exact absurd (leOfHom g) (by decide)

/-! ### Comparison with the class `CategoryTheory.DaggerCategory` -/

/-- A category with a `DaggerCategory` structure, bundled. -/
def ofDaggerCategory (C : Type u) [Category.{v} C] [DaggerCategory C] : DaggerCat.{v, u} where
  Obj := C
  adj := fun {A B : C} (f : A ⟶ B) => DaggerCategory.dagger f
  adj_id := fun A : C => DaggerCategory.dagger_id A
  adj_comp := fun {A B E : C} (f : A ⟶ B) (g : B ⟶ E) => DaggerCategory.dagger_comp f g
  adj_adj := fun {A B : C} (f : A ⟶ B) => DaggerCategory.dagger_dagger f

/-- The underlying category of a bundled dagger category carries a `DaggerCategory` structure. -/
@[instance_reducible]
def toDaggerCategory (D : DaggerCat.{v, u}) : DaggerCategory D.Obj where
  dagger := D.adj
  dagger_id := D.adj_id
  dagger_comp := D.adj_comp
  dagger_dagger := D.adj_adj

theorem ofDaggerCategory_toDaggerCategory (D : DaggerCat.{v, u}) :
    @ofDaggerCategory D.Obj _ (toDaggerCategory D) = D :=
  rfl

theorem toDaggerCategory_ofDaggerCategory (C : Type u) [Category.{v} C] [h : DaggerCategory C] :
    toDaggerCategory (ofDaggerCategory C) = h :=
  rfl

theorem ofDaggerCategory_adj (C : Type u) [Category.{v} C] [DaggerCategory C] {A B : C}
    (f : A ⟶ B) : (ofDaggerCategory C).adj (A := A) (B := B) f = DaggerCategory.dagger f :=
  rfl

/-! ### Self-adjoint composites, and reversal on two matrices that do not commute -/

/-- For an endomorphism `f`, the composite of `f` with its adjoint is its own adjoint. -/
theorem adj_comp_adj_self_endomorphism (D : DaggerCat.{v, u}) (A : D.Obj) (f : A ⟶ A) :
    D.adj (f ≫ D.adj f) = f ≫ D.adj f :=
  adj_comp_adj_self D f

/-- The upper shear, an endomorphism of the size `2` in the category of rational matrices. -/
def shearUp : (⟨2⟩ : MatObj) ⟶ ⟨2⟩ := (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)

/-- The lower shear, an endomorphism of the size `2` in the category of rational matrices. -/
def shearDown : (⟨2⟩ : MatObj) ⟶ ⟨2⟩ := (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ)

/-- The composite of the upper shear followed by the lower shear, computed. -/
theorem shearUp_comp_shearDown :
    (shearUp ≫ shearDown : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 1, 2] := by
  show (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) * !![1, 1; 0, 1] = _
  rw [Matrix.mul_fin_two]
  norm_num

/-- The composite of the lower shear followed by the upper shear, computed. -/
theorem shearDown_comp_shearUp :
    (shearDown ≫ shearUp : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 1, 1] := by
  show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * !![1, 0; 1, 1] = _
  rw [Matrix.mul_fin_two]
  norm_num

/-- The two shears do not commute. -/
theorem shearUp_comp_shearDown_ne : shearUp ≫ shearDown ≠ shearDown ≫ shearUp := by
  intro h
  have h1 : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 1, 1] := by
    rw [← shearUp_comp_shearDown, ← shearDown_comp_shearUp, h]
  have h2 := congrFun (congrFun h1 0) 0
  norm_num at h2

/-- The transpose of the upper shear is the lower shear. -/
theorem matTranspose_adj_shearUp :
    matTranspose.adj (A := ⟨2⟩) (B := ⟨2⟩) shearUp = shearDown := by
  show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).transpose = !![1, 0; 1, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The transpose of the lower shear is the upper shear. -/
theorem matTranspose_adj_shearDown :
    matTranspose.adj (A := ⟨2⟩) (B := ⟨2⟩) shearDown = shearUp := by
  show (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).transpose = !![1, 1; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The transpose of the composite of the two shears, computed: it is the matrix of the composite
itself. -/
theorem matTranspose_adj_shearUp_comp_shearDown :
    (matTranspose.adj (A := ⟨2⟩) (B := ⟨2⟩) (shearUp ≫ shearDown) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1, 1; 1, 2] := by
  show (shearUp ≫ shearDown : Matrix (Fin 2) (Fin 2) ℚ).transpose = _
  rw [shearUp_comp_shearDown]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- On the two shears the transpose does not keep the order of composition: the transpose of
the composite is not the composite of the transposes taken in the same order. -/
theorem matTranspose_adj_comp_ne :
    matTranspose.adj (A := ⟨2⟩) (B := ⟨2⟩) (shearUp ≫ shearDown) ≠
      (show (⟨2⟩ : MatObj) ⟶ ⟨2⟩ from matTranspose.adj (A := ⟨2⟩) (B := ⟨2⟩) shearUp) ≫
        (show (⟨2⟩ : MatObj) ⟶ ⟨2⟩ from matTranspose.adj (A := ⟨2⟩) (B := ⟨2⟩) shearDown) := by
  rw [matTranspose_adj_shearUp, matTranspose_adj_shearDown]
  intro h
  have h1 : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 1, 1] := by
    rw [← matTranspose_adj_shearUp_comp_shearDown, ← shearDown_comp_shearUp]
    exact h
  have h2 := congrFun (congrFun h1 0) 0
  norm_num at h2

end CategoryTheory.DaggerCatSanity
