import Canon.Analysis.InnerProductSpace.Hil
import Canon.CategoryTheory.Dagger.Basic
import Canon.CategoryTheory.Dagger.Cat
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for dagger categories and unitary arrows

* The adjoint is a bijection of hom-sets, a functor `Cᵒᵖ ⥤ C`, and reverses composites.
* Examples: Hilbert spaces and bounded operators with the Hermitian adjoint, which the inner
  products determine; complex matrices with the conjugate transpose and with the plain transpose,
  two different dagger structures on one category; groupoids. The order `0 < 1` has no dagger.
* An arrow is unitary exactly when it is an isomorphism whose inverse is its adjoint. For Hilbert
  spaces these are the operators that keep inner products and are onto, and for complex matrices
  the unitary matrices. An isomorphism need not be unitary, nor need an isometry.
* The notion agrees with the bundled one and with that of a conjugate-linear dagger.
-/

namespace CategoryTheory.DaggerSanity

open Matrix

universe v u

section Laws

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- Reflecting a composite of three boxes reverses their order and reflects each box. -/
theorem dagger_comp₃ {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g ≫ h)† = h† ≫ g† ≫ f† := by
  rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, Category.assoc]

/-- Reflecting twice gives the diagram back, so reflection is a bijection between the arrows
`X ⟶ Y` and the arrows `Y ⟶ X`. -/
def daggerEquiv (X Y : C) : (X ⟶ Y) ≃ (Y ⟶ X) where
  toFun f := f†
  invFun g := g†
  left_inv := DaggerCategory.dagger_dagger
  right_inv := DaggerCategory.dagger_dagger

/-- The adjoint is injective on each hom-set. -/
theorem dagger_injective {X Y : C} : Function.Injective fun f : X ⟶ Y => f† :=
  (daggerEquiv X Y).injective

/-- The adjoint of an isomorphism is an isomorphism, with inverse the adjoint of the inverse. -/
theorem dagger_inv_comp {X Y : C} (e : X ≅ Y) :
    e.inv† ≫ e.hom† = 𝟙 X ∧ e.hom† ≫ e.inv† = 𝟙 Y := by
  rw [← DaggerCategory.dagger_comp, ← DaggerCategory.dagger_comp, e.hom_inv_id, e.inv_hom_id,
    DaggerCategory.dagger_id, DaggerCategory.dagger_id]
  exact ⟨rfl, rfl⟩

/-- The adjoint is a contravariant functor that is the identity on objects. -/
def daggerFunctor : Cᵒᵖ ⥤ C where
  obj X := X.unop
  map f := f.unop†
  map_id X := DaggerCategory.dagger_id X.unop
  map_comp f g := DaggerCategory.dagger_comp g.unop f.unop

end Laws

/-- In a category with an adjoint, arrows go both ways between any two objects joined by an
arrow. -/
theorem nonempty_hom_symm {C : Type u} [Category.{v} C] [DaggerCategory C] {X Y : C}
    (h : Nonempty (X ⟶ Y)) : Nonempty (Y ⟶ X) :=
  h.map fun f => f†

/-- Non-example: the order `0 < 1`, seen as a category, has an arrow `0 ⟶ 1` and none back, so
it carries no adjoint. -/
theorem isEmpty_daggerCategory_fin_two : IsEmpty (DaggerCategory (Fin 2)) := by
  refine ⟨fun inst => ?_⟩
  have h : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  exact absurd (leOfHom (inst.dagger h)) (by decide)

/-- Every groupoid is a dagger category, the adjoint of an arrow being its inverse. -/
@[reducible] def groupoidDagger (G : Type u) [Groupoid.{v} G] : DaggerCategory G where
  dagger f := Groupoid.inv f
  dagger_id X := by simp
  dagger_comp f g := by simp
  dagger_dagger f := by simp

/-- The objects of the category of complex matrices: the natural numbers. -/
structure MatObj where
  /-- The size of the object. -/
  dim : ℕ

/-- Complex matrices as a category: an arrow `m ⟶ n` is an `m × n` matrix, and composition is
the matrix product. -/
instance : Category MatObj where
  Hom m n := Matrix (Fin m.dim) (Fin n.dim) ℂ
  id m := (1 : Matrix (Fin m.dim) (Fin m.dim) ℂ)
  comp {l m n} f g :=
    (show Matrix (Fin l.dim) (Fin m.dim) ℂ from f) * (show Matrix (Fin m.dim) (Fin n.dim) ℂ from g)
  id_comp _ := Matrix.one_mul _
  comp_id _ := Matrix.mul_one _
  assoc _ _ _ := Matrix.mul_assoc _ _ _

/-- Complex matrices with the conjugate transpose as adjoint: the category of finite-dimensional
Hilbert spaces in coordinates. -/
@[reducible] def matDagger : DaggerCategory MatObj where
  dagger {m n} f := Matrix.conjTranspose (show Matrix (Fin m.dim) (Fin n.dim) ℂ from f)
  dagger_id _ := Matrix.conjTranspose_one
  dagger_comp _ _ := Matrix.conjTranspose_mul _ _
  dagger_dagger _ := Matrix.conjTranspose_conjTranspose _

/-- The same category with the plain transpose as adjoint: a second dagger structure. -/
@[reducible] def matTransposeDagger : DaggerCategory MatObj where
  dagger {m n} f := Matrix.transpose (show Matrix (Fin m.dim) (Fin n.dim) ℂ from f)
  dagger_id _ := Matrix.transpose_one
  dagger_comp _ _ := Matrix.transpose_mul _ _
  dagger_dagger _ := Matrix.transpose_transpose _

/-- Value: the adjoint of a matrix in `matDagger` has the conjugate entry at the mirrored
place. -/
theorem matDagger_apply {m n : MatObj} (f : m ⟶ n) (j : Fin n.dim) (i : Fin m.dim) :
    matDagger.dagger f j i = star (f i j) :=
  rfl

/-- The `1 × 1` matrix `(z)` as an endomorphism of the object `1`. -/
def scalar (z : ℂ) : (⟨1⟩ : MatObj) ⟶ ⟨1⟩ :=
  Matrix.of fun _ _ => z

/-- Value: in `matDagger` the adjoint of multiplication by `i` on `ℂ` is multiplication by
`-i`. -/
theorem matDagger_scalar_I : matDagger.dagger (scalar Complex.I) = scalar (-Complex.I) := by
  refine Matrix.ext fun i j => ?_
  exact Complex.conj_I

/-- A dagger structure is data, not a property of the category: conjugate transpose and plain
transpose are two different adjoints on complex matrices. -/
theorem matDagger_ne_matTransposeDagger : matDagger ≠ matTransposeDagger := by
  intro h
  have h1 : matDagger.dagger (scalar Complex.I) = matTransposeDagger.dagger (scalar Complex.I) := by
    rw [h]
  have h2 : star Complex.I = Complex.I := congrFun (congrFun h1 0) 0
  have h3 : (-Complex.I).im = Complex.I.im := congrArg Complex.im (Complex.conj_I.symm.trans h2)
  norm_num at h3

/-! ### Unitary arrows -/

section Unitary

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- The identity is unitary. -/
theorem isUnitary_id (X : C) : IsUnitary (𝟙 X) :=
  ⟨by simp, by simp⟩

/-- A composite of unitary arrows is unitary. -/
theorem isUnitary_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsUnitary f] [hg : IsUnitary g] :
    IsUnitary (f ≫ g) := by
  constructor
  · rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc g, hg.hom_dagger_id,
      Category.id_comp, hf.hom_dagger_id]
  · rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc f†, hf.dagger_hom_id,
      Category.id_comp, hg.dagger_hom_id]

/-- The adjoint of a unitary arrow is unitary. -/
theorem isUnitary_dagger {X Y : C} (f : X ⟶ Y) [hf : IsUnitary f] : IsUnitary f† :=
  ⟨by rw [DaggerCategory.dagger_dagger]; exact hf.dagger_hom_id,
    by rw [DaggerCategory.dagger_dagger]; exact hf.hom_dagger_id⟩

/-- An arrow is unitary exactly when it is an isomorphism whose inverse is its adjoint. -/
theorem isUnitary_iff_exists_iso {X Y : C} (f : X ⟶ Y) :
    IsUnitary f ↔ ∃ e : X ≅ Y, e.hom = f ∧ e.inv = f† := by
  constructor
  · intro h
    exact ⟨⟨f, f†, h.hom_dagger_id, h.dagger_hom_id⟩, rfl, rfl⟩
  · rintro ⟨e, rfl, he⟩
    exact ⟨by rw [← he, e.hom_inv_id], by rw [← he, e.inv_hom_id]⟩

/-- A unitary arrow is an isomorphism, and its inverse is its adjoint. -/
theorem isUnitary_inv_eq_dagger {X Y : C} (f : X ⟶ Y) [hf : IsUnitary f] :
    ∃ _ : IsIso f, inv f = f† :=
  ⟨⟨f†, hf.hom_dagger_id, hf.dagger_hom_id⟩,
    @IsIso.inv_eq_of_hom_inv_id _ _ _ _ f ⟨f†, hf.hom_dagger_id, hf.dagger_hom_id⟩ _
      hf.hom_dagger_id⟩

end Unitary

/-- In a groupoid, with the inverse as adjoint, every arrow is unitary. -/
theorem isUnitary_groupoidDagger (G : Type u) [Groupoid.{v} G] {X Y : G} (f : X ⟶ Y) :
    @IsUnitary G _ (groupoidDagger G) X Y f :=
  @IsUnitary.mk G _ (groupoidDagger G) X Y f (Groupoid.comp_inv f) (Groupoid.inv_comp f)

/-- An `m × n` complex matrix as an arrow `m ⟶ n` of the category of complex matrices. -/
def hom {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : (⟨m⟩ : MatObj) ⟶ ⟨n⟩ :=
  A

/-- With the conjugate transpose as adjoint, the unitary endomorphisms of `ℂⁿ` are the matrices of
the unitary group. -/
theorem isUnitary_hom_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    @IsUnitary MatObj _ matDagger _ _ (hom A) ↔ A ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨fun h => ⟨h.dagger_hom_id, h.hom_dagger_id⟩, fun h =>
    @IsUnitary.mk MatObj _ matDagger _ _ (hom A) h.2 h.1⟩

/-- With the conjugate transpose as adjoint, multiplication by `i` on `ℂ` is unitary. -/
theorem isUnitary_hom_I : @IsUnitary MatObj _ matDagger _ _ (hom !![Complex.I]) := by
  refine @IsUnitary.mk MatObj _ matDagger _ _ _ ?_ ?_ <;>
  · refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger, Matrix.mul_apply]

/-- With the plain transpose as adjoint, multiplication by `i` on `ℂ` is not unitary: whether an
arrow is unitary depends on the adjoint. -/
theorem not_isUnitary_transpose_hom_I :
    ¬ @IsUnitary MatObj _ matTransposeDagger _ _ (hom !![Complex.I]) := by
  intro h
  have h1 := congrFun (congrFun (@IsUnitary.hom_dagger_id MatObj _ matTransposeDagger _ _ _ h) 0) 0
  simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger, Matrix.mul_apply] at h1
  have h2 := congrArg Complex.re h1
  norm_num at h2

/-- The swap of the two coordinates of `ℂ²` is unitary. -/
theorem isUnitary_hom_swap : @IsUnitary MatObj _ matDagger _ _ (hom !![(0 : ℂ), 1; 1, 0]) := by
  refine @IsUnitary.mk MatObj _ matDagger _ _ _ ?_ ?_ <;>
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger,
        Matrix.mul_apply, Fin.sum_univ_two]

/-- Multiplication by `2` on `ℂ` is an isomorphism, with inverse multiplication by `1/2`. -/
theorem hom_two_comp_hom_half : hom !![(2 : ℂ)] ≫ hom !![(1 / 2 : ℂ)] = 𝟙 (⟨1⟩ : MatObj) ∧
    hom !![(1 / 2 : ℂ)] ≫ hom !![(2 : ℂ)] = 𝟙 (⟨1⟩ : MatObj) := by
  constructor <;>
  · refine Matrix.ext fun i j => ?_
    fin_cases i; fin_cases j
    simp [hom, CategoryStruct.comp, CategoryStruct.id, Matrix.mul_apply]

/-- Multiplication by `2` on `ℂ` is not unitary: an isomorphism need not be unitary. -/
theorem not_isUnitary_hom_two : ¬ @IsUnitary MatObj _ matDagger _ _ (hom !![(2 : ℂ)]) := by
  intro h
  have h1 := congrFun (congrFun (@IsUnitary.hom_dagger_id MatObj _ matDagger _ _ _ h) 0) 0
  simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger, Matrix.mul_apply] at h1
  norm_num at h1

/-- The inclusion of `ℂ` into `ℂ²` as the first coordinate is an isometry: `f ≫ f† = 𝟙`. -/
theorem hom_incl_comp_dagger :
    hom !![(1 : ℂ), 0] ≫ matDagger.dagger (hom !![(1 : ℂ), 0]) = 𝟙 (⟨1⟩ : MatObj) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i; fin_cases j
  simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- The inclusion of `ℂ` into `ℂ²` is not unitary: the first of the two equations alone is not
enough. -/
theorem not_isUnitary_hom_incl : ¬ @IsUnitary MatObj _ matDagger _ _ (hom !![(1 : ℂ), 0]) := by
  intro h
  have h1 := congrFun (congrFun (@IsUnitary.dagger_hom_id MatObj _ matDagger _ _ _ h) 1) 1
  simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger, Matrix.mul_apply] at h1

/-- The projection of `ℂ²` onto its first coordinate satisfies `f† ≫ f = 𝟙`. -/
theorem hom_proj_dagger_comp :
    matDagger.dagger (hom !![(1 : ℂ); 0]) ≫ hom !![(1 : ℂ); 0] = 𝟙 (⟨1⟩ : MatObj) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i; fin_cases j
  simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- The projection of `ℂ²` onto its first coordinate is not unitary: the second equation alone is
not enough either. -/
theorem not_isUnitary_hom_proj : ¬ @IsUnitary MatObj _ matDagger _ _ (hom !![(1 : ℂ); 0]) := by
  intro h
  have h1 := congrFun (congrFun (@IsUnitary.hom_dagger_id MatObj _ matDagger _ _ _ h) 1) 1
  simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger, Matrix.mul_apply] at h1

/-- The zero map of `ℂ` is not unitary. -/
theorem not_isUnitary_hom_zero :
    ¬ @IsUnitary MatObj _ matDagger _ _ (hom (0 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  intro h
  have h1 := congrFun (congrFun (@IsUnitary.hom_dagger_id MatObj _ matDagger _ _ _ h) 0) 0
  simp [hom, CategoryStruct.comp, CategoryStruct.id, DaggerCategory.dagger] at h1

/-! ### Hilbert spaces with the Hermitian adjoint -/

section Hilbert

/-- Complex Hilbert spaces and bounded operators, with the Hermitian adjoint of an operator. -/
@[reducible] noncomputable def hilDagger : DaggerCategory Hil.{u} where
  dagger f := ContinuousLinearMap.adjoint f
  dagger_id _ := ContinuousLinearMap.adjoint_id
  dagger_comp f g := ContinuousLinearMap.adjoint_comp g f
  dagger_dagger f := ContinuousLinearMap.adjoint_adjoint f

/-- Value: for Hilbert spaces the adjoint of `f` is the one operator `g` with
`⟪g y, x⟫ = ⟪y, f x⟫`. -/
theorem eq_hilDagger_iff {X Y : Hil.{u}} (f : X ⟶ Y) (g : Y ⟶ X) :
    g = hilDagger.dagger f ↔ ∀ (x : X) (y : Y), inner ℂ (g y) x = inner ℂ y (f x) :=
  ⟨fun h x y => h ▸ ContinuousLinearMap.adjoint_inner_left f x y, fun h =>
    (ContinuousLinearMap.eq_adjoint_iff g f).2 fun y x => h x y⟩

/-- An operator `f` of Hilbert spaces satisfies `f ≫ f† = 𝟙` exactly when it keeps inner
products. -/
theorem comp_hilDagger_eq_id_iff {X Y : Hil.{u}} (f : X ⟶ Y) :
    f ≫ hilDagger.dagger f = 𝟙 X ↔ ∀ x x' : X, inner ℂ (f x) (f x') = inner ℂ x x' := by
  have hf := (eq_hilDagger_iff f _).1 rfl
  refine ⟨fun h x x' => ?_, fun h => DFunLike.ext _ _ fun x => ext_inner_right ℂ fun x' =>
    (hf x' (f x)).trans (h x x')⟩
  rw [← hf]
  exact congrArg (inner ℂ · x') (DFunLike.congr_fun h x)

/-- An operator of Hilbert spaces is unitary exactly when it keeps inner products and is onto. -/
theorem isUnitary_hil_iff {X Y : Hil.{u}} (f : X ⟶ Y) :
    @IsUnitary Hil.{u} _ hilDagger X Y f ↔
      (∀ x x' : X, inner ℂ (f x) (f x') = inner ℂ x x') ∧ Function.Surjective f := by
  rw [← comp_hilDagger_eq_id_iff]
  refine ⟨fun h => ⟨h.1, fun y => ⟨hilDagger.dagger f y, DFunLike.congr_fun h.2 y⟩⟩, fun h =>
    @IsUnitary.mk Hil.{u} _ hilDagger X Y f h.1 (DFunLike.ext _ _ fun y => ?_)⟩
  obtain ⟨x, rfl⟩ := h.2 y
  exact congrArg f (DFunLike.congr_fun h.1 x)

/-- The shift of square-summable sequences keeps inner products and is not onto. -/
theorem exists_linearIsometry_not_surjective :
    ∃ f : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ¬ Function.Surjective f := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) := default
  have ho := (b.orthonormal.comp _ (add_left_injective 1)).orthogonalFamily
  refine ⟨ho.linearIsometry, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h (b 0)
  have h₁ := (ho.hasSum_linearIsometry x).mapL (innerSL ℂ (b 0))
  have h₂ (i : ℕ) : inner ℂ (b 0) (x i • b (i + 1)) = 0 := by
    rw [inner_smul_right, b.orthonormal.inner_eq_zero (by simp), mul_zero]
  rw [hx] at h₁
  exact one_ne_zero ((inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (b.orthonormal.1 0)).symm.trans
    (h₁.tsum_eq.symm.trans ((tsum_congr h₂).trans tsum_zero)))

/-- Non-example: in infinite dimension an operator of a Hilbert space to itself may satisfy
`f ≫ f† = 𝟙` without being unitary. -/
theorem exists_comp_dagger_eq_id_not_isUnitary :
    ∃ (X : Hil.{0}) (f : X ⟶ X), f ≫ hilDagger.dagger f = 𝟙 X ∧
      ¬ @IsUnitary Hil.{0} _ hilDagger X X f := by
  obtain ⟨f, hf⟩ := exists_linearIsometry_not_surjective
  let X : Hil.{0} := ⟨lp (fun _ : ℕ => ℂ) 2⟩
  let g : X ⟶ X := f.toContinuousLinearMap
  exact ⟨X, g, (comp_hilDagger_eq_id_iff g).2 fun x x' => f.inner_map_map x x', fun h =>
    hf ((isUnitary_hil_iff g).1 h).2⟩

end Hilbert

/-! ### The other forms of the notion -/

section Bundled

/-- A category with a dagger structure, as a bundled dagger category with the same adjoints. -/
def toDaggerCat (C : Type u) [Category.{v} C] [DaggerCategory C] : DaggerCat.{v, u} where
  Obj := C
  adj f := f†
  adj_id := DaggerCategory.dagger_id
  adj_comp := DaggerCategory.dagger_comp
  adj_adj := DaggerCategory.dagger_dagger

/-- The dagger structure on the objects of a bundled dagger category, with the same adjoints. -/
@[reducible] def ofDaggerCat (D : DaggerCat.{v, u}) : DaggerCategory D.Obj where
  dagger f := D.adj f
  dagger_id := D.adj_id
  dagger_comp := D.adj_comp
  dagger_dagger := D.adj_adj

/-- Bundling and unbundling give back the same dagger category. -/
theorem toDaggerCat_ofDaggerCat (D : DaggerCat.{v, u}) :
    @toDaggerCat D.Obj _ (ofDaggerCat D) = D :=
  rfl

/-- Unbundling a bundled dagger structure gives it back. -/
theorem ofDaggerCat_toDaggerCat (C : Type u) [Category.{v} C] [d : DaggerCategory C] :
    ofDaggerCat (toDaggerCat C) = d :=
  rfl

/-- The dagger structures on a category `C` correspond one to one to the assignments `adj` of
the bundled notion: every one of them is the adjoint of exactly one dagger structure. -/
theorem existsUnique_dagger_eq_adj (D : DaggerCat.{v, u}) :
    ∃! d : DaggerCategory D.Obj, ∀ (X Y : D.Obj) (f : X ⟶ Y), d.dagger f = D.adj f := by
  refine ⟨ofDaggerCat D, fun X Y f => rfl, ?_⟩
  rintro ⟨d, h1, h2, h3⟩ hd
  have h : @d = @D.adj := funext fun X => funext fun Y => funext fun f => hd X Y f
  subst h
  rfl

/-- A conjugate-linear dagger on a complex linear category is in particular a dagger
structure. -/
@[reducible] def ofTensorCat (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [TensorCat.DaggerCategory C] : DaggerCategory C where
  dagger f := TensorCat.DaggerCategory.dagger f
  dagger_id := TensorCat.DaggerCategory.dagger_id
  dagger_comp := TensorCat.DaggerCategory.dagger_comp
  dagger_dagger := TensorCat.DaggerCategory.dagger_dagger

/-- Conversely, a dagger structure on a complex linear category comes from at most one
conjugate-linear dagger. -/
theorem ofTensorCat_injective (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    (d d' : TensorCat.DaggerCategory C) (h : @ofTensorCat C _ _ _ d = @ofTensorCat C _ _ _ d') :
    d = d' := by
  rcases d with ⟨f, h1, h2⟩
  rcases d' with ⟨g, h3, h4⟩
  have hfg : @f = @g := funext fun X => funext fun Y => LinearMap.ext fun φ =>
    congrFun (congrFun (congrFun (congrArg (fun e : DaggerCategory C => @e.dagger) h) X) Y) φ
  subst hfg
  rfl

end Bundled

end CategoryTheory.DaggerSanity
