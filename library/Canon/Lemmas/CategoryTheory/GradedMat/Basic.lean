/-
Graded finite sets and rational matrices of degree zero: a small model of the category of
finite-dimensional graded vector spaces.
-/
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Defs

/-!
# Graded finite sets and matrices of degree zero

An object of `GradedMat` is a finite set with a degree function to `ℤ`: a homogeneous basis of a
finite-dimensional graded vector space over `ℚ`.  A morphism from `X` to `Y` is a rational matrix
with rows indexed by `X` and columns by `Y` whose entry at `(x, y)` is zero unless `x` and `y`
have the same degree: a linear map of degree zero, written on the bases.  Composition is the
product of matrices, in the order of the composition.

## Main definitions and results

* `CategoryTheory.GradedMat`: the objects, with the category structure and the preadditive
  structure.
* `CategoryTheory.GradedMat.ofEquiv`: the isomorphism given by a bijection of the bases that
  preserves the degrees.
* `CategoryTheory.GradedMat.sum`: the disjoint union of two graded finite sets, which is their
  direct sum; `GradedMat` has binary biproducts.
-/

namespace CategoryTheory

open Limits

/-- A finite set with a degree function to the integers: a homogeneous basis of a
finite-dimensional graded rational vector space. -/
structure GradedMat : Type 1 where
  /-- The set. -/
  carrier : Type
  /-- The set is finite. -/
  [fintype : Fintype carrier]
  /-- Equality in the set is decidable. -/
  [decEq : DecidableEq carrier]
  /-- The degree of an element. -/
  deg : carrier → ℤ

namespace GradedMat

/-- The underlying set of a graded finite set is finite. -/
instance (X : GradedMat) : Fintype X.carrier :=
  X.fintype

/-- Equality in the underlying set of a graded finite set is decidable. -/
instance (X : GradedMat) : DecidableEq X.carrier :=
  X.decEq

/-- The rational matrices from `X` to `Y` of degree zero: the entry at `(x, y)` is zero unless
`x` and `y` have the same degree. -/
def homSub (X Y : GradedMat) : Submodule ℚ (Matrix X.carrier Y.carrier ℚ) where
  carrier := {M | ∀ x y, X.deg x ≠ Y.deg y → M x y = 0}
  add_mem' {M N} hM hN x y h := by rw [Matrix.add_apply, hM x y h, hN x y h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' r M hM x y h := by rw [Matrix.smul_apply, hM x y h, smul_zero]

/-- The product of matrices of degree zero has degree zero. -/
theorem mul_mem_homSub {X Y Z : GradedMat} {M : Matrix X.carrier Y.carrier ℚ}
    {N : Matrix Y.carrier Z.carrier ℚ} (hM : M ∈ homSub X Y) (hN : N ∈ homSub Y Z) :
    M * N ∈ homSub X Z := fun x z h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hxy : X.deg x = Y.deg y
  · rw [hN y z (fun e => h (hxy.trans e)), mul_zero]
  · rw [hM x y hxy, zero_mul]

/-- The identity matrix has degree zero. -/
theorem one_mem_homSub (X : GradedMat) : (1 : Matrix X.carrier X.carrier ℚ) ∈ homSub X X :=
  fun _ _ h => Matrix.one_apply_ne fun e => h (congrArg X.deg e)

/-- The category of graded finite sets: a morphism from `X` to `Y` is a rational matrix of degree
zero, the identity is the identity matrix, and the composite `f ≫ g` is the product of the matrix of
`f` and the matrix of `g`. -/
instance : Category.{0} GradedMat where
  Hom X Y := homSub X Y
  id X := ⟨1, one_mem_homSub X⟩
  comp f g := ⟨f.1 * g.1, mul_mem_homSub f.2 g.2⟩
  id_comp f := Subtype.ext (Matrix.one_mul f.1)
  comp_id f := Subtype.ext (Matrix.mul_one f.1)
  assoc f g h := Subtype.ext (Matrix.mul_assoc f.1 g.1 h.1)

/-- The matrix of a morphism. -/
def mat {X Y : GradedMat} (f : X ⟶ Y) : Matrix X.carrier Y.carrier ℚ :=
  Subtype.val (p := fun M => M ∈ homSub X Y) f

/-- The morphism with a given matrix of degree zero. -/
def ofMat {X Y : GradedMat} (M : Matrix X.carrier Y.carrier ℚ) (hM : M ∈ homSub X Y) : X ⟶ Y :=
  (⟨M, hM⟩ : homSub X Y)

/-- The matrix of the morphism with a given matrix `M` of degree zero is `M`. -/
@[simp]
theorem mat_ofMat {X Y : GradedMat} (M : Matrix X.carrier Y.carrier ℚ) (hM : M ∈ homSub X Y) :
    mat (ofMat M hM) = M :=
  rfl

/-- Two morphisms with the same matrix are equal. -/
theorem hom_ext {X Y : GradedMat} {f g : X ⟶ Y} (h : mat f = mat g) : f = g :=
  Subtype.ext h

/-- The entries of the matrix of a morphism between elements of different degrees are zero. -/
theorem mat_apply_of_ne {X Y : GradedMat} (f : X ⟶ Y) {x : X.carrier} {y : Y.carrier}
    (h : X.deg x ≠ Y.deg y) : mat f x y = 0 :=
  Subtype.property (p := fun M => M ∈ homSub X Y) f x y h

/-- The matrix of the identity morphism is the identity matrix. -/
@[simp]
theorem mat_id (X : GradedMat) : mat (𝟙 X) = 1 :=
  rfl

/-- The matrix of a composite `f ≫ g` is the product of the matrix of `f` and the matrix of `g`. -/
@[simp]
theorem mat_comp {X Y Z : GradedMat} (f : X ⟶ Y) (g : Y ⟶ Z) : mat (f ≫ g) = mat f * mat g :=
  rfl

/-- The category of graded finite sets is preadditive: morphisms are added as matrices. -/
instance : Preadditive GradedMat where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

/-- The matrix of a sum of two morphisms is the sum of their matrices. -/
@[simp]
theorem mat_add {X Y : GradedMat} (f g : X ⟶ Y) : mat (f + g) = mat f + mat g :=
  rfl

/-- The matrix of the zero morphism is zero. -/
@[simp]
theorem mat_zero (X Y : GradedMat) : mat (0 : X ⟶ Y) = 0 :=
  rfl

/-- The matrix of a map `e` of the bases: the entry at `(x, y)` is `1` if `e x = y` and `0`
otherwise. -/
def permMat {α β : Type} [DecidableEq β] (e : α → β) : Matrix α β ℚ :=
  Matrix.of fun x y => if e x = y then 1 else 0

/-- The entry of `permMat e` at `(x, y)` is `1` if `e x = y` and `0` otherwise. -/
theorem permMat_apply {α β : Type} [DecidableEq β] (e : α → β) (x : α) (y : β) :
    permMat e x y = if e x = y then 1 else 0 :=
  rfl

/-- Multiplying on the left by the matrix of a map of the bases reindexes the rows. -/
theorem permMat_mul {α β γ : Type} [Fintype β] [DecidableEq β] (e : α → β) (M : Matrix β γ ℚ) :
    permMat e * M = M.submatrix e id := by
  ext x z
  simp [Matrix.mul_apply, permMat_apply]

/-- Multiplying on the right by the matrix of a bijection of the bases reindexes the columns. -/
theorem mul_permMat {α β γ : Type} [Fintype β] [DecidableEq β] [DecidableEq γ] (e : β ≃ γ)
    (M : Matrix α β ℚ) : M * permMat e = M.submatrix id e.symm := by
  ext x z
  simp [Matrix.mul_apply, permMat_apply, ← Equiv.eq_symm_apply]

/-- The matrix of the identity map is the identity matrix. -/
theorem permMat_id {α : Type} [DecidableEq α] : permMat (id : α → α) = 1 := by
  ext x y
  simp [permMat_apply, Matrix.one_apply]

/-- The matrix of a composite of maps of the bases. -/
theorem permMat_mul_permMat {α β γ : Type} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (e : α → β) (e' : β → γ) : permMat e * permMat e' = permMat (e' ∘ e) := by
  rw [permMat_mul]
  rfl

/-- The matrix of a map of the bases that preserves the degrees has degree zero. -/
theorem permMat_mem_homSub {X Y : GradedMat} (e : X.carrier → Y.carrier)
    (h : ∀ x, Y.deg (e x) = X.deg x) : permMat e ∈ homSub X Y := fun x y hxy => by
  rw [permMat_apply, if_neg]
  rintro rfl
  exact hxy (h x).symm

/-- The isomorphism given by a bijection of the bases that preserves the degrees. -/
def ofEquiv {X Y : GradedMat} (e : X.carrier ≃ Y.carrier) (h : ∀ x, Y.deg (e x) = X.deg x) :
    X ≅ Y where
  hom := ofMat (permMat e) (permMat_mem_homSub e h)
  inv := ofMat (permMat e.symm) (permMat_mem_homSub e.symm fun y => by
    rw [← h (e.symm y), Equiv.apply_symm_apply])
  hom_inv_id := hom_ext (by
    rw [mat_comp, mat_ofMat, mat_ofMat, permMat_mul_permMat, Equiv.symm_comp_self, permMat_id,
      mat_id])
  inv_hom_id := hom_ext (by
    rw [mat_comp, mat_ofMat, mat_ofMat, permMat_mul_permMat, Equiv.self_comp_symm, permMat_id,
      mat_id])

/-- The matrix of the isomorphism given by a bijection `e` of the bases that preserves the degrees
is `permMat e`. -/
@[simp]
theorem mat_ofEquiv_hom {X Y : GradedMat} (e : X.carrier ≃ Y.carrier)
    (h : ∀ x, Y.deg (e x) = X.deg x) : mat (ofEquiv e h).hom = permMat e :=
  rfl

/-- The matrix of the inverse of the isomorphism given by a bijection `e` of the bases that
preserves the degrees is `permMat e.symm`. -/
@[simp]
theorem mat_ofEquiv_inv {X Y : GradedMat} (e : X.carrier ≃ Y.carrier)
    (h : ∀ x, Y.deg (e x) = X.deg x) : mat (ofEquiv e h).inv = permMat e.symm :=
  rfl

/-- The disjoint union of two graded finite sets. -/
abbrev sum (X Y : GradedMat) : GradedMat where
  carrier := X.carrier ⊕ Y.carrier
  deg := Sum.elim X.deg Y.deg

/-- The inclusion of the first summand of a disjoint union. -/
def sumInl (X Y : GradedMat) : X ⟶ sum X Y :=
  ofMat (permMat Sum.inl) (permMat_mem_homSub (Y := sum X Y) Sum.inl fun _ => rfl)

/-- The inclusion of the second summand of a disjoint union. -/
def sumInr (X Y : GradedMat) : Y ⟶ sum X Y :=
  ofMat (permMat Sum.inr) (permMat_mem_homSub (Y := sum X Y) Sum.inr fun _ => rfl)

/-- The projection of a disjoint union to its first summand. -/
def sumFst (X Y : GradedMat) : sum X Y ⟶ X :=
  ofMat (permMat Sum.inl).transpose fun s x h => by
    rw [Matrix.transpose_apply, permMat_apply, if_neg]
    rintro rfl
    exact h rfl

/-- The projection of a disjoint union to its second summand. -/
def sumSnd (X Y : GradedMat) : sum X Y ⟶ Y :=
  ofMat (permMat Sum.inr).transpose fun s y h => by
    rw [Matrix.transpose_apply, permMat_apply, if_neg]
    rintro rfl
    exact h rfl

/-- The matrix of the inclusion of the first summand of a disjoint union is the matrix of the map
`Sum.inl` of the bases. -/
@[simp]
theorem mat_sumInl (X Y : GradedMat) : mat (sumInl X Y) = permMat Sum.inl :=
  rfl

/-- The matrix of the inclusion of the second summand of a disjoint union is the matrix of the map
`Sum.inr` of the bases. -/
@[simp]
theorem mat_sumInr (X Y : GradedMat) : mat (sumInr X Y) = permMat Sum.inr :=
  rfl

/-- The matrix of the projection of a disjoint union to its first summand is the transpose of the
matrix of the map `Sum.inl` of the bases. -/
@[simp]
theorem mat_sumFst (X Y : GradedMat) : mat (sumFst X Y) = (permMat Sum.inl).transpose :=
  rfl

/-- The matrix of the projection of a disjoint union to its second summand is the transpose of the
matrix of the map `Sum.inr` of the bases. -/
@[simp]
theorem mat_sumSnd (X Y : GradedMat) : mat (sumSnd X Y) = (permMat Sum.inr).transpose :=
  rfl

/-- The disjoint union of two graded finite sets, with the inclusions and the projections. -/
def sumBicone (X Y : GradedMat) : BinaryBicone X Y where
  pt := sum X Y
  fst := sumFst X Y
  snd := sumSnd X Y
  inl := sumInl X Y
  inr := sumInr X Y
  inl_fst := hom_ext (by
    ext x x'
    simp [Matrix.mul_apply, permMat_apply, Matrix.one_apply])
  inl_snd := hom_ext (by
    ext x y
    simp [Matrix.mul_apply, permMat_apply])
  inr_fst := hom_ext (by
    ext y x
    simp [Matrix.mul_apply, permMat_apply])
  inr_snd := hom_ext (by
    ext y y'
    simp [Matrix.mul_apply, permMat_apply, Matrix.one_apply])

/-- The inclusions and the projections of a disjoint union decompose its identity. -/
theorem sumFst_sumInl_add_sumSnd_sumInr (X Y : GradedMat) :
    sumFst X Y ≫ sumInl X Y + sumSnd X Y ≫ sumInr X Y = 𝟙 (sum X Y) := by
  apply hom_ext
  rw [mat_add, mat_comp, mat_comp, mat_id, mat_sumFst, mat_sumInl, mat_sumSnd, mat_sumInr]
  ext s t
  rcases s with x | y <;> rcases t with x' | y' <;>
    simp [Matrix.mul_apply, permMat_apply, Matrix.one_apply, Matrix.add_apply, eq_comm]

/-- The disjoint union of two graded finite sets is their direct sum. -/
def sumIsBilimit (X Y : GradedMat) : (sumBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ (sumFst_sumInl_add_sumSnd_sumInr X Y)

/-- The category of graded finite sets has binary biproducts, given by the disjoint unions. -/
instance : HasBinaryBiproducts GradedMat :=
  ⟨fun X Y => HasBinaryBiproduct.mk ⟨sumBicone X Y, sumIsBilimit X Y⟩⟩

/-- The direct sum of two objects is isomorphic to their disjoint union. -/
noncomputable def biprodIsoSum (X Y : GradedMat) : X ⊞ Y ≅ sum X Y :=
  (biprod.uniqueUpToIso X Y (sumIsBilimit X Y)).symm

end GradedMat

end CategoryTheory
