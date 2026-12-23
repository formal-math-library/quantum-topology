/-
The rational linear structure of graded finite sets and matrices of degree zero.
-/
import Canon.Lemmas.CategoryTheory.GradedMat.Bicategory
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The rational linear structure of graded finite sets

The category `GradedMat` of graded finite sets and rational matrices of degree zero is linear
over `ℚ`: a rational number multiplies the matrix of a morphism.  So are the categories of
1-morphisms of the bicategory `GradedMatBicategory ι`.  A morphism between two graded finite
sets that have no elements of equal degree is zero.

## Main definitions and results

* the instance `Linear ℚ GradedMat`, with `CategoryTheory.GradedMat.mat_smul`.
* `CategoryTheory.GradedMat.eq_zero_of_deg_ne`: a morphism between graded finite sets without
  elements of equal degree is zero.
* `CategoryTheory.GradedMat.pointHom`: the morphism with entry `1` between two one-element sets
  of the same degree; `CategoryTheory.GradedMat.eq_smul_pointHom`: every morphism between them
  is a rational multiple of it.
* `CategoryTheory.GradedMatBicategory.linearHom`: the linear structure of the categories of
  1-morphisms of the bicategory.
-/

namespace CategoryTheory

namespace GradedMat

/-- The category of graded finite sets is linear over `ℚ`: a rational number multiplies the matrix
of a morphism. -/
instance : Linear ℚ GradedMat where
  homModule X Y := inferInstanceAs (Module ℚ (homSub X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.smul_mul r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.mul_smul f.1 r g.1)

/-- The matrix of a rational multiple of a morphism. -/
@[simp]
theorem mat_smul {X Y : GradedMat} (r : ℚ) (f : X ⟶ Y) : mat (r • f) = r • mat f :=
  rfl

/-- A morphism between two graded finite sets that have no elements of equal degree is zero. -/
theorem eq_zero_of_deg_ne {X Y : GradedMat} (f : X ⟶ Y) (h : ∀ x y, X.deg x ≠ Y.deg y) :
    f = 0 :=
  hom_ext (Matrix.ext fun x y => mat_apply_of_ne f (h x y))

/-- The morphism with entry `1` between two graded finite sets with one element each, of the
same degree. -/
def pointHom {X Y : GradedMat} [Unique X.carrier] [Unique Y.carrier]
    (h : X.deg default = Y.deg default) : X ⟶ Y :=
  ofMat (Matrix.of fun _ _ => 1) fun x y h' =>
    (h' (by rw [Unique.eq_default x, Unique.eq_default y, h])).elim

/-- The morphism `pointHom` is not zero. -/
theorem pointHom_ne_zero {X Y : GradedMat} [Unique X.carrier] [Unique Y.carrier]
    (h : X.deg default = Y.deg default) : pointHom h ≠ 0 := fun e =>
  one_ne_zero (α := ℚ) (congrFun (congrFun (congrArg mat e) default) default)

/-- Every morphism between two graded finite sets with one element each, of the same degree, is
a rational multiple of `pointHom`. -/
theorem eq_smul_pointHom {X Y : GradedMat} [Unique X.carrier] [Unique Y.carrier]
    (h : X.deg default = Y.deg default) (f : X ⟶ Y) :
    f = mat f default default • pointHom h :=
  hom_ext (Matrix.ext fun x y => by
    rw [Unique.eq_default x, Unique.eq_default y, mat_smul, Matrix.smul_apply]
    exact (mul_one _).symm)

end GradedMat

namespace GradedMatBicategory

universe u

variable {ι : Type u}

/-- The category of 1-morphisms between two objects of `GradedMatBicategory ι` is linear over `ℚ`.
-/
instance linearHom (a b : GradedMatBicategory ι) : Linear ℚ (a ⟶ b) :=
  inferInstanceAs (Linear ℚ GradedMat)

end GradedMatBicategory

end CategoryTheory
