import Canon.ClassicalLanglands.DModule.InverseImage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# Classes graded by codimension

Let `f : X ⟶ Y` be a map of smooth schemes, `δ` a number, `M` a D-module on `Y` and `N` one on
`X`. On the part where the relative dimension of `f` is `δ + n` the inverse image left adjoint to
the de Rham direct image is `f^* M` shifted by `-(δ + n)`, so a map `M ⟶ (f_* N)[-δ]` of
complexes, up to quasi-isomorphism, is a family of classes in `Ext^n(f^* M, N)`, the class of degree
`n` living on that part.  When `f_* N` has no cohomology below `-δ` these are the maps
`M ⟶ H^{-δ} f_* N`.

## Main definitions

* `LanglandsSatake.codimensionLocus`: the part where `f` has relative dimension `δ + n`.
* `LanglandsSatake.codimensionClasses`: the families of classes.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

section Graded

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D : C}

/-- The product of two families of classes: in degree `n` the sum of the composites of the
degrees `i` and `j` with `i + j = n`. -/
def gradedComp (x : ∀ i, Abelian.Ext A B i) (y : ∀ j, Abelian.Ext B D j) (n : ℕ) :
    Abelian.Ext A D n :=
  ∑ p ∈ (Finset.antidiagonal n).attach,
    (x p.1.1).comp (y p.1.2) (Finset.mem_antidiagonal.1 p.2)

/-- A family of classes followed by a map. -/
def gradedPost (x : ∀ i, Abelian.Ext A B i) (g : B ⟶ D) (n : ℕ) : Abelian.Ext A D n :=
  (x n).comp (Abelian.Ext.mk₀ g) (add_zero n)

/-- A family of classes preceded by a map. -/
def gradedPre (g : A ⟶ B) (y : ∀ j, Abelian.Ext B D j) (n : ℕ) : Abelian.Ext A D n :=
  (Abelian.Ext.mk₀ g).comp (y n) (zero_add n)

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasExt.{w'} C']

/-- The image of a family of classes by an exact functor. -/
def gradedMap (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (x : ∀ i, Abelian.Ext A B i) (n : ℕ) : Abelian.Ext (F.obj A) (F.obj B) n :=
  (x n).mapExactFunctor F

end Graded

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

/-- The part of `X` on which the relative dimension of `f : X ⟶ Y`, the difference of the
dimensions of `X` and `Y`, is `δ + n`. -/
def codimensionLocus (f : X ⟶ Y) (δ n : ℕ) : X.left.Opens :=
  ⨆ (p : ℕ × ℕ) (_ : p.1 = p.2 + (δ + n)), dimensionPairLocus f p

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The **classes graded by codimension** of `M` on `Y` and `N` on `X` along `f`: the subgroup of
the families `x n ∈ Ext^n(f^* M, N)` in which each `x n` is a class of the direct image on `X` of
the restriction of `f^* M` to the part where `dim X - dim Y = δ + n`, preceded by the restriction
map.  For a smooth `f`, where the left adjoint of the direct image is on that part `f^*` shifted
by `-(δ + n)`, these are the adjunct form of the maps `M ⟶ (f_* N)[-δ]` in the derived category,
which are the maps `M ⟶ H^{-δ} f_* N` when `f_* N` has no cohomology below `-δ`.

See more: standard notion (the adjunct form of a map to a direct image along a smooth map: the classes in Ext^n(f^* M, N) carried by the parts of relative dimension δ + n)
Convention: f^* is the inverse image in degree zero; the parts are open and disjoint, and restriction to one is taken as the map of a module to the direct image of its restriction; it is meant for smooth maps, and for other maps of smooth schemes the same subgroup is a stated default. -/
def codimensionClasses (f : X ⟶ Y) (δ : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    AddSubgroup (∀ n, Abelian.Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n) where
  carrier := {x | ∀ n, ∃ z : Abelian.Ext
      ((extendFromOpen (codimensionLocus f δ n) (differentialOperatorSheaf X)).obj
        ((transferBimodule f).sheafTensorOnSheaves.obj M)) N n,
    (Abelian.Ext.mk₀ ((extendFromOpenUnit (codimensionLocus f δ n)
      (differentialOperatorSheaf X)).app
        ((transferBimodule f).sheafTensorOnSheaves.obj M))).comp z (zero_add n) = x n}
  zero_mem' n := ⟨0, Abelian.Ext.comp_zero _ _ _ _ _⟩
  add_mem' {x y} hx hy n := by
    obtain ⟨z, hz⟩ := hx n
    obtain ⟨z', hz'⟩ := hy n
    exact ⟨z + z', by rw [Abelian.Ext.comp_add, hz, hz']; rfl⟩
  neg_mem' {x} hx n := by
    obtain ⟨z, hz⟩ := hx n
    exact ⟨-z, by rw [Abelian.Ext.comp_neg, hz]; rfl⟩

end LanglandsSatake

end
