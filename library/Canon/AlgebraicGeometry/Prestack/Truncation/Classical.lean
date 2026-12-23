import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup


universe w v u v' u'

open CategoryTheory Opposite Topology

def HomotopyGroup.induced {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) : HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (sa := GenLoop.Homotopic.setoid N x) (sb := GenLoop.Homotopic.setoid N (f x))
    (fun γ => ⟨f.comp γ.1, fun y hy => congrArg f (γ.2 y hy)⟩)
    fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f

namespace AlgebraicGeometry

namespace Prestack

variable (D : Type u) [Category.{v} D]

def IsTruncated (k : ℕ) : ObjectProperty (Dᵒᵖ ⥤ TopCat.{w}) := fun Y =>
  ∀ (S : Dᵒᵖ) (m : ℕ), k < m → ∀ y : Y.obj S, Subsingleton (π_ m (Y.obj S) y)

abbrev Truncated (k : ℕ) : Type _ :=
  (IsTruncated D k : ObjectProperty (Dᵒᵖ ⥤ TopCat.{w})).FullSubcategory

structure PostnikovTruncation (k : ℕ) where
  functor : (Dᵒᵖ ⥤ TopCat.{w}) ⥤ Truncated D k
  unit : 𝟭 (Dᵒᵖ ⥤ TopCat.{w}) ⟶ functor ⋙ ObjectProperty.ι _
  nonempty_of_obj (Y : Dᵒᵖ ⥤ TopCat.{w}) (S : Dᵒᵖ) :
    ∀ _ : (functor.obj Y).obj.obj S, Nonempty (Y.obj S)
  bijective_map (Y : Dᵒᵖ ⥤ TopCat.{w}) (S : Dᵒᵖ) (m : ℕ) (hm : m ≤ k) (y : Y.obj S) :
    Function.Bijective (HomotopyGroup.induced (N := Fin m) ((unit.app Y).app S).hom y)

end Prestack

structure ClassicalPrestack where
  toPseudofunctor : Pseudofunctor (LocallyDiscrete AffineScheme.{u}ᵒᵖ) Cat.{u, u}
  isGroupoid (S : LocallyDiscrete AffineScheme.{u}ᵒᵖ) : IsGroupoid (toPseudofunctor.obj S)

section Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (coconn : ℕ → ObjectProperty C) {A : Type u'} [Category.{v'} A]

def IsCoconnectiveStack (n : ℕ) : ObjectProperty (Sheaf J A) := fun Y =>
  ∀ Z : Sheaf J A,
    Function.Bijective fun f : Y ⟶ Z => Functor.whiskerLeft (coconn n).ι.op f.hom

def IsClassicalStack : ObjectProperty (Sheaf J A) :=
  IsCoconnectiveStack J coconn 0

abbrev ClassicalStack : Type _ :=
  (IsClassicalStack J coconn : ObjectProperty (Sheaf J A)).FullSubcategory

def IsEventuallyCoconnectiveStack : ObjectProperty (Sheaf J A) := fun Y =>
  ∃ n : ℕ, IsCoconnectiveStack J coconn n Y

end Stack

end AlgebraicGeometry
