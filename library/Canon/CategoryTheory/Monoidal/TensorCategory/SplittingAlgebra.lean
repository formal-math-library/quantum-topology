import Canon.CategoryTheory.Monoidal.TensorCategory.Tannakian
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe v u

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory

namespace CommIndAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An *`A`-algebra*: an algebra `B ∈ C` (§9.10 convention: a nonzero commutative unital
ind-algebra) together with a unit homomorphism `1 : A → B`, i.e. a morphism of ind-objects
`A → B` that preserves the unit, `1(1_A) = 1_B`, and the multiplication,
`1(a · a') = 1(a) · 1(a')`: a monoidal natural transformation (Mathlib's `NatTrans.IsMonoidal`,
whose fields `unit` and `tensor` are these two laws). This is the second of the source's two
forms; in the first, `B` is a commutative unital algebra in `C_A`, where `A` acts on `B` by
`b · a = b 1(a)`.
The source takes C symmetric fusion; here any braided monoidal C.
See more: EGNO, Tensor categories, §9.10, unnumbered, prose after the base change functor.
Catalogue: qt-def-a-algebra. -/
structure Algebra (A : CommIndAlgebra C) extends CommIndAlgebra C where
  /-- The unit homomorphism `1 : A → B`. -/
  algebraMap : A.obj ⟶ obj
  /-- The unit homomorphism preserves the unit and the multiplication. -/
  isMonoidal : NatTrans.IsMonoidal algebraMap

attribute [instance] Algebra.isMonoidal

variable {A : CommIndAlgebra C}

/-- A morphism of ind-objects `g : M → N` from an `A`-module `M` to a `B`-module `N`, `B` an
`A`-algebra, is *`A`-linear*: it is a morphism of `C_A` when `N` is an `A`-module through the
unit homomorphism, `g(m · a) = g(m) · 1(a)`.
See more: EGNO, Tensor categories, §9.10, unnumbered, prose before Lemma 9.10.8.
Catalogue: qt-def-extension-of-scalars. -/
def Algebra.IsLinear (B : A.Algebra) {M : A.Mod} {N : B.toCommIndAlgebra.Mod}
    (g : M.obj ⟶ N.obj) : Prop :=
  ∀ X Y : Cᵒᵖ, M.act X Y ≫ g.app (X ⊗ Y) = (g.app X ⊗ₘ B.algebraMap.app Y) ≫ N.act X Y

/-- The *extension of scalars* `M_B = M ⊗_A B ∈ C_B` of `M ∈ C_A` along an `A`-algebra `B`,
given by its universal property: a `B`-module `M_B` with an `A`-linear map `M → M_B`
(`m ↦ m ⊗ 1`) through which every `A`-linear map from `M` into a `B`-module factors through a
unique morphism of `B`-modules. So `M ↦ M_B` is left adjoint to restriction of scalars along
`1 : A → B`. `M ⊗_A B` is such a datum, and any two are isomorphic.
See more: EGNO, Tensor categories, §9.10, unnumbered, prose before Lemma 9.10.8.
Catalogue: qt-def-extension-of-scalars. -/
structure ExtensionOfScalars (B : A.Algebra) (M : A.Mod) where
  /-- The `B`-module `M_B`. -/
  obj : B.toCommIndAlgebra.Mod
  /-- The map `M → M_B`, `m ↦ m ⊗ 1`. -/
  unit : M.obj ⟶ obj.obj
  /-- The map `M → M_B` is `A`-linear. -/
  isLinear : B.IsLinear unit
  /-- Every `A`-linear map from `M` into a `B`-module factors uniquely through `M_B`. -/
  universal (N : B.toCommIndAlgebra.Mod) (g : M.obj ⟶ N.obj) :
    B.IsLinear g → ∃! h : Mod.Hom obj N, unit ≫ h.hom = g

end CommIndAlgebra

end CategoryTheory
