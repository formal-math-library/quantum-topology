import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate


open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

section

universe v v' u

structure RightAdjointDiagram {I : Type v} [Category.{v'} I] (F : I ⥤ QCat.{u}) where
  right {i j : I} (f : i ⟶ j) : F.obj j ⟶ F.obj i
  adj {i j : I} (f : i ⟶ j) : Bicategory.Adjunction (F.map f) (right f)

end

noncomputable def RightAdjointDiagram.mapComp.{v, v', u} {I : Type v} [Category.{v'} I]
    {F : I ⥤ QCat.{u}} (R : RightAdjointDiagram F) {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    @Iso (F.obj k ⟶ F.obj i) (Bicategory.homCategory (B := QCat.{u}) _ _)
      (R.right (f ≫ g)) (R.right g ≫ R.right f) :=
  Bicategory.conjugateIsoEquiv (R.adj (f ≫ g)) ((R.adj f).comp (R.adj g))
    (eqToIso (F.map_comp f g).symm)

noncomputable def RightAdjointDiagram.mapId.{v, v', u} {I : Type v} [Category.{v'} I]
    {F : I ⥤ QCat.{u}} (R : RightAdjointDiagram F) (i : I) :
    @Iso (F.obj i ⟶ F.obj i) (Bicategory.homCategory (B := QCat.{u}) _ _)
      (R.right (𝟙 i)) (𝟙 (F.obj i)) :=
  Bicategory.conjugateIsoEquiv (R.adj (𝟙 i)) (Bicategory.Adjunction.id (F.obj i))
    (eqToIso (F.map_id i).symm)

section

universe w u

/-- A *cocomplete symmetric monoidal* ∞-category: a cocomplete ∞-category with a monoidal and a
symmetric structure, whose tensor product commutes with small colimits in each variable.

The two structures satisfy the laws of a symmetric monoidal category up to homotopy. The notion with
all higher coherences is `SSet.IsCocompleteSymmetricMonoidal`.

See more: agkrrv-restricted-variation p.275 -/
structure CocompleteSymmetricMonoidal (C : SSet.{u}) where
  /-- The tensor product, its unit and its associativity. -/
  monoidal : MonoidalData C
  /-- The symmetry of the tensor product. -/
  symmetric : monoidal.SymmetricData
  /-- `C` is an ∞-category. -/
  quasicategory : C.Quasicategory
  /-- `C` has all small colimits. -/
  isCocomplete : IsCocomplete.{w} C
  /-- `a ⊗ -` commutes with small colimits. -/
  continuous_tensorLeft (a : C _⦋0⦌) : PreservesSmallColimits.{w} (monoidal.tensorLeft a)
  /-- `- ⊗ b` commutes with small colimits. -/
  continuous_tensorRight (b : C _⦋0⦌) : PreservesSmallColimits.{w} (monoidal.tensorRight b)

end

end SSet
