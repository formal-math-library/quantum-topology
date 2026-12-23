import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.Postnikov
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

universe w u v u₁ u₂ v₁ v₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

namespace MonoidalData

variable {C : SSet.{u}}

/-- A monoidal structure is cocartesian if its unit `1` is initial and, for all objects `x` and
`y`, the canonical maps `x → x ⊗ y ← y` exhibit `x ⊗ y` as a coproduct of `x` and `y`.

The canonical map from `x` is the arrow `i` for which the right unitor `x ⊗ 1 → x` followed by `i`
is the tensor product of `x` with an arrow `g : 1 → y`; likewise the left unitor `1 ⊗ y → y`
followed by the canonical map from `y` is the tensor product of an arrow `f : 1 → x` with `y`.
As `1` is initial, `f` and `g` exist and are unique up to homotopy. -/
def IsCocartesian (μ : MonoidalData C) : Prop :=
  IsHomInitial C μ.unit ∧ ∀ (x y : C _⦋0⦌) (f : Edge μ.unit x) (g : Edge μ.unit y),
    ∃ c : InfinityCat.DiagramColimit (InfinityCat.DiscreteDiagram.hom
        fun k : ULift.{u} WalkingPair => pairFunction x y k.down),
      c.apex = μ.tensor.app _ (x, y) ∧
      IsComposite (μ.rightUnitor.component x).edge (c.leg (ULift.up WalkingPair.left)).edge
        ((μ.tensorLeft x).app _ g.edge) ∧
      IsComposite (μ.leftUnitor.component y).edge (c.leg (ULift.up WalkingPair.right)).edge
        ((μ.tensorRight y).app _ f.edge)

end MonoidalData

end SSet

namespace CategoryTheory.MonoidalCategory.endofunctorMonoidalCategory

open MonoidalLeftAction MonoidalRightAction

attribute [local instance] endofunctorMonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

scoped instance postcompRightAction : MonoidalRightAction (C ⥤ C) (D ⥤ C) where
  actionObj G F := G ⋙ F
  actionHom g f := g ◫ f
  actionHomLeft g F := Functor.whiskerRight g F
  actionHomRight G _ _ f := Functor.whiskerLeft G f
  actionAssocIso G F F' := (Functor.associator G F F').symm
  actionUnitIso G := Functor.rightUnitor G
  actionHom_def g f := by
    ext
    simp only [Functor.comp_obj, NatTrans.hcomp_app, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, NatTrans.naturality]

scoped instance precompLeftAction : MonoidalLeftAction (C ⥤ C) (C ⥤ D) where
  actionObj F G := F ⋙ G
  actionHom f g := f ◫ g
  actionHomLeft f G := Functor.whiskerRight f G
  actionHomRight F _ _ g := Functor.whiskerLeft F g
  actionAssocIso F F' G := Functor.associator F F' G
  actionUnitIso G := Functor.leftUnitor G
  actionHom_def f g := by
    ext
    simp only [Functor.comp_obj, NatTrans.hcomp_app, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, NatTrans.naturality]
  actionAssocIso_hom_naturality f g h := by
    ext
    simp only [Functor.comp_obj, endofunctorMonoidalCategory_tensorObj_obj, tensorHom_def,
      NatTrans.comp_app, NatTrans.hcomp_app, endofunctorMonoidalCategory_whiskerRight_app,
      endofunctorMonoidalCategory_whiskerLeft_app, NatTrans.naturality, Functor.map_comp,
      Functor.associator_hom_app, Category.comp_id, Functor.comp_map, Category.assoc,
      Category.id_comp]

abbrev postcompLeftActionMop : MonoidalLeftAction (C ⥤ C)ᴹᵒᵖ (D ⥤ C) :=
  monoidalOppositeLeftAction (C ⥤ C) (D ⥤ C)

abbrev precompRightActionMop : MonoidalRightAction (C ⥤ C)ᴹᵒᵖ (C ⥤ D) :=
  monoidalOppositeRightAction (C ⥤ C) (C ⥤ D)

end CategoryTheory.MonoidalCategory.endofunctorMonoidalCategory

namespace CategoryTheory.Mod

open MonObj MonoidalLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

@[simps]
def free : C ⥤ Mod C A where
  obj X :=
    { X := A ⊗ X
      mod :=
        { smul := (αₗ A A X).inv ≫ μ ⊵ₗ X
          one_smul := by
            change η[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = (λ_ (A ⊗ X)).hom
            rw [show η[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
              (α_ _ A X).inv ≫ (η[A] ▷ A ≫ μ[A]) ▷ X by monoidal, MonObj.one_mul]
            monoidal
          mul_smul := by
            change μ[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = (α_ A A (A ⊗ X)).hom ≫
              A ◁ ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X
            rw [show μ[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
              (α_ (A ⊗ A) A X).inv ≫ (μ[A] ▷ A ≫ μ[A]) ▷ X by monoidal, MonObj.mul_assoc]
            monoidal } }
  map {X Y} f := Hom.mk' (A ◁ f) (by
    change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ A ◁ f = A ◁ A ◁ f ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y
    rw [Category.assoc, ← whisker_exchange]
    monoidal)

@[simps]
def freeForgetAdj : free A ⊣ forget A where
  unit :=
    { app X := (λ_ X).inv ≫ η[A] ▷ X
      naturality {X Y} f := by
        change f ≫ (λ_ Y).inv ≫ η[A] ▷ Y = ((λ_ X).inv ≫ η[A] ▷ X) ≫ A ◁ f
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc] }
  counit :=
    { app M := Hom.mk' γ[A, M.X] ((Category.assoc _ _ _).trans M.assoc_flip.symm)
      naturality {M N} f := by
        ext
        exact (IsModHom.smul_hom (A := A) (f := f.hom)).symm }
  left_triangle_components X := by
    ext
    change A ◁ ((λ_ X).inv ≫ η[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = 𝟙 (A ⊗ X)
    rw [show A ◁ ((λ_ X).inv ≫ η[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
      (ρ_ A).inv ▷ X ≫ (A ◁ η[A] ≫ μ[A]) ▷ X by monoidal, MonObj.mul_one]
    monoidal
  right_triangle_components M := (Category.assoc _ _ _).trans
    ((congrArg _ (ModObj.one_smul (M := A) M.X)).trans (Iso.inv_hom_id _))

abbrev BarResolution (M : Mod C A) : Type _ :=
  (freeForgetAdj A).BarResolution M

end CategoryTheory.Mod
