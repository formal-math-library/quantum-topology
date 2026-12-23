import Canon.CategoryTheory.Monoidal.Fusion.Dualizable
import Canon.TensorCat.Basic

/-!
# The 2-category of finite semisimple module categories

For a linear monoidal category `A` over a field `k`, the finite semisimple right `A`-module
categories, their linear module functors and the module transformations between these form a
bicategory, written `Mod(A)`.

## Main definitions

* `CategoryTheory.SemisimpleModuleCat k A`: a finite semisimple right `A`-module category.
* `CategoryTheory.SemisimpleModuleCat.bicategory`: the bicategory `Mod(A)`.
-/

universe v u w v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

variable (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

set_option linter.checkUnivs false in
/-- A finite semisimple right module category over the linear monoidal category `A`: a
`k`-linear abelian category with finite-dimensional morphism spaces, with only finitely many
simple objects up to isomorphism and with every object a finite direct sum of simple objects,
together with a `k`-bilinear right action of `A`. The source takes `A` multifusion; no datum
or law of the notion uses this, and for multifusion `A` the notion is the source's.

See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: the source's hypothesis that the acting category is multifusion is dropped, no datum or law using it, so `A` is any linear monoidal category; finite means finite abelian, automatic when semisimple. -/
structure SemisimpleModuleCat where
  /-- The underlying category. -/
  carrier : Type u
  /-- The category structure. -/
  [category : Category.{v} carrier]
  /-- The addition of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- The scalar multiplication of morphisms. -/
  [linear : Linear k carrier]
  /-- The right action of `A`. -/
  [action : MonoidalRightAction A carrier]
  /-- The category is finite abelian. -/
  [isFiniteAbelian : TensorCat.IsFiniteAbelian k carrier]
  /-- The category is semisimple. -/
  [isSemisimple : TensorCat.IsSemisimple carrier]
  /-- The action is bilinear. -/
  [isLinearRightAction : IsLinearRightAction k A carrier]

namespace SemisimpleModuleCat

variable (M : SemisimpleModuleCat.{v, u} k A)

/-- The category structure of an object of `Mod(A)`. -/
instance instCategoryCarrier : Category.{v} M.carrier := M.category

/-- The addition of morphisms of an object of `Mod(A)`. -/
instance instPreadditiveCarrier : Preadditive M.carrier := M.preadditive

/-- The scalar multiplication of morphisms of an object of `Mod(A)`. -/
instance instLinearCarrier : Linear k M.carrier := M.linear

/-- The right action on an object of `Mod(A)`. -/
instance instActionCarrier : MonoidalRightAction A M.carrier := M.action

/-- An object of `Mod(A)` is finite abelian. -/
instance : TensorCat.IsFiniteAbelian k M.carrier := M.isFiniteAbelian

/-- An object of `Mod(A)` is semisimple. -/
instance : TensorCat.IsSemisimple M.carrier := M.isSemisimple

/-- The action on an object of `Mod(A)` is bilinear. -/
instance : IsLinearRightAction k A M.carrier := M.isLinearRightAction

variable {k A} {L M N P : SemisimpleModuleCat.{v, u} k A}

/-- The identity module functor. -/
abbrev idHom (M : SemisimpleModuleCat.{v, u} k A) :
    RightModuleFunctor k A M.carrier M.carrier where
  functor := 𝟭 M.carrier
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩

/-- The composite of two module functors, in diagram order. -/
abbrev compHom (F : RightModuleFunctor k A L.carrier M.carrier)
    (G : RightModuleFunctor k A M.carrier N.carrier) :
    RightModuleFunctor k A L.carrier N.carrier where
  functor := F.functor ⋙ G.functor
  isRightExactLinear := by
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    obtain ⟨_, _, _⟩ := G.isRightExactLinear
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Whiskering a module transformation by a module functor applied first. -/
@[simps]
def whiskerLeftHom (F : RightModuleFunctor k A L.carrier M.carrier)
    {G H : RightModuleFunctor k A M.carrier N.carrier} (t : G ⟶ H) :
    compHom F G ⟶ compHom F H :=
  ⟨Functor.whiskerLeft F.functor t.1, fun m a => by
    simp only [Functor.whiskerLeft_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, Category.assoc, reassoc_of% (t.2 (F.functor.obj m) a),
      NatTrans.naturality]⟩

/-- Whiskering a module transformation by a module functor applied afterwards. -/
@[simps]
def whiskerRightHom {F G : RightModuleFunctor k A L.carrier M.carrier} (t : F ⟶ G)
    (H : RightModuleFunctor k A M.carrier N.carrier) : compHom F H ⟶ compHom G H :=
  ⟨Functor.whiskerRight t.1 H.functor, fun m a => by
    simp only [Functor.whiskerRight_app, Functor.RightLinear.comp_μᵣ,
      Functor.comp_obj, μᵣ_naturality_left_assoc, ← Functor.map_comp, t.2 m a, Category.assoc]⟩

/-- The associativity of composition of module functors. -/
def assocIso (F : RightModuleFunctor k A L.carrier M.carrier)
    (G : RightModuleFunctor k A M.carrier N.carrier)
    (H : RightModuleFunctor k A N.carrier P.carrier) :
    compHom (compHom F G) H ≅ compHom F (compHom G H) :=
  RightModuleFunctor.isoMk (Functor.associator _ _ _) fun m a => by simp

/-- The left unit law of composition of module functors. -/
def leftUnitorIso (F : RightModuleFunctor k A L.carrier M.carrier) :
    compHom (idHom L) F ≅ F :=
  RightModuleFunctor.isoMk (Functor.leftUnitor _) fun m a => by simp

/-- The right unit law of composition of module functors. -/
def rightUnitorIso (F : RightModuleFunctor k A L.carrier M.carrier) :
    compHom F (idHom M) ≅ F :=
  RightModuleFunctor.isoMk (Functor.rightUnitor _) fun m a => by simp

/-- The underlying transformation of a composite of module transformations. -/
@[simp]
theorem comp_val {F G H : RightModuleFunctor k A L.carrier M.carrier} (s : F ⟶ G) (t : G ⟶ H) :
    (s ≫ t).1 = s.1 ≫ t.1 := rfl

/-- The underlying transformation of an identity module transformation. -/
@[simp]
theorem id_val (F : RightModuleFunctor k A L.carrier M.carrier) :
    Subtype.val (𝟙 F : F ⟶ F) = 𝟙 F.functor := rfl

attribute [local simp] assocIso leftUnitorIso rightUnitorIso RightModuleFunctor.isoMk

variable (k A) in
/-- The bicategory `Mod(A)`: objects are the finite semisimple right `A`-module categories,
1-morphisms the linear module functors and 2-morphisms the module transformations, composed as
functors and natural transformations are.

See more: standard textbooks
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: the source's hypothesis that the acting category is multifusion is dropped, no datum or law using it, so `A` is any linear monoidal category; linear functors are right exact, which is automatic between semisimple categories; composition is written in diagram order. -/
instance bicategory : Bicategory (SemisimpleModuleCat.{v, u} k A) where
  Hom M N := RightModuleFunctor k A M.carrier N.carrier
  id M := idHom M
  comp F G := compHom F G
  homCategory M N := RightModuleFunctor.category
  whiskerLeft F _ _ t := whiskerLeftHom F t
  whiskerRight t H := whiskerRightHom t H
  associator F G H := assocIso F G H
  leftUnitor F := leftUnitorIso F
  rightUnitor F := rightUnitorIso F

end SemisimpleModuleCat

end CategoryTheory
