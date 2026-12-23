import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-!
# The monoidal category `Aut(C)` of autoequivalences of a category

For a category `C`, an object of `AutoequivCat C` is a functor `C ⥤ C` that is an equivalence of
categories, and a morphism is a natural isomorphism of functors.
`AutoequivCat.monoidalCategory` makes `AutoequivCat C` a monoidal category under composition of
functors: `F ⊗ G` is the composite `F ∘ G` that applies `G` first, and the unit object is the
identity functor.
-/

universe v u

namespace CategoryTheory

/-- The type of autoequivalences of the category `C`: the functors `C ⥤ C` that are
equivalences of categories. These are the objects of `Aut(C)`. -/
def AutoequivCat (C : Type u) [Category.{v} C] : Type max u v :=
  { F : C ⥤ C // F.IsEquivalence }

namespace AutoequivCat

variable {C : Type u} [Category.{v} C]

/-- The autoequivalence given by an endofunctor that is an equivalence of categories. -/
abbrev mk (F : C ⥤ C) (h : F.IsEquivalence) : AutoequivCat C :=
  ⟨F, h⟩

/-- The endofunctor of `C` underlying an autoequivalence. -/
abbrev functor (F : AutoequivCat C) : C ⥤ C :=
  F.val

/-- The endofunctor underlying an autoequivalence is an equivalence of categories. -/
theorem isEquivalence (F : AutoequivCat C) : F.functor.IsEquivalence :=
  F.property

@[simp]
theorem functor_mk (F : C ⥤ C) (h : F.IsEquivalence) : (mk F h).functor = F :=
  rfl

/-- The composite of the endofunctors underlying two autoequivalences is an equivalence of
categories. -/
theorem isEquivalence_comp (F G : AutoequivCat C) : (G.functor ⋙ F.functor).IsEquivalence :=
  have := F.isEquivalence
  have := G.isEquivalence
  inferInstance

/-- The identity functor is an equivalence of categories. -/
theorem isEquivalence_id : (𝟭 C).IsEquivalence :=
  inferInstance

/-- The category of autoequivalences of `C`: a morphism `F ⟶ G` is a natural isomorphism from
the functor of `F` to the functor of `G`, the identity of `F` is the identity natural
transformation, and morphisms compose as natural transformations. -/
instance category : Category (AutoequivCat C) where
  Hom F G := F.functor ≅ G.functor
  id F := Iso.refl F.functor
  comp α β := α ≪≫ β

@[simp]
theorem id_hom (F : AutoequivCat C) : Iso.hom (𝟙 F) = 𝟙 F.functor :=
  rfl

@[simp]
theorem comp_hom {F G H : AutoequivCat C} (α : F ⟶ G) (β : G ⟶ H) :
    Iso.hom (α ≫ β) = Iso.hom α ≫ Iso.hom β :=
  rfl

/-- The monoidal category `Aut(C)` of autoequivalences of a category `C`. Its objects are the
functors `C ⥤ C` that are equivalences of categories, its morphisms `F ⟶ G` are the natural
isomorphisms from `F` to `G`, composed as natural transformations. The tensor product of `F` and
`G` is the composite functor `X ↦ F (G X)`, and the unit object is the identity functor. For
natural isomorphisms `α : F ⟶ F'` and `β : G ⟶ G'`, the component of `α ⊗ β` at `X` is the
composite `F (G X) ⟶ F' (G X) ⟶ F' (G' X)` of the component of `α` at `G X` and `F'` applied to
the component of `β` at `X`. The components of the associativity constraint
`(F ⊗ G) ⊗ H ⟶ F ⊗ (G ⊗ H)` and of the unit constraints `𝟙 ⊗ F ⟶ F` and `F ⊗ 𝟙 ⟶ F` are
identity morphisms of `C`.

Convention: `F ⊗ G` is `F ∘ G`, the functor that applies `G` first and then `F`.

See more: egno-tensor-categories p.52 -/
instance monoidalCategory : MonoidalCategory (AutoequivCat C) where
  tensorObj F G := mk (G.functor ⋙ F.functor) (isEquivalence_comp F G)
  whiskerLeft F _ _ β := Functor.isoWhiskerRight β F.functor
  whiskerRight α G := Functor.isoWhiskerLeft G.functor α
  tensorUnit := mk (𝟭 C) isEquivalence_id
  associator F G H := ⟨(Functor.associator H.functor G.functor F.functor).symm,
    Functor.associator H.functor G.functor F.functor, Iso.symm_self_id _, Iso.self_symm_id _⟩
  leftUnitor F := ⟨Functor.rightUnitor F.functor, (Functor.rightUnitor F.functor).symm,
    Iso.self_symm_id _, Iso.symm_self_id _⟩
  rightUnitor F := ⟨Functor.leftUnitor F.functor, (Functor.leftUnitor F.functor).symm,
    Iso.self_symm_id _, Iso.symm_self_id _⟩
  id_tensorHom_id F G := Iso.ext (by ext X; simp)
  whiskerLeft_id F G := Iso.ext (by ext X; simp)
  id_whiskerRight F G := Iso.ext (by ext X; simp)
  tensorHom_comp_tensorHom f g h k := Iso.ext (by ext X; simp)
  associator_naturality f g h := Iso.ext (by ext X; simp)
  leftUnitor_naturality f := Iso.ext (by ext X; simp)
  rightUnitor_naturality f := Iso.ext (by ext X; simp)
  pentagon F G H K := Iso.ext (by ext X; simp)
  triangle F G := Iso.ext (by ext X; simp)

end AutoequivCat

end CategoryTheory
