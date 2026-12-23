import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.CategoryTheory.Monoidal.Fusion.GroupAction


noncomputable section

universe w w' v u

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

namespace MonoidalCategory

namespace TensorAutoequivalence

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

def isBraided : ObjectProperty (TensorAutoequivalence k C) := fun F =>
  ∀ X Y : C, μ F.toFunctor X Y ≫ F.toFunctor.map (β_ X Y).hom =
    (β_ (F.toFunctor.obj X) (F.toFunctor.obj Y)).hom ≫ μ F.toFunctor Y X

instance isBraided_isMonoidal : (isBraided k C).IsMonoidal where
  prop_unit X Y := by
    change μ (𝟭 C) X Y ≫ (𝟭 C).map (β_ X Y).hom = (β_ X Y).hom ≫ μ (𝟭 C) Y X
    simp only [Functor.id_obj, id_μ, Functor.id_map, Category.id_comp, Category.comp_id]
  prop_tensor F G hF hG X Y := by
    change μ (G.toFunctor ⋙ F.toFunctor) X Y ≫ F.toFunctor.map (G.toFunctor.map (β_ X Y).hom) =
      (β_ _ _).hom ≫ μ (G.toFunctor ⋙ F.toFunctor) Y X
    rw [comp_μ, comp_μ, Category.assoc, ← Functor.map_comp, hG, Functor.map_comp,
      ← Category.assoc, hF, Category.assoc]
    rfl

abbrev BraidedTensorAutoequivalence : Type _ := (isBraided k C).FullSubcategory

end TensorAutoequivalence







end MonoidalCategory

namespace CategoryAction

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C]

/-- The functor `T_g : C ⥤ C` by which the element `g` acts, for an action `T` of the group `G`
on the category `C`. -/
abbrev act (T : CategoryAction G C) (g : G) : C ⥤ C :=
  MonoidalOpposite.unmop (T.functor.obj ⟨g⟩).of.obj

/-- The isomorphism `γ_{g,h}` from "first `T_h`, then `T_g`" to `T_{gh}`, for an action `T` of
`G` on `C`: the tensor structure of the monoidal functor `T`. -/
def mulIso (T : CategoryAction G C) (g h : G) : T.act h ⋙ T.act g ≅ T.act (g * h) :=
  (unmopFunctor (C ⥤ C)).mapIso
    ((ObjectProperty.ι _).mapIso (Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨h⟩).hom.iso)

/-- A `G`-equivariant object for an action `T` of a group `G` on a category `C`: an object `X`
of `C` with an isomorphism `u_g : T_g X ≅ X` for each `g`, such that
`u_{gh} ∘ γ_{g,h}(X) = u_g ∘ T_g(u_h)` as morphisms from `T_g (T_h X)` to `X`, where
`γ_{g,h}` is `CategoryAction.mulIso`.
See more: dgno-braided-fusion-i p.34
See more: egno-tensor-categories p.52
Convention: `G` is any group and `C` any category: the group need not be finite and no linear structure on `C` is used; `γ_{g,h}` goes from "first `T_h`, then `T_g`" to `T_{gh}`. -/
structure EquivariantObject (T : CategoryAction G C) where
  /-- The underlying object `X` of `C`. -/
  obj : C
  /-- The isomorphism `u_g : T_g X ≅ X`. -/
  iso (g : G) : (T.act g).obj obj ≅ obj
  /-- The isomorphisms `u_g` are compatible with the multiplication of `G`. -/
  iso_mul (g h : G) :
    (T.mulIso g h).hom.app obj ≫ (iso (g * h)).hom = (T.act g).map (iso h).hom ≫ (iso g).hom

/-- A morphism of `G`-equivariant objects from `(X, u)` to `(Y, v)`: a morphism `f : X ⟶ Y` of
`C` such that `f ∘ u_g = v_g ∘ T_g(f)` for every `g`.
See more: dgno-braided-fusion-i p.34
See more: egno-tensor-categories p.52 -/
@[ext]
structure EquivariantObject.Hom {T : CategoryAction G C} (X Y : T.EquivariantObject) where
  /-- The underlying morphism `f : X ⟶ Y` of `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- The morphism `f` commutes with the isomorphisms `u_g` and `v_g`. -/
  comm (g : G) : (T.act g).map hom ≫ (Y.iso g).hom = (X.iso g).hom ≫ hom

/-- The equivariantization `C^G` of a category `C` with an action `T` of a group `G`: its
objects are the `G`-equivariant objects and its morphisms are the morphisms of equivariant
objects, with the identities and the composition of `C`. -/
abbrev Equivariantization (T : CategoryAction G C) : Type _ := T.EquivariantObject

instance Equivariantization.category (T : CategoryAction G C) :
    Category T.Equivariantization where
  Hom := EquivariantObject.Hom
  id X := ⟨𝟙 X.obj, fun g => by simp only [Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f f' := ⟨f.hom ≫ f'.hom, fun g => by
    simp only [Functor.map_comp, Category.assoc, f'.comm] <;>
      simp only [← Category.assoc, f.comm]⟩

@[ext] lemma Equivariantization.hom_ext {T : CategoryAction G C} {X Y : T.Equivariantization}
    {f f' : X ⟶ Y} (h : f.hom = f'.hom) : f = f' := EquivariantObject.Hom.ext h

@[simp] lemma Equivariantization.id_hom {T : CategoryAction G C} (X : T.Equivariantization) :
    EquivariantObject.Hom.hom (𝟙 X) = 𝟙 X.obj := rfl

@[simp] lemma Equivariantization.comp_hom {T : CategoryAction G C}
    {X Y Z : T.Equivariantization} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    EquivariantObject.Hom.hom (f ≫ f') = f.hom ≫ f'.hom := rfl

section Linear

variable {T : CategoryAction G C} [Preadditive C] [∀ g, (T.act g).Additive]
  {X Y : T.Equivariantization}

instance : Zero (X ⟶ Y) where
  zero := ⟨0, fun g => by simp only [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]⟩

instance : Add (X ⟶ Y) where
  add f f' := ⟨f.hom + f'.hom, fun g => by
    simp only [Functor.map_add, Preadditive.add_comp, f.comm, f'.comm, Preadditive.comp_add]⟩

instance : Neg (X ⟶ Y) where
  neg f := ⟨-f.hom, fun g => by
    simp only [Functor.map_neg, Preadditive.neg_comp, f.comm, Preadditive.comp_neg]⟩

instance : Sub (X ⟶ Y) where
  sub f f' := ⟨f.hom - f'.hom, fun g => by
    simp only [Functor.map_sub, Preadditive.sub_comp, f.comm, f'.comm, Preadditive.comp_sub]⟩

instance : SMul ℕ (X ⟶ Y) where
  smul n f := ⟨n • f.hom, fun g => by
    simp only [Functor.map_nsmul, Preadditive.nsmul_comp, f.comm, Preadditive.comp_nsmul]⟩

instance : SMul ℤ (X ⟶ Y) where
  smul n f := ⟨n • f.hom, fun g => by
    simp only [Functor.map_zsmul, Preadditive.zsmul_comp, f.comm, Preadditive.comp_zsmul]⟩

variable (T) in
instance Equivariantization.preadditive : Preadditive T.Equivariantization where
  homGroup X Y := Function.Injective.addCommGroup (M₂ := X.obj ⟶ Y.obj)
    EquivariantObject.Hom.hom (fun _ _ h => Equivariantization.hom_ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := Equivariantization.hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Equivariantization.hom_ext (Preadditive.comp_add _ _ _ _ _ _)

variable {k : Type w} [Semiring k] [Linear k C] [∀ g, (T.act g).Linear k]

instance : SMul k (X ⟶ Y) where
  smul r f := ⟨r • f.hom, fun g => by
    simp only [Functor.map_smul, Linear.smul_comp, f.comm, Linear.comp_smul]⟩

variable (k T) in
instance Equivariantization.linear : Linear k T.Equivariantization where
  homModule _ _ := Function.Injective.module k
    { toFun := EquivariantObject.Hom.hom, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => Equivariantization.hom_ext h) (fun _ _ => rfl)
  smul_comp _ _ _ r _ _ := Equivariantization.hom_ext (Linear.smul_comp _ _ _ r _ _)
  comp_smul _ _ _ _ r _ := Equivariantization.hom_ext (Linear.comp_smul _ _ _ _ r _)

end Linear

end CategoryAction

end CategoryTheory
