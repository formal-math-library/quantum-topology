import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor

/-!
# The Drinfeld centre along a tensor equivalence

A monoidal equivalence `C ≌ D` induces a braided monoidal equivalence between the Drinfeld
centres.  An object `Z` of `C` with a half-braiding goes to its image, with the half-braiding
whose value at the image of an object `X` of `C` is the image of the half-braiding of `Z` at
`X`, conjugated by the tensorator (`TensorCat.CenterTransport.centerFunctor`,
`pushIso_functor_obj`); its value at an arbitrary object of `D` is found through the counit of
the equivalence.  The functor is monoidal and braided, fully faithful, and essentially
surjective: an object of the centre of `D` is the image of its pull-back along the inverse
functor (`pushPullIso`).

For linear categories and inherited linear structures of the centres the induced functor is
linear, so tensor equivalent categories have braided equivalent centres
(`TensorCat.DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent`).
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂

noncomputable section

namespace TensorCat

namespace CenterTransport

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (e : C ≌ D)

/-- The counit of an equivalence at an object, as an isomorphism from the image of the
image of the object. -/
def counitApp (Y : D) : e.functor.obj (e.inverse.obj Y) ≅ Y :=
  e.counitIso.app Y

/-- The unit of an equivalence at an object, as an isomorphism to the image of the image of
the object. -/
def unitApp (X : C) : X ≅ e.inverse.obj (e.functor.obj X) :=
  e.unitIso.app X

/-- The counit is natural. -/
@[reassoc]
theorem counitApp_hom_naturality {Y Y' : D} (f : Y ⟶ Y') :
    e.functor.map (e.inverse.map f) ≫ (counitApp e Y').hom = (counitApp e Y).hom ≫ f :=
  e.counit.naturality f

/-- The inverse of the counit is natural. -/
@[reassoc]
theorem counitApp_inv_naturality {Y Y' : D} (f : Y ⟶ Y') :
    f ≫ (counitApp e Y').inv = (counitApp e Y).inv ≫ e.functor.map (e.inverse.map f) :=
  e.counitInv.naturality f

/-- A triangle identity: the counit at the image of an object is the image of the inverse
of the unit. -/
theorem counitApp_hom_functor (X : C) :
    (counitApp e (e.functor.obj X)).hom = e.functor.map (unitApp e X).inv :=
  e.counit_app_functor X

/-- A triangle identity: the inverse of the counit at the image of an object is the image
of the unit. -/
theorem counitApp_inv_functor (X : C) :
    (counitApp e (e.functor.obj X)).inv = e.functor.map (unitApp e X).hom :=
  e.counitInv_app_functor X

end Equivalence

section Hexagon

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {X : D}
  (b : ∀ U, X ⊗ U ≅ U ⊗ X)
  (hnat : ∀ {U U' : D} (f : U ⟶ U'), X ◁ f ≫ (b U').hom = (b U).hom ≫ f ▷ X)

include hnat in
/-- The hexagon condition of a natural family of isomorphisms `X ⊗ U ≅ U ⊗ X` passes along
an isomorphism of the first of the two objects at which it is taken. -/
theorem hexagon_of_iso_left {V U W : D} (f : V ⟶ U) [IsIso f]
    (h : (b (V ⊗ W)).hom = (α_ X V W).inv ≫ (b V).hom ▷ W ≫ (α_ V X W).hom ≫
      V ◁ (b W).hom ≫ (α_ V W X).inv) :
    (b (U ⊗ W)).hom = (α_ X U W).inv ≫ (b U).hom ▷ W ≫ (α_ U X W).hom ≫
      U ◁ (b W).hom ≫ (α_ U W X).inv := by
  rw [← cancel_epi (X ◁ (f ▷ W)), hnat, h]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hnat,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

include hnat in
/-- The hexagon condition of a natural family of isomorphisms `X ⊗ U ≅ U ⊗ X` passes along
an isomorphism of the second of the two objects at which it is taken. -/
theorem hexagon_of_iso_right {V U W : D} (f : V ⟶ U) [IsIso f]
    (h : (b (W ⊗ V)).hom = (α_ X W V).inv ≫ (b W).hom ▷ V ≫ (α_ W X V).hom ≫
      W ◁ (b V).hom ≫ (α_ W V X).inv) :
    (b (W ⊗ U)).hom = (α_ X W U).inv ≫ (b W).hom ▷ U ≫ (α_ W X U).hom ≫
      W ◁ (b U).hom ≫ (α_ W U X).inv := by
  rw [← cancel_epi (X ◁ (W ◁ f)), hnat, h]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hnat,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]

end Hexagon

section HalfBraiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The half-braiding of the unit object, that of the unit of the centre. -/
def unitHalfBraiding (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    HalfBraiding (𝟙_ C) :=
  (Center.tensorUnit (C := C)).2

/-- The half-braiding of the unit object is made of the unitors. -/
theorem unitHalfBraiding_β (U : C) : (unitHalfBraiding C).β U = λ_ U ≪≫ (ρ_ U).symm := rfl

/-- The half-braiding of a tensor product of two objects with half-braidings, that of their
tensor product in the centre. -/
def tensorHalfBraiding {X Y : C} (a : HalfBraiding X) (b : HalfBraiding Y) :
    HalfBraiding (X ⊗ Y) :=
  (Center.tensorObj ⟨X, a⟩ ⟨Y, b⟩).2

/-- The half-braiding of a tensor product is the half-braiding of the second factor followed
by that of the first. -/
theorem tensorHalfBraiding_β {X Y : C} (a : HalfBraiding X) (b : HalfBraiding Y) (U : C) :
    (tensorHalfBraiding a b).β U = α_ _ _ _ ≪≫ whiskerLeftIso X (b.β U) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (a.β U) Y ≪≫ α_ _ _ _ := rfl

end HalfBraiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (e : C ≌ D) [e.functor.Monoidal]

/-- The half-braiding of an object `Z` of `C` pushed along a monoidal equivalence `C ≌ D`, at
an object `Y` of `D`: the image of the half-braiding of `Z` at the image of `Y` under the
inverse functor, conjugated by the tensorator and the counit. -/
def pushIso {Z : C} (b : HalfBraiding Z) (Y : D) :
    e.functor.obj Z ⊗ Y ≅ Y ⊗ e.functor.obj Z :=
  whiskerLeftIso (e.functor.obj Z) (counitApp e Y).symm ≪≫
    Functor.Monoidal.μIso e.functor Z (e.inverse.obj Y) ≪≫
    e.functor.mapIso (b.β (e.inverse.obj Y)) ≪≫
    (Functor.Monoidal.μIso e.functor (e.inverse.obj Y) Z).symm ≪≫
    whiskerRightIso (counitApp e Y) (e.functor.obj Z)

/-- The pushed half-braiding as a composite of five morphisms. -/
theorem pushIso_hom {Z : C} (b : HalfBraiding Z) (Y : D) :
    (pushIso e b Y).hom = e.functor.obj Z ◁ (counitApp e Y).inv ≫
      μ e.functor Z (e.inverse.obj Y) ≫ e.functor.map (b.β (e.inverse.obj Y)).hom ≫
      δ e.functor (e.inverse.obj Y) Z ≫ (counitApp e Y).hom ▷ e.functor.obj Z := rfl

/-- The pushed half-braiding is natural. -/
theorem pushIso_naturality {Z : C} (b : HalfBraiding Z) {Y Y' : D} (f : Y ⟶ Y') :
    e.functor.obj Z ◁ f ≫ (pushIso e b Y').hom =
      (pushIso e b Y).hom ≫ f ▷ e.functor.obj Z := by
  simp only [pushIso_hom, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, counitApp_inv_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.map_comp_assoc, b.naturality, Functor.map_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    counitApp_hom_naturality]

/-- **The pushed half-braiding at the image of an object** is the image of the half-braiding
at that object, conjugated by the tensorator. -/
theorem pushIso_functor_obj {Z : C} (b : HalfBraiding Z) (X : C) :
    (pushIso e b (e.functor.obj X)).hom =
      μ e.functor Z X ≫ e.functor.map (b.β X).hom ≫ δ e.functor X Z := by
  rw [pushIso_hom, counitApp_inv_functor, counitApp_hom_functor,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc, b.naturality,
    Functor.map_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
    ← comp_whiskerRight, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id]

/-- The hexagon condition of the pushed half-braiding at the images of two objects. -/
theorem pushIso_monoidal_functor_obj {Z : C} (b : HalfBraiding Z) (X X' : C) :
    (pushIso e b (e.functor.obj X ⊗ e.functor.obj X')).hom =
      (α_ (e.functor.obj Z) (e.functor.obj X) (e.functor.obj X')).inv ≫
        (pushIso e b (e.functor.obj X)).hom ▷ e.functor.obj X' ≫
        (α_ (e.functor.obj X) (e.functor.obj Z) (e.functor.obj X')).hom ≫
        e.functor.obj X ◁ (pushIso e b (e.functor.obj X')).hom ≫
        (α_ (e.functor.obj X) (e.functor.obj X') (e.functor.obj Z)).inv := by
  have h := pushIso_naturality e b (μ e.functor X X')
  rw [← cancel_mono (μ e.functor X X' ▷ e.functor.obj Z), ← h]
  simp only [pushIso_functor_obj, b.monoidal, Functor.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.comp_id]

/-- The hexagon condition of the pushed half-braiding. -/
theorem pushIso_monoidal {Z : C} (b : HalfBraiding Z) (Y Y' : D) :
    (pushIso e b (Y ⊗ Y')).hom =
      (α_ (e.functor.obj Z) Y Y').inv ≫ (pushIso e b Y).hom ▷ Y' ≫
        (α_ Y (e.functor.obj Z) Y').hom ≫ Y ◁ (pushIso e b Y').hom ≫
        (α_ Y Y' (e.functor.obj Z)).inv :=
  hexagon_of_iso_right (pushIso e b) (pushIso_naturality e b) (counitApp e Y').hom
    (hexagon_of_iso_left (pushIso e b) (pushIso_naturality e b) (counitApp e Y).hom
      (pushIso_monoidal_functor_obj e b (e.inverse.obj Y) (e.inverse.obj Y')))

/-- The half-braiding of the image of an object `Z` that a monoidal equivalence `C ≌ D`
makes of a half-braiding of `Z`. -/
def pushHalfBraiding {Z : C} (b : HalfBraiding Z) : HalfBraiding (e.functor.obj Z) where
  β := pushIso e b
  monoidal := pushIso_monoidal e b
  naturality := pushIso_naturality e b

/-- The components of the pushed half-braiding. -/
theorem pushHalfBraiding_β {Z : C} (b : HalfBraiding Z) (Y : D) :
    (pushHalfBraiding e b).β Y = pushIso e b Y := rfl

omit [MonoidalCategory C] [e.functor.Monoidal] in
/-- A morphism between two objects of `D` with half-braidings commutes with the
half-braidings as soon as it does so at the objects in the image of an equivalence
`C ≌ D`. -/
theorem comm_of_functor_obj {A B : D} (a : HalfBraiding A) (b : HalfBraiding B) (g : A ⟶ B)
    (h : ∀ V : C, g ▷ e.functor.obj V ≫ (b.β (e.functor.obj V)).hom =
      (a.β (e.functor.obj V)).hom ≫ e.functor.obj V ◁ g) (U : D) :
    g ▷ U ≫ (b.β U).hom = (a.β U).hom ≫ U ◁ g := by
  rw [← cancel_epi (A ◁ (counitApp e U).hom), whisker_exchange_assoc, b.naturality,
    reassoc_of% (h (e.inverse.obj U)), a.naturality_assoc, whisker_exchange]

/-- The image of a morphism that commutes with two half-braidings commutes with the pushed
half-braidings, at the images of the objects of `C`. -/
theorem pushIso_comm {Z W : C} (b : HalfBraiding Z) (c : HalfBraiding W) (f : Z ⟶ W)
    (hf : ∀ U, f ▷ U ≫ (c.β U).hom = (b.β U).hom ≫ U ◁ f) (V : C) :
    e.functor.map f ▷ e.functor.obj V ≫ (pushIso e c (e.functor.obj V)).hom =
      (pushIso e b (e.functor.obj V)).hom ≫ e.functor.obj V ◁ e.functor.map f := by
  rw [pushIso_functor_obj, pushIso_functor_obj, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.map_comp_assoc, hf, Functor.map_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural_right]
  simp only [Category.assoc]

/-- The unit morphism of the functor commutes with the half-braiding of the unit of `D` and
the pushed half-braiding of the unit of `C`. -/
theorem pushIso_unit_comm (V : C) :
    ε e.functor ▷ e.functor.obj V ≫ (pushIso e (unitHalfBraiding C) (e.functor.obj V)).hom =
      ((unitHalfBraiding D).β (e.functor.obj V)).hom ≫ e.functor.obj V ◁ ε e.functor := by
  simp only [pushIso_functor_obj, unitHalfBraiding_β, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp, Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.Monoidal.whiskerRight_ε_η_assoc]

/-- The tensorator of the functor commutes with the tensor product of two pushed
half-braidings and the pushed half-braiding of the tensor product. -/
theorem pushIso_tensor_comm {X Y : C} (a : HalfBraiding X) (b : HalfBraiding Y) (V : C) :
    μ e.functor X Y ▷ e.functor.obj V ≫
        (pushIso e (tensorHalfBraiding a b) (e.functor.obj V)).hom =
      ((tensorHalfBraiding (pushHalfBraiding e a) (pushHalfBraiding e b)).β
        (e.functor.obj V)).hom ≫ e.functor.obj V ◁ μ e.functor X Y := by
  simp only [pushIso_functor_obj, tensorHalfBraiding_β, pushHalfBraiding_β, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Functor.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.comp_id]

/-- The object of the centre of `D` that a monoidal equivalence `C ≌ D` makes of an object of
the centre of `C`. -/
def pushObj (Z : Center C) : Center D :=
  ⟨e.functor.obj Z.1, pushHalfBraiding e Z.2⟩

/-- The morphism of the centre of `D` that a monoidal equivalence `C ≌ D` makes of a
morphism of the centre of `C`: the image of the underlying morphism. -/
def pushHom {Z W : Center C} (f : Z ⟶ W) : pushObj e Z ⟶ pushObj e W :=
  ⟨e.functor.map f.f, comm_of_functor_obj e (pushObj e Z).2 (pushObj e W).2 _
    (pushIso_comm e Z.2 W.2 f.f f.comm)⟩

/-- The functor between the Drinfeld centres that a monoidal equivalence induces. -/
def centerFunctor : Center C ⥤ Center D where
  obj := pushObj e
  map f := pushHom e f
  map_id _ := Center.ext _ _ (e.functor.map_id _)
  map_comp _ _ := Center.ext _ _ (e.functor.map_comp _ _)

/-- The underlying object of the image of an object of the centre. -/
theorem centerFunctor_obj_fst (Z : Center C) :
    ((centerFunctor e).obj Z).1 = e.functor.obj Z.1 := rfl

/-- The half-braiding of the image of an object of the centre. -/
theorem centerFunctor_obj_β (Z : Center C) (Y : D) :
    ((centerFunctor e).obj Z).2.β Y = pushIso e Z.2 Y := rfl

/-- The underlying morphism of the image of a morphism of the centre. -/
theorem centerFunctor_map_f {Z W : Center C} (f : Z ⟶ W) :
    ((centerFunctor e).map f).f = e.functor.map f.f := rfl

/-- The unit isomorphism of the functor between the centres, over that of the
equivalence. -/
def centerFunctorεIso : 𝟙_ (Center D) ≅ (centerFunctor e).obj (𝟙_ (Center C)) :=
  letI f : 𝟙_ (Center D) ⟶ (centerFunctor e).obj (𝟙_ (Center C)) :=
    ⟨ε e.functor, comm_of_functor_obj e (unitHalfBraiding D)
      (pushHalfBraiding e (unitHalfBraiding C)) (ε e.functor) (pushIso_unit_comm e)⟩
  haveI : IsIso f.f := inferInstanceAs (IsIso (ε e.functor))
  Center.isoMk f

/-- The tensorator of the functor between the centres, over that of the equivalence. -/
def centerFunctorμIso (X Y : Center C) :
    (centerFunctor e).obj X ⊗ (centerFunctor e).obj Y ≅ (centerFunctor e).obj (X ⊗ Y) :=
  letI f : (centerFunctor e).obj X ⊗ (centerFunctor e).obj Y ⟶ (centerFunctor e).obj (X ⊗ Y) :=
    ⟨μ e.functor X.1 Y.1, comm_of_functor_obj e
      (tensorHalfBraiding (pushHalfBraiding e X.2) (pushHalfBraiding e Y.2))
      (pushHalfBraiding e (tensorHalfBraiding X.2 Y.2)) (μ e.functor X.1 Y.1)
      (pushIso_tensor_comm e X.2 Y.2)⟩
  haveI : IsIso f.f := inferInstanceAs (IsIso (μ e.functor X.1 Y.1))
  Center.isoMk f

/-- The functor between the centres is monoidal, with the unit morphism and the tensorator
of the equivalence. -/
instance centerFunctorMonoidal : (centerFunctor e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := centerFunctorεIso e
      μIso := centerFunctorμIso e
      μIso_hom_natural_left := fun f X' =>
        Center.ext _ _ (Functor.LaxMonoidal.μ_natural_left e.functor f.f X'.1)
      μIso_hom_natural_right := fun X' f =>
        Center.ext _ _ (Functor.LaxMonoidal.μ_natural_right e.functor X'.1 f.f)
      associativity := fun X Y Z =>
        Center.ext _ _ (Functor.LaxMonoidal.associativity e.functor X.1 Y.1 Z.1)
      left_unitality := fun X =>
        Center.ext _ _ (Functor.LaxMonoidal.left_unitality e.functor X.1)
      right_unitality := fun X =>
        Center.ext _ _ (Functor.LaxMonoidal.right_unitality e.functor X.1) }

/-- The tensorator of the functor between the centres lies over that of the equivalence. -/
theorem centerFunctor_μ_f (X Y : Center C) :
    (μ (centerFunctor e) X Y).f = μ e.functor X.1 Y.1 := rfl

/-- The unit morphism of the functor between the centres lies over that of the
equivalence. -/
theorem centerFunctor_ε_f : (ε (centerFunctor e)).f = ε e.functor := rfl

/-- The functor between the centres is braided. -/
instance centerFunctorBraided : (centerFunctor e).Braided where
  braided X Y := Center.ext _ _ (by
    change μ e.functor X.1 Y.1 ≫ e.functor.map (X.2.β Y.1).hom =
      (pushIso e X.2 (e.functor.obj Y.1)).hom ≫ μ e.functor Y.1 X.1
    rw [pushIso_functor_obj, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ,
      Category.comp_id])

/-- The functor between the centres is faithful. -/
instance centerFunctor_faithful : (centerFunctor e).Faithful where
  map_injective h := Center.ext _ _ (e.functor.map_injective (congrArg Center.Hom.f h))

/-- A morphism of `C` whose image commutes with two pushed half-braidings, at the images of
the objects of `C`, commutes with the half-braidings. -/
theorem preimage_comm {Z W : C} (b : HalfBraiding Z) (c : HalfBraiding W) (f : Z ⟶ W)
    (g : e.functor.obj Z ⟶ e.functor.obj W) (hfg : e.functor.map f = g)
    (hg : ∀ V : C, g ▷ e.functor.obj V ≫ (pushIso e c (e.functor.obj V)).hom =
      (pushIso e b (e.functor.obj V)).hom ≫ e.functor.obj V ◁ g) (V : C) :
    f ▷ V ≫ (c.β V).hom = (b.β V).hom ≫ V ◁ f := by
  subst hfg
  apply e.functor.map_injective
  have h := hg V
  rw [pushIso_functor_obj, pushIso_functor_obj, Category.assoc, Category.assoc] at h
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft]
  simp only [Category.assoc]
  rw [← cancel_epi (μ e.functor Z V), ← cancel_mono (δ e.functor V W)]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  exact h

/-- The functor between the centres is full. -/
instance centerFunctor_full : (centerFunctor e).Full where
  map_surjective {Z W} g :=
    ⟨⟨e.functor.preimage g.f, preimage_comm e Z.2 W.2 _ g.f (e.functor.map_preimage g.f)
        fun V => g.comm (e.functor.obj V)⟩,
      Center.ext _ _ (e.functor.map_preimage g.f)⟩

section EssSurj

variable [e.inverse.Monoidal] [e.IsMonoidal]

/-- The counit of a monoidal equivalence at a tensor product. -/
theorem counitApp_hom_tensor (X Y : D) :
    e.functor.map (μ e.inverse X Y) ≫ (counitApp e (X ⊗ Y)).hom =
      δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫
        ((counitApp e X).hom ⊗ₘ (counitApp e Y).hom) :=
  e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y

/-- The inverse of the counit of a monoidal equivalence at a tensor product. -/
theorem counitApp_inv_tensor (X Y : D) :
    (counitApp e (X ⊗ Y)).inv ≫ e.functor.map (δ e.inverse X Y) =
      ((counitApp e X).inv ⊗ₘ (counitApp e Y).inv) ≫
        μ e.functor (e.inverse.obj X) (e.inverse.obj Y) := by
  rw [Iso.inv_comp_eq, ← cancel_epi (e.functor.map (μ e.inverse X Y)),
    Functor.Monoidal.map_μ_δ, reassoc_of% (counitApp_hom_tensor e X Y)]
  simp

/-- The half-braiding of the image under the inverse functor of an object `W` of `D` that a
monoidal equivalence `C ≌ D` makes of a half-braiding of `W`: the half-braiding pushed along
the inverse equivalence. -/
def pullHalfBraiding {W : D} (c : HalfBraiding W) : HalfBraiding (e.inverse.obj W) :=
  pushHalfBraiding e.symm c

omit [e.functor.Monoidal] [e.IsMonoidal] in
/-- The pulled-back half-braiding as a composite of five morphisms. -/
theorem pullHalfBraiding_β_hom {W : D} (c : HalfBraiding W) (V : C) :
    ((pullHalfBraiding e c).β V).hom = e.inverse.obj W ◁ (unitApp e V).hom ≫
      μ e.inverse W (e.functor.obj V) ≫ e.inverse.map (c.β (e.functor.obj V)).hom ≫
      δ e.inverse (e.functor.obj V) W ≫ (unitApp e V).inv ▷ e.inverse.obj W := rfl

/-- The counit commutes with a half-braiding and the half-braiding pulled back and pushed,
at the images of the objects of `C`. -/
theorem counitApp_comm {W : D} (c : HalfBraiding W) (V : C) :
    (counitApp e W).hom ▷ e.functor.obj V ≫ (c.β (e.functor.obj V)).hom =
      (pushIso e (pullHalfBraiding e c) (e.functor.obj V)).hom ≫
        e.functor.obj V ◁ (counitApp e W).hom := by
  rw [pushIso_functor_obj, pullHalfBraiding_β_hom]
  simp only [Functor.map_comp, Category.assoc]
  have h1 : e.functor.map (e.inverse.map (c.β (e.functor.obj V)).hom) =
      (counitApp e (W ⊗ e.functor.obj V)).hom ≫ (c.β (e.functor.obj V)).hom ≫
        (counitApp e (e.functor.obj V ⊗ W)).inv := by
    rw [← counitApp_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, h1]
  simp only [Category.assoc]
  rw [reassoc_of% (counitApp_hom_tensor e W (e.functor.obj V)), Functor.Monoidal.μ_δ_assoc,
    reassoc_of% (counitApp_inv_tensor e (e.functor.obj V) W),
    ← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc,
    counitApp_hom_functor, counitApp_inv_functor, tensorHom_def, tensorHom_def']
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc W,
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The counit of the equivalence as an isomorphism of the centre of `D`: the image of the
pull-back of an object of the centre along the inverse functor is the object. -/
def pushPullIso (W : Center D) :
    (centerFunctor e).obj ⟨e.inverse.obj W.1, pullHalfBraiding e W.2⟩ ≅ W :=
  letI f : (centerFunctor e).obj ⟨e.inverse.obj W.1, pullHalfBraiding e W.2⟩ ⟶ W :=
    ⟨(counitApp e W.1).hom, comm_of_functor_obj e
      (pushHalfBraiding e (pullHalfBraiding e W.2)) W.2 _ (counitApp_comm e W.2)⟩
  haveI : IsIso f.f := inferInstanceAs (IsIso (counitApp e W.1).hom)
  Center.isoMk f

/-- The functor between the centres is essentially surjective. -/
instance centerFunctor_essSurj : (centerFunctor e).EssSurj where
  mem_essImage W := ⟨⟨e.inverse.obj W.1, pullHalfBraiding e W.2⟩, ⟨pushPullIso e W⟩⟩

/-- The functor between the centres is an equivalence of categories. -/
instance centerFunctor_isEquivalence : (centerFunctor e).IsEquivalence := { }

end EssSurj

end CenterTransport

namespace DrinfeldCenter

open CenterTransport

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)]
  [Preadditive (DrinfeldCenter D)] [Linear k (DrinfeldCenter D)]

/-- Tensor equivalent linear monoidal categories have braided equivalent Drinfeld centres,
for any additive and linear structures of the centres that are inherited from the
categories: a monoidal equivalence induces a braided monoidal equivalence of the centres,
which on morphisms is the given functor. -/
theorem isBraidedEquivalent_of_isTensorEquivalent (hC : IsInherited k C)
    (hD : IsInherited k D) (h : IsTensorEquivalent k C D) :
    IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) := by
  obtain ⟨e, hM, hA, hL⟩ := (isTensorEquivalent_iff k C D).1 h
  let _ := hM
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  let F : DrinfeldCenter C ⥤ DrinfeldCenter D := centerFunctor e
  let _ : F.Braided := centerFunctorBraided e
  have : F.IsEquivalence := centerFunctor_isEquivalence e
  have hF : ∀ {X Y : DrinfeldCenter C} (f : X ⟶ Y),
      (forget D).map (F.map f) = e.functor.map ((forget C).map f) := fun _ => rfl
  have : F.Additive :=
    ⟨fun {X Y f g} => (forget D).map_injective (by
      rw [hF, hC.1, e.functor.map_add, hD.1, hF, hF]
      rfl)⟩
  have : F.Linear k :=
    ⟨fun {X Y} f r => (forget D).map_injective (by
      rw [hF, hC.2, e.functor.map_smul, hD.2, hF]
      rfl)⟩
  exact ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩

end DrinfeldCenter

end TensorCat
