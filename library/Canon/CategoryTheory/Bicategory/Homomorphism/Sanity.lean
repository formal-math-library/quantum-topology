import Canon.CategoryTheory.Bicategory.Homomorphism
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Tests for homomorphisms of bicategories

For a homomorphism `F`, with the comparison 2-morphisms read in the direction
`F f ≫ F g ⟶ F (f ≫ g)` and `𝟙 (F a) ⟶ F (𝟙 a)`: `F` is a functor on 2-morphisms, the
comparison is natural in both 1-morphisms, and the associativity and the two unit conditions hold
in the form in which both sides are composites ending at the image of a composite. The identity,
composites, and the homomorphism of locally discrete bicategories that a functor of categories
gives are examples, with their comparison 2-morphisms computed. No homomorphism goes from the
bicategory with one object and only identities to the bicategory without objects.
-/

namespace CategoryTheory.Bicategory.Homomorphism

open Category Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- On the 1-morphisms between two objects a homomorphism is a functor: it keeps identity
2-morphisms and vertical composites. -/
theorem map₂_id_and_map₂_comp (F : Homomorphism A B) {a b : A} {f g h : a ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ h) : F.map₂ (𝟙 f) = 𝟙 (F.map f) ∧ F.map₂ (η ≫ θ) = F.map₂ η ≫ F.map₂ θ :=
  ⟨F.map₂_id f, F.map₂_comp η θ⟩

/-- The comparison `F f ≫ F g ⟶ F (f ≫ g)` is natural in `f`. -/
theorem mapComp_inv_naturality_left (F : Homomorphism A B) {a b c : A} {f f' : a ⟶ b}
    (η : f ⟶ f') (g : b ⟶ c) :
    F.map₂ η ▷ F.map g ≫ (F.mapComp f' g).inv = (F.mapComp f g).inv ≫ F.map₂ (η ▷ g) := by
  rw [F.map₂_whisker_right, Iso.inv_hom_id_assoc]

/-- The comparison `F f ≫ F g ⟶ F (f ≫ g)` is natural in `g`. -/
theorem mapComp_inv_naturality_right (F : Homomorphism A B) {a b c : A} (f : a ⟶ b)
    {g g' : b ⟶ c} (η : g ⟶ g') :
    F.map f ◁ F.map₂ η ≫ (F.mapComp f g').inv = (F.mapComp f g).inv ≫ F.map₂ (f ◁ η) := by
  rw [F.map₂_whisker_left, Iso.inv_hom_id_assoc]

/-- The associativity condition: for composable `f`, `g`, `h` the two 2-morphisms from
`F f ≫ (F g ≫ F h)` to `F ((f ≫ g) ≫ h)`, one through `F (f ≫ (g ≫ h))` and the image of the
associator, the other through the associator of `B`, are equal. -/
theorem whiskerLeft_mapComp_inv_comp (F : Homomorphism A B) {a b c d : A} (f : a ⟶ b)
    (g : b ⟶ c) (h : c ⟶ d) :
    F.map f ◁ (F.mapComp g h).inv ≫ (F.mapComp f (g ≫ h)).inv ≫ F.map₂ (α_ f g h).inv =
      (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫
        (F.mapComp (f ≫ g) h).inv := by
  have h1 : F.map₂ (α_ f g h).inv ≫ F.map₂ (α_ f g h).hom = 𝟙 _ := by
    rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
  rw [← cancel_mono (F.map₂ (α_ f g h).hom)]
  simp only [assoc, h1, comp_id]
  rw [F.map₂_associator]
  simp

/-- The unit condition for an identity 1-morphism composed before `f`: the comparison with
`𝟙 (F a) ⟶ F (𝟙 a)` followed by the image of the unitor of `A` is the unitor of `B`. -/
theorem mapId_inv_whiskerRight_comp (F : Homomorphism A B) {a b : A} (f : a ⟶ b) :
    (F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv ≫ F.map₂ (λ_ f).hom =
      (λ_ (F.map f)).hom := by
  rw [F.map₂_left_unitor]
  simp

/-- The unit condition for an identity 1-morphism composed after `f`. -/
theorem whiskerLeft_mapId_inv_comp (F : Homomorphism A B) {a b : A} (f : a ⟶ b) :
    F.map f ◁ (F.mapId b).inv ≫ (F.mapComp f (𝟙 b)).inv ≫ F.map₂ (ρ_ f).hom =
      (ρ_ (F.map f)).hom := by
  rw [F.map₂_right_unitor]
  simp

/-- The identity homomorphism of a bicategory. -/
def id (A : Type u₁) [Bicategory.{w₁, v₁} A] : Homomorphism A A :=
  Pseudofunctor.id A

/-- The identity homomorphism fixes objects, 1-morphisms and 2-morphisms, and its comparison
2-morphisms are identities. -/
theorem id_apply {a b c : A} (f f' : a ⟶ b) (g : b ⟶ c) (η : f ⟶ f') :
    (id A).obj a = a ∧ (id A).map f = f ∧ (id A).map₂ η = η ∧
      (id A).mapComp f g = Iso.refl (f ≫ g) ∧ (id A).mapId a = Iso.refl (𝟙 a) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The composite of two homomorphisms. -/
def comp (F : Homomorphism A B) (G : Homomorphism B C) : Homomorphism A C :=
  Pseudofunctor.comp F G

/-- The composite applies `F` and then `G`, and its comparison 2-morphism for `f` and `g` is the
image under `G` of that of `F` followed by that of `G`. -/
theorem comp_apply (F : Homomorphism A B) (G : Homomorphism B C) {a b c : A} (f : a ⟶ b)
    (g : b ⟶ c) :
    (comp F G).obj a = G.obj (F.obj a) ∧ (comp F G).map f = G.map (F.map f) ∧
      (comp F G).mapComp f g =
        G.map₂Iso (F.mapComp f g) ≪≫ G.mapComp (F.map f) (F.map g) :=
  ⟨rfl, rfl, rfl⟩

/-- A functor of categories gives a homomorphism of the locally discrete bicategories, in which
the only 2-morphisms are equalities of morphisms. -/
def ofFunctor {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D] (F : C ⥤ D) :
    Homomorphism (LocallyDiscrete C) (LocallyDiscrete D) :=
  F.toPseudofunctor

/-- The homomorphism of a functor acts on objects and on 1-morphisms as the functor does. -/
theorem ofFunctor_apply {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D] (F : C ⥤ D)
    {x y : C} (f : x ⟶ y) :
    (ofFunctor F).obj ⟨x⟩ = ⟨F.obj x⟩ ∧ (ofFunctor F).map f.toLoc = (F.map f).toLoc :=
  ⟨rfl, rfl⟩

/-- A homomorphism goes from its first bicategory to its second: there is none from the locally
discrete bicategory with one object to the one with no object. -/
theorem isEmpty_punit_pempty :
    IsEmpty (Homomorphism (LocallyDiscrete (Discrete PUnit.{1}))
      (LocallyDiscrete (Discrete PEmpty.{1}))) :=
  ⟨fun F => (F.obj ⟨⟨PUnit.unit⟩⟩).as.as.elim⟩

end CategoryTheory.Bicategory.Homomorphism
