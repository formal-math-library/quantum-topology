import Canon.Lemmas.Bicategory.HomFrom
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# The Yoneda equivalence for pseudofunctors to categories

Let `R` be a pseudofunctor from a bicategory `B` to the 2-category of categories and `a` an
object of `B`. The strong transformations from the representable 2-functor `homFrom a` to `R`,
with modifications as morphisms, form a category, and

* `homFromTransFunctor R a` is the functor from the category `R a` to it that takes an object
  `M` to the strong transformation `homFromTrans R M` with components `f ↦ R f M`;
* it is faithful, full and essentially surjective: a modification between the transformations
  of two objects is the image of its value at the identity 1-morphism
  (`homFromTrans_as_app_app`), and every strong transformation `σ` is isomorphic to the
  transformation of its value at the identity 1-morphism (`homFromTransIso`);
* `homFromEquivalence R a` is the resulting equivalence of categories.
-/

universe w v u

namespace CategoryTheory.Bicategory

open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] (R : Pseudofunctor B Cat.{w, v}) {a : B}

/-- A morphism `m : M ⟶ M'` of the category `R a` gives a natural transformation between the
functors `f ↦ R f M` and `f ↦ R f M'`, with components the images of `m` under the functors
`R f`. -/
def homFromEvalMap {M M' : R.obj a} (m : M ⟶ M') (b : B) :
    homFromEval R M b ⟶ homFromEval R M' b where
  app f := (R.map f).toFunctor.map m
  naturality _ _ x := ((R.map₂ x).toNatTrans.naturality m).symm

/-- A morphism `m : M ⟶ M'` of the category `R a` gives a modification between the strong
transformations of `M` and of `M'`. -/
def homFromTransMap {M M' : R.obj a} (m : M ⟶ M') : homFromTrans R M ⟶ homFromTrans R M' where
  as :=
    { app := fun b => NatTrans.toCatHom₂ (homFromEvalMap R m b)
      naturality := fun {b c} g => by
        ext f
        show (R.map (f ≫ g)).toFunctor.map m ≫ (R.mapComp f g).hom.toNatTrans.app M' =
          (R.mapComp f g).hom.toNatTrans.app M ≫
            (R.map g).toFunctor.map ((R.map f).toFunctor.map m)
        exact (R.mapComp f g).hom.toNatTrans.naturality m }

/-- The modification of a morphism `m` has the images of `m` under the functors `R f` as
components. -/
theorem homFromTransMap_as_app_app {M M' : R.obj a} (m : M ⟶ M') {b : B} (f : a ⟶ b) :
    ((homFromTransMap R m).as.app b).toNatTrans.app f = (R.map f).toFunctor.map m :=
  rfl

/-- The functor from the category `R a` to the category of strong transformations from the
representable 2-functor of `a` to `R` and their modifications: an object `M` goes to the
strong transformation with components `f ↦ R f M`. -/
def homFromTransFunctor (a : B) : R.obj a ⥤ (homFrom a ⟶ R) where
  obj M := homFromTrans R M
  map m := homFromTransMap R m
  map_id M := by
    ext b f
    exact (R.map f).toFunctor.map_id M
  map_comp m m' := by
    ext b f
    exact (R.map f).toFunctor.map_comp m m'

/-- The functor `homFromTransFunctor R a` is faithful. -/
instance (a : B) : (homFromTransFunctor R a).Faithful where
  map_injective {M M'} m m' h := by
    have h1 : (R.map (𝟙 a)).toFunctor.map m = (R.map (𝟙 a)).toFunctor.map m' :=
      congrArg (fun Γ : homFromTrans R M ⟶ homFromTrans R M' =>
        (Γ.as.app a).toNatTrans.app (𝟙 a)) h
    have n1 : (R.map (𝟙 a)).toFunctor.map m ≫ (R.mapId a).hom.toNatTrans.app M' =
        (R.mapId a).hom.toNatTrans.app M ≫ m := (R.mapId a).hom.toNatTrans.naturality m
    have n2 : (R.map (𝟙 a)).toFunctor.map m' ≫ (R.mapId a).hom.toNatTrans.app M' =
        (R.mapId a).hom.toNatTrans.app M ≫ m' := (R.mapId a).hom.toNatTrans.naturality m'
    have h2 : (R.mapId a).hom.toNatTrans.app M ≫ m = (R.mapId a).hom.toNatTrans.app M ≫ m' := by
      rw [← n1, ← n2, h1]
    have h3 := congrArg (fun z => (R.mapId a).inv.toNatTrans.app M ≫ z) h2
    simpa using h3

/-- A family of morphisms `γ g : R g M ⟶ R g M'`, natural in the 1-morphism `g` out of `a` and
compatible with the isomorphisms between `R (g ≫ h)` and the composite of `R g` and `R h`, is
the image under the functors `R g` of one morphism `M ⟶ M'`: the value of `γ` at the identity
1-morphism, carried along the isomorphism between `R (𝟙 a)` and the identity functor. -/
theorem homFrom_eq_map_of_naturality {M M' : R.obj a}
    (γ : ∀ {c : B} (g : a ⟶ c), (R.map g).toFunctor.obj M ⟶ (R.map g).toFunctor.obj M')
    (h₁ : ∀ {c : B} {g g' : a ⟶ c} (x : g ⟶ g'),
      (R.map₂ x).toNatTrans.app M ≫ γ g' = γ g ≫ (R.map₂ x).toNatTrans.app M')
    (h₂ : ∀ {c d : B} (g : a ⟶ c) (h : c ⟶ d),
      γ (g ≫ h) ≫ (R.mapComp g h).hom.toNatTrans.app M' =
        (R.mapComp g h).hom.toNatTrans.app M ≫ (R.map h).toFunctor.map (γ g))
    {b : B} (f : a ⟶ b) :
    γ f = (R.map f).toFunctor.map ((R.mapId a).inv.toNatTrans.app M ≫ γ (𝟙 a) ≫
      (R.mapId a).hom.toNatTrans.app M') := by
  have h3 := fun N : R.obj a => congrArg (fun α => α.toNatTrans.app N) (R.map₂_left_unitor f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, eqToHom_refl,
    Category.comp_id] at h3
  apply (cancel_epi ((Cat.Hom.toNatIso (R.map₂Iso (λ_ f))).app M).hom).1
  show (R.map₂ (λ_ f).hom).toNatTrans.app M ≫ γ f = (R.map₂ (λ_ f).hom).toNatTrans.app M ≫ _
  rw [h₁, h3 M', ← Category.assoc, h₂, h3 M, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

/-- A modification between the strong transformations of two objects `M` and `M'` of `R a` is
determined by its value at the identity 1-morphism: its component at `f` is the image under
`R f` of that value, carried along the isomorphism between `R (𝟙 a)` and the identity
functor. -/
theorem homFromTrans_as_app_app {M M' : R.obj a} (Γ : homFromTrans R M ⟶ homFromTrans R M')
    {b : B} (f : a ⟶ b) :
    (Γ.as.app b).toNatTrans.app f =
      (R.map f).toFunctor.map ((R.mapId a).inv.toNatTrans.app M ≫
        (Γ.as.app a).toNatTrans.app (𝟙 a) ≫ (R.mapId a).hom.toNatTrans.app M') :=
  homFrom_eq_map_of_naturality R (fun {c} g => (Γ.as.app c).toNatTrans.app g)
    (fun {c} _ _ x => (Γ.as.app c).toNatTrans.naturality x)
    (fun g h => congrArg (fun α => α.toNatTrans.app g) (Γ.as.naturality h)) f

/-- The functor `homFromTransFunctor R a` is full. -/
instance (a : B) : (homFromTransFunctor R a).Full where
  map_surjective {M M'} Γ :=
    ⟨(R.mapId a).inv.toNatTrans.app M ≫ (Γ.as.app a).toNatTrans.app (𝟙 a) ≫
      (R.mapId a).hom.toNatTrans.app M', by
      ext b f
      exact (homFromTrans_as_app_app R Γ f).symm⟩

variable {R}

/-- The components of the naturality constraints of a strong transformation `σ` out of the
representable 2-functor of `a`: the value of `σ` at a composite `f ≫ g` is isomorphic to the
image under `R g` of its value at `f`. -/
def homFromNatApp (σ : homFrom a ⟶ R) {b c : B} (g : b ⟶ c) (f : a ⟶ b) :
    (σ.app c).toFunctor.obj (f ≫ g) ≅ (R.map g).toFunctor.obj ((σ.app b).toFunctor.obj f) :=
  (Cat.Hom.toNatIso (σ.naturality g)).app f

/-- The components of the naturality constraint of `σ` at `g` are natural in the 1-morphism
`f`. -/
theorem homFromNatApp_naturality (σ : homFrom a ⟶ R) {b c : B} (g : b ⟶ c) {f f' : a ⟶ b}
    (x : f ⟶ f') :
    (σ.app c).toFunctor.map (x ▷ g) ≫ (homFromNatApp σ g f').hom =
      (homFromNatApp σ g f).hom ≫ (R.map g).toFunctor.map ((σ.app b).toFunctor.map x) :=
  (σ.naturality g).hom.toNatTrans.naturality x

set_option backward.isDefEq.respectTransparency false in
/-- The components of the naturality constraints of `σ` are natural in the 1-morphism `g`. -/
theorem homFromNatApp_naturality₂ (σ : homFrom a ⟶ R) {b c : B} {g g' : b ⟶ c} (η : g ⟶ g')
    (f : a ⟶ b) :
    (σ.app c).toFunctor.map (f ◁ η) ≫ (homFromNatApp σ g' f).hom =
      (homFromNatApp σ g f).hom ≫ (R.map₂ η).toNatTrans.app ((σ.app b).toFunctor.obj f) := by
  have h := congrArg (fun α => α.toNatTrans.app f) (σ.naturality_naturality η)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The naturality constraint of `σ` at a composite `g ≫ h` is the composite of its naturality
constraints at `g` and at `h`, up to the associativity constraint of `B` and the isomorphism
between `R (g ≫ h)` and the composite of `R g` and `R h`. -/
theorem homFromNatApp_comp (σ : homFrom a ⟶ R) {b c d : B} (g : b ⟶ c) (h : c ⟶ d)
    (f : a ⟶ b) :
    (homFromNatApp σ (g ≫ h) f).hom ≫
        (R.mapComp g h).hom.toNatTrans.app ((σ.app b).toFunctor.obj f) =
      (σ.app d).toFunctor.map (α_ f g h).inv ≫ (homFromNatApp σ h (f ≫ g)).hom ≫
        (R.map h).toFunctor.map (homFromNatApp σ g f).hom := by
  have h' := congrArg (fun α => α.toNatTrans.app f) (σ.naturality_comp g h)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.comp_id,
    Category.id_comp] at h'
  exact h'

/-- For a strong transformation `σ` out of the representable 2-functor of `a`, the image under
`R f` of the value of `σ` at the identity 1-morphism is isomorphic to the value of `σ` at
`f`. -/
def homFromUnitIso (σ : homFrom a ⟶ R) {b : B} (f : a ⟶ b) :
    (R.map f).toFunctor.obj ((σ.app a).toFunctor.obj (𝟙 a)) ≅ (σ.app b).toFunctor.obj f :=
  (homFromNatApp σ f (𝟙 a)).symm ≪≫ (σ.app b).toFunctor.mapIso (λ_ f)

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphisms between the images of the value of `σ` at the identity 1-morphism and the
values of `σ` are natural in the 1-morphism. -/
theorem homFromUnitIso_naturality (σ : homFrom a ⟶ R) {b : B} {f f' : a ⟶ b} (x : f ⟶ f') :
    (R.map₂ x).toNatTrans.app ((σ.app a).toFunctor.obj (𝟙 a)) ≫ (homFromUnitIso σ f').hom =
      (homFromUnitIso σ f).hom ≫ (σ.app b).toFunctor.map x := by
  have key : (R.map₂ x).toNatTrans.app ((σ.app a).toFunctor.obj (𝟙 a)) ≫
        (homFromNatApp σ f' (𝟙 a)).inv =
      (homFromNatApp σ f (𝟙 a)).inv ≫ (σ.app b).toFunctor.map (𝟙 a ◁ x) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (homFromNatApp_naturality₂ σ x (𝟙 a)).symm
  simp only [homFromUnitIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, key, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, leftUnitor_naturality]

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphisms between the images of the value of `σ` at the identity 1-morphism and the
values of `σ` are compatible with the naturality constraints of `σ` and the isomorphisms
between `R (f ≫ g)` and the composite of `R f` and `R g`. -/
theorem homFromUnitIso_comp (σ : homFrom a ⟶ R) {b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (homFromUnitIso σ (f ≫ g)).hom ≫ (homFromNatApp σ g f).hom =
      (R.mapComp f g).hom.toNatTrans.app ((σ.app a).toFunctor.obj (𝟙 a)) ≫
        (R.map g).toFunctor.map (homFromUnitIso σ f).hom := by
  have h₁ := homFromNatApp_comp σ f g (𝟙 a)
  have h₂ := homFromNatApp_naturality σ g (λ_ f).hom
  simp only [homFromUnitIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [Iso.inv_comp_eq, ← Category.assoc (homFromNatApp σ (f ≫ g) (𝟙 a)).hom, h₁,
    leftUnitor_comp, Functor.map_comp, Category.assoc, h₂]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]

/-- Every strong transformation `σ` out of the representable 2-functor of `a` is isomorphic to
the strong transformation of its value at the identity 1-morphism. -/
def homFromTransIso (σ : homFrom a ⟶ R) :
    homFromTrans R ((σ.app a).toFunctor.obj (𝟙 a)) ≅ σ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun f => homFromUnitIso σ f)
      (fun x => homFromUnitIso_naturality σ x)))
    (fun {b c} g => by
      ext f
      exact homFromUnitIso_comp σ f g)

variable (R)

/-- The functor `homFromTransFunctor R a` is essentially surjective. -/
instance (a : B) : (homFromTransFunctor R a).EssSurj where
  mem_essImage σ := ⟨(σ.app a).toFunctor.obj (𝟙 a), ⟨homFromTransIso σ⟩⟩

/-- The functor `homFromTransFunctor R a` is an equivalence of categories. -/
instance (a : B) : (homFromTransFunctor R a).IsEquivalence where

/-- The Yoneda equivalence for a pseudofunctor `R` to categories: the category `R a` is
equivalent to the category of strong transformations from the representable 2-functor
`Hom(a, -)` to `R` and their modifications. The equivalence takes an object `M` to the strong
transformation with components `f ↦ R f M`, and its inverse evaluates at the identity
1-morphism, up to isomorphism. -/
noncomputable def homFromEquivalence (a : B) : R.obj a ≌ (homFrom a ⟶ R) :=
  (homFromTransFunctor R a).asEquivalence

/-- The Yoneda equivalence takes an object `M` of `R a` to the strong transformation of
`M`. -/
theorem homFromEquivalence_functor_obj (a : B) (M : R.obj a) :
    (homFromEquivalence R a).functor.obj M = homFromTrans R M :=
  rfl

end CategoryTheory.Bicategory
