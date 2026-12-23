import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Yoneda

/-!
# The representable 2-functors `Hom(a, -)` of a bicategory

For an object `a` of a bicategory `B`, `CategoryTheory.Bicategory.homFrom a` is the
pseudofunctor from `B` to the 2-category of categories that sends an object `b` to the category
of 1-morphisms `a ⟶ b`, a 1-morphism `f : b ⟶ c` to the functor `g ↦ g ≫ f` and a 2-morphism
`η` to the transformation with components `g ◁ η`. It preserves identities and composition only
up to the right unit and the associativity constraints of `B`, so it is in general not a strict
2-functor.

For a pseudofunctor `R` from `B` to categories, an object `M` of the category `R a` gives the
functors `f ↦ R f M` from the categories `a ⟶ b` to the categories `R b` (`homFromEval`), and
these are the components of a strong transformation from `homFrom a` to `R` (`homFromTrans`),
with the isomorphisms `R (f ≫ g) M ≅ R g (R f M)` of `R` as naturality constraints.
-/

universe w v u v' u'

namespace CategoryTheory.Bicategory

open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The representable 2-functor `Hom(a, -)` of an object `a` of a bicategory `B`, as a
pseudofunctor to the 2-category of categories: an object `b` goes to the category `a ⟶ b`, a
1-morphism `f` to the functor that composes with `f` and a 2-morphism `η` to the transformation
that whiskers with `η`. The right unit constraints of `B` compare the functor of an identity
with the identity functor, and the associativity constraints compare the functor of a composite
with the composite of the functors. -/
def homFrom (a : B) : Pseudofunctor B Cat.{w, v} where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun b => Cat.of (a ⟶ b))
    (fun b c => postcomposingCat a b c)
  mapId b := rightUnitorNatIsoCat a b
  mapComp f g := (associatorNatIsoLeftCat a f g).symm

/-- The representable 2-functor of `a` sends an object `b` to the category `a ⟶ b`. -/
theorem homFrom_obj (a b : B) : (homFrom a).obj b = Cat.of (a ⟶ b) :=
  rfl

/-- The functor of the representable 2-functor of `a` at a 1-morphism `f` sends a 1-morphism
`g` to the composite `g ≫ f`. -/
theorem homFrom_map_obj (a : B) {b c : B} (f : b ⟶ c) (g : a ⟶ b) :
    ((homFrom a).map f).toFunctor.obj g = g ≫ f :=
  rfl

/-- The functor of the representable 2-functor of `a` at a 1-morphism `f` sends a 2-morphism
`η` to `η ▷ f`. -/
theorem homFrom_map_map (a : B) {b c : B} (f : b ⟶ c) {g g' : a ⟶ b} (η : g ⟶ g') :
    ((homFrom a).map f).toFunctor.map η = η ▷ f :=
  rfl

/-- The transformation of the representable 2-functor of `a` at a 2-morphism `η` has the
components `g ◁ η`. -/
theorem homFrom_map₂_app (a : B) {b c : B} {f f' : b ⟶ c} (η : f ⟶ f') (g : a ⟶ b) :
    ((homFrom a).map₂ η).toNatTrans.app g = g ◁ η :=
  rfl

/-- The comparison of the functor of an identity 1-morphism with the identity functor, for the
representable 2-functor of `a`, has the right unit constraints as components. -/
theorem homFrom_mapId_hom_app (a b : B) (g : a ⟶ b) :
    ((homFrom a).mapId b).hom.toNatTrans.app g = (ρ_ g).hom :=
  rfl

/-- The comparison of the functor of a composite with the composite of the functors, for the
representable 2-functor of `a`, has the inverse associativity constraints as components. -/
theorem homFrom_mapComp_hom_app (a : B) {b c d : B} (f : b ⟶ c) (h : c ⟶ d)
    (g : a ⟶ b) :
    ((homFrom a).mapComp f h).hom.toNatTrans.app g = (α_ g f h).inv :=
  rfl

/-- For a pseudofunctor `R` from `B` to categories and an object `M` of the category `R a`, the
functor from the category `a ⟶ b` to the category `R b` that takes a 1-morphism `f` to the
image of `M` under the functor `R f` and a 2-morphism `x` to the component at `M` of the
transformation `R x`. -/
def homFromEval (R : Pseudofunctor B Cat.{v', u'}) {a : B} (M : R.obj a) (b : B) :
    (a ⟶ b) ⥤ R.obj b where
  obj f := (R.map f).toFunctor.obj M
  map x := (R.map₂ x).toNatTrans.app M
  map_id f := by rw [R.map₂_id]; rfl
  map_comp x y := by rw [R.map₂_comp]; rfl

/-- The functor of `M` takes a 1-morphism `f` to the image of `M` under `R f`. -/
theorem homFromEval_obj (R : Pseudofunctor B Cat.{v', u'}) {a : B} (M : R.obj a) {b : B}
    (f : a ⟶ b) : (homFromEval R M b).obj f = (R.map f).toFunctor.obj M :=
  rfl

/-- The functor of `M` takes a 2-morphism `x` to the component at `M` of `R x`. -/
theorem homFromEval_map (R : Pseudofunctor B Cat.{v', u'}) {a : B} (M : R.obj a) {b : B}
    {f g : a ⟶ b} (x : f ⟶ g) :
    (homFromEval R M b).map x = (R.map₂ x).toNatTrans.app M :=
  rfl

/-- For a 1-morphism `g : b ⟶ c`, composing with `g` and then applying the functor of `M` is
isomorphic to applying the functor of `M` and then `R g`: the components are the isomorphisms
`R (f ≫ g) M ≅ R g (R f M)` of the pseudofunctor `R`. -/
def homFromEvalIso (R : Pseudofunctor B Cat.{w, v}) {a : B} (M : R.obj a) {b c : B}
    (g : b ⟶ c) :
    ((homFrom a).map g).toFunctor ⋙ homFromEval R M c ≅
      homFromEval R M b ⋙ (R.map g).toFunctor :=
  NatIso.ofComponents (fun f => (Cat.Hom.toNatIso (R.mapComp f g)).app M) (by
    intro f f' x
    have h := congrArg (fun α => α.toNatTrans.app M) (R.map₂_whisker_right x g)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app] at h
    show (R.map₂ (x ▷ g)).toNatTrans.app M ≫ (R.mapComp f' g).hom.toNatTrans.app M =
      (R.mapComp f g).hom.toNatTrans.app M ≫
        (R.map g).toFunctor.map ((R.map₂ x).toNatTrans.app M)
    rw [h, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id])

/-- The strong transformation from the representable 2-functor `Hom(a, -)` to a pseudofunctor
`R` given by an object `M` of the category `R a`: its component at `b` is the functor
`f ↦ R f M`, and its naturality constraints are the isomorphisms `R (f ≫ g) M ≅ R g (R f M)`
of `R`. -/
def homFromTrans (R : Pseudofunctor B Cat.{w, v}) {a : B} (M : R.obj a) : homFrom a ⟶ R where
  app b := (homFromEval R M b).toCatHom
  naturality g := Cat.Hom.isoMk (homFromEvalIso R M g)
  naturality_naturality {b c g g'} η := by
    ext f
    have h := congrArg (fun α => α.toNatTrans.app M) (R.map₂_whisker_left f η)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app] at h
    show (R.map₂ (f ◁ η)).toNatTrans.app M ≫ (R.mapComp f g').hom.toNatTrans.app M =
      (R.mapComp f g).hom.toNatTrans.app M ≫
        (R.map₂ η).toNatTrans.app ((R.map f).toFunctor.obj M)
    rw [h, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
  naturality_id b := by
    ext f
    have h := congrArg (fun α => α.toNatTrans.app M) (R.map₂_right_unitor f)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, eqToHom_refl,
      Category.comp_id] at h
    show (R.mapComp f (𝟙 b)).hom.toNatTrans.app M ≫
        (R.mapId b).hom.toNatTrans.app ((R.map f).toFunctor.obj M) =
      (R.map₂ (ρ_ f).hom).toNatTrans.app M ≫ 𝟙 _ ≫ 𝟙 _
    rw [h, Category.comp_id, Category.comp_id]
  naturality_comp {b c d} g h := by
    ext f
    have h' := congrArg (fun α => α.toNatTrans.app M) (R.mapComp_assoc_right_hom f g h)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, eqToHom_refl, Category.comp_id] at h'
    show (R.mapComp f (g ≫ h)).hom.toNatTrans.app M ≫
        (R.mapComp g h).hom.toNatTrans.app ((R.map f).toFunctor.obj M) =
      (R.map₂ (α_ f g h).inv).toNatTrans.app M ≫ 𝟙 _ ≫
        (R.mapComp (f ≫ g) h).hom.toNatTrans.app M ≫ 𝟙 _ ≫
          (R.map h).toFunctor.map ((R.mapComp f g).hom.toNatTrans.app M) ≫ 𝟙 _
    rw [h', Category.id_comp, Category.id_comp, Category.comp_id]

/-- The component at `b` of the strong transformation of `M` is the functor `f ↦ R f M`. -/
theorem homFromTrans_app (R : Pseudofunctor B Cat.{w, v}) {a : B} (M : R.obj a)
    (b : B) : (homFromTrans R M).app b = (homFromEval R M b).toCatHom :=
  rfl

/-- The naturality constraint at `g` of the strong transformation of `M` has the isomorphisms
`R (f ≫ g) M ≅ R g (R f M)` of `R` as components. -/
theorem homFromTrans_naturality_hom_app (R : Pseudofunctor B Cat.{w, v}) {a : B}
    (M : R.obj a) {b c : B} (g : b ⟶ c) (f : a ⟶ b) :
    ((homFromTrans R M).naturality g).hom.toNatTrans.app f =
      (R.mapComp f g).hom.toNatTrans.app M :=
  rfl

end CategoryTheory.Bicategory
