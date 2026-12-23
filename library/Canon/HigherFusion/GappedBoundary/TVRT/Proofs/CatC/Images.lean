/-
Objects of a diagram of categories over the finite pointed sets, with all their images.
-/
import Canon.HigherCat.Gamma
import Mathlib.CategoryTheory.Category.Cat

/-!
# Objects with all their images

An object of a diagram of categories over Segal's category `Γ` has an image along every map of
finite pointed sets, and the image of an image along a map is the image along a composite. Keeping
the whole family of images instead of the object makes this an equality by definition.

## Main definitions

* `FurtherProofs.CatC.Images F m`: the objects over `⟨m⟩` with all their images.
* `FurtherProofs.CatC.Images.push g`: the images along `g`.
* `FurtherProofs.CatC.Images.change α`: the images under a map of diagrams.
* `FurtherProofs.CatC.Images.eval`: the object itself, an equivalence.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC

/-- An object over `⟨m⟩` of a diagram of categories, with all its images. -/
@[ext]
structure Images (F : SegalGamma ⥤ Cat.{0, 0}) (m : SegalGamma) : Type where
  /-- The images. -/
  val : ∀ {k : SegalGamma}, (m ⟶ k) → F.obj k
  /-- The image of an image. -/
  map_val : ∀ {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l),
    (F.map g).toFunctor.obj (val r) = val (r ≫ g)

theorem map_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b a' b' : C} {u : a ⟶ b}
    {v : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq u v) : HEq (F.map u) (F.map v) := by
  subst ha hb
  rw [eq_of_heq h]

theorem eqToHom_heq {C : Type*} [Category* C] {a b a' b' : C} (h : a = b) (h' : a' = b')
    (e : a = a') : HEq (eqToHom h) (eqToHom h') := by
  subst e h h'
  rfl

namespace Images

variable {F G H : SegalGamma ⥤ Cat.{0, 0}} {m k l : SegalGamma}

/-- A morphism with all its images. -/
@[ext]
structure Hom (x y : Images F m) : Type where
  /-- The images. -/
  val : ∀ {k : SegalGamma} (r : m ⟶ k), x.val r ⟶ y.val r
  /-- The image of an image. -/
  map_val : ∀ {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l),
    HEq ((F.map g).toFunctor.map (val r)) (val (r ≫ g))

instance : Category (Images F m) where
  Hom := Hom
  id x :=
    { val := fun r => 𝟙 (x.val r)
      map_val := fun r g => by rw [CategoryTheory.Functor.map_id, x.map_val] }
  comp f g :=
    { val := fun r => f.val r ≫ g.val r
      map_val := fun r h => by
        rw [Functor.map_comp]
        exact heq_comp (Images.map_val _ _ _) (Images.map_val _ _ _) (Images.map_val _ _ _)
          (f.map_val r h) (g.map_val r h) }

/-- The images along a map of finite pointed sets. -/
@[simps]
def push (g : m ⟶ k) : Images F m ⥤ Images F k where
  obj x := ⟨fun r => x.val (g ≫ r), fun r h => x.map_val (g ≫ r) h⟩
  map f := ⟨fun r => f.val (g ≫ r), fun r h => f.map_val (g ≫ r) h⟩

/-- The images under a map of diagrams. -/
@[simps]
def change (α : F ⟶ G) : Images F m ⥤ Images G m where
  obj x := ⟨fun r => (α.app _).toFunctor.obj (x.val r), fun r g => by
    rw [← x.map_val]
    exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality g)) (x.val r)).symm⟩
  map {x y} f := ⟨fun r => (α.app _).toFunctor.map (f.val r), fun r g =>
    (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (α.naturality g)) (f.val r)).symm.trans
      (map_heq _ (x.map_val r g) (y.map_val r g) (f.map_val r g))⟩
  map_id x := Hom.ext (by ext; exact CategoryTheory.Functor.map_id _ _)
  map_comp f g := Hom.ext (by ext; exact Functor.map_comp _ _ _)

variable (F m) in
/-- An object without its images. -/
@[simps]
def eval : Images F m ⥤ F.obj m where
  obj x := x.val (𝟙 m)
  map f := f.val (𝟙 m)

instance : (eval F m).Faithful where
  map_injective {x y f g} h := Hom.ext (by
    ext k r
    exact eq_of_heq ((f.map_val (𝟙 m) r).symm.trans
      ((heq_of_eq (congrArg (F.map r).toFunctor.map h)).trans (g.map_val (𝟙 m) r))))

instance : (eval F m).Full where
  map_surjective {x y} f := by
    have h {k : SegalGamma} (r : m ⟶ k) : ∃ g : x.val r ⟶ y.val r,
        HEq ((F.map r).toFunctor.map f) g :=
      ⟨eqToHom (x.map_val (𝟙 m) r).symm ≫ (F.map r).toFunctor.map f ≫
        eqToHom (y.map_val (𝟙 m) r),
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm⟩
    choose g hg using @h
    refine ⟨⟨@g, fun {k l} r s => ?_⟩, eq_of_heq ((hg (𝟙 m)).symm.trans ?_)⟩
    · refine (map_heq _ (x.map_val (𝟙 m) r) (y.map_val (𝟙 m) r) (hg r)).symm.trans ?_
      exact (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (F.map_comp r s)) f).symm.trans
        (hg (r ≫ s))
    · exact Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (F.map_id m)) f

/-- Every object has its images. -/
theorem eval_surjective (x : F.obj m) : ∃ y, (eval F m).obj y = x :=
  ⟨⟨fun r => (F.map r).toFunctor.obj x, fun r g =>
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_comp r g)) x).symm⟩,
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_id m)) x⟩

theorem eval_injective {x y : Images F m} (h : (eval F m).obj x = (eval F m).obj y) : x = y :=
  Images.ext (by
    ext k r
    exact (x.map_val (𝟙 m) r).symm.trans
      ((congrArg (F.map r).toFunctor.obj h).trans (y.map_val (𝟙 m) r)))

end Images

end FurtherProofs.CatC
