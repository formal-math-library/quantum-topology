import Canon.HigherFusion.FusionTwo.Classification.Parity
import Canon.HigherFusion.FusionTwo.Classification.Unit

/-!
# Central endomorphisms of a linear Gray category

A central endomorphism of a linear Gray category is an endomorphism of each unit with a
half-braiding past every object of the 2-categories of morphisms; with one object these are the
objects of `Ω Z(C)`, the endomorphisms of the unit of the Drinfeld centre.  A central functor from
a braided category is a braided functor into the central endomorphisms.

## Main definitions

* `HigherFusion.LinearGrayCat.CentralEnd D`: the category of central endomorphisms of `D`.
* `HigherFusion.LinearGrayCat.CentralFunctor D E`: central functors from `E` to `D`.
* `HigherFusion.LinearGrayCat.CentralFunctor.lift`: the functor to central endomorphisms.
* `HigherFusion.CentralCat k ι E`: linear Gray categories with a central functor from `E`.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory

namespace HigherFusion

variable {k : Type w} [Field k] {ι : Type}

namespace LinearGrayCat

variable (D : LinearGrayCat.{w, u} k ι)

/-- A *central endomorphism* of a linear Gray category `D`: an endomorphism `z i` of the unit of
every object `i` with an invertible 2-morphism `z i ⊗ x ≅ x ⊗ z j` for every `x : hom i j`,
natural in `x` with respect to 1-morphisms and compatible with the tensor product.  When `D` has
one object, so is a monoidal 2-category `C`, these are the objects of `Ω Z(C)`: the endomorphisms of
the unit `(1, id)` of the Drinfeld centre. This is an equivalence of braided categories:
`FurtherNotions.CentralEnd.exists_braided_equivalence`.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
See more: dhjnppry-classification-fusion-2 p.9
Convention: these are the 1-endomorphisms `(f, γ)` of the centre's unit; `γ` goes from `f ⊗ x` to `x ⊗ f`, like the half-braidings of objects, inverse to the page's; naturality in 2-morphisms follows from that of the interchange and the value at the unit from compatibility with tensor, so neither is a field. In full: these are the 1-endomorphisms `(f, γ)` of the unit of the centre, `γ` read in diagrammatic order. -/
structure CentralEnd where
  /-- The endomorphism of each unit. -/
  app (i : ι) : D.EndUnit i
  /-- The half-braiding past an object. -/
  halfBraiding {i j : ι} (x : D.hom i j) :
    (D.actRight x).obj (app i) ≅ (D.actLeft x).obj (app j)
  /-- The half-braiding is natural in the object. -/
  natural {i j : ι} {x y : D.hom i j} (f : x ⟶ y) :
    (halfBraiding x).hom ▷ f ≫ (D.swapLeft (app j) f).hom =
      (D.swapRight (app i) f).hom ≫ f ◁ (halfBraiding y).hom
  /-- The half-braiding past a tensor product. -/
  tensor {i j l : ι} (x : D.hom i j) (y : D.hom j l) :
    (halfBraiding (D.tensor x y)).hom = eqToHom (D.actRight_tensor x y _) ≫
      ((D.right y).map x x).map (halfBraiding x).hom ≫ eqToHom (D.act_middle x y _) ≫
      ((D.left x).map y y).map (halfBraiding y).hom ≫ eqToHom (D.actLeft_tensor x y _).symm

namespace CentralEnd

variable {D}

/-- A morphism of central endomorphisms: 2-morphisms that commute with the half-braidings. For one
object these are the 2-morphisms of the Drinfeld centre between endomorphisms of its unit:
`FurtherNotions.CentralEnd.exists_bijective_hom`.

See more: dhjnppry-classification-fusion-2 p.9
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
See more: standard textbooks -/
@[ext]
structure Hom (z z' : D.CentralEnd) where
  /-- The 2-morphism at each object. -/
  app (i : ι) : z.app i ⟶ z'.app i
  /-- The 2-morphisms commute with the half-braidings. -/
  comm {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (app i) ≫ (z'.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map (app j)

/-- The identities commute with the half-braiding. -/
theorem comm_id (z : D.CentralEnd) {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (𝟙 (z.app i)) ≫ (z.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map (𝟙 (z.app j)) := by
  simp

/-- Composites of families that commute with the half-braidings commute with them. -/
theorem comm_comp {z z' z'' : D.CentralEnd} (f : Hom z z') (g : Hom z' z'') {i j : ι}
    (x : D.hom i j) :
    (D.actRight x).map (f.app i ≫ g.app i) ≫ (z''.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ (D.actLeft x).map (f.app j ≫ g.app j) := by
  rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc,
    Functor.map_comp]

instance category : Category D.CentralEnd where
  Hom := Hom
  id z := { app := fun i => 𝟙 (z.app i), comm := comm_id z }
  comp {z z' z''} f g := { app := fun i => f.app i ≫ g.app i, comm := comm_comp f g }
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- The forgetful functor `(f, γ) ↦ f` from central endomorphisms to the endomorphisms of the
unit of an object, as a functor of categories. For a Gray category with one object it is the
forgetful functor from the endomorphisms of the unit of the Drinfeld centre:
`FurtherNotions.CentralEnd.exists_braided_equivalence`.

See more: dhjnppry-classification-fusion-2 p.9
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
See more: standard textbooks -/
def eval (i : ι) : D.CentralEnd ⥤ D.EndUnit i where
  obj z := z.app i
  map f := f.app i

end CentralEnd

section CentralFunctor

open MonoidalCategory in
/-- A *central functor* from a braided linear monoidal category `E` to a linear Gray category
`D`: a braided linear functor from `E` to `Ω Z(D)`, the braided category of endomorphisms of the
unit of the Drinfeld centre of `D`, which is thus a braided category under `E`.  In components it
consists of braided linear functors `fn i : E ⥤ Ω i` to the endomorphisms of the units and, for
every `e`, a central endomorphism structure on the family `fn i e`, natural and monoidal in `e`.
For one object they are the braided linear functors from `E` to the endomorphisms of the unit of the
Drinfeld centre: `FurtherNotions.CentralEnd.exists_centralFunctor_centre`. In general they are the
braided linear functors to `D.CentralEnd` (`FurtherNotions.CentralEnd.equivBraided`).

See more: dhjnppry-classification-fusion-2 p.9
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.15
See more: standard textbooks
Convention: a braided category under `E`, here `Ω Z(D)`, one level up from central functors `E ⟶ Z(C)`: linear, given componentwise, composition as tensor; `E` any braided category (sources: symmetric); units' endomorphisms braided by inverse interchange, the reverse giving the same as values are transparent. -/
structure CentralFunctor (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] where
  /-- The functor to the endomorphisms of each unit. -/
  fn (i : ι) : E ⥤ D.EndUnit i
  /-- The functors are braided. -/
  [braided (i : ι) : (fn i).Braided]
  /-- The functors are linear. -/
  linear (i : ι) : (fn i).Additive ∧ (fn i).Linear k
  /-- The half-braidings of the values. -/
  halfBraiding (e : E) {i j : ι} (x : D.hom i j) :
    (D.actRight x).obj ((fn i).obj e) ≅ (D.actLeft x).obj ((fn j).obj e)
  /-- Each half-braiding is natural in the object. -/
  natural (e : E) {i j : ι} {x y : D.hom i j} (f : x ⟶ y) :
    (halfBraiding e x).hom ▷ f ≫ (D.swapLeft ((fn j).obj e) f).hom =
      (D.swapRight ((fn i).obj e) f).hom ≫ f ◁ (halfBraiding e y).hom
  /-- Each half-braiding is compatible with the tensor product. -/
  tensor (e : E) {i j l : ι} (x : D.hom i j) (y : D.hom j l) :
    (halfBraiding e (D.tensor x y)).hom = eqToHom (D.actRight_tensor x y _) ≫
      ((D.right y).map x x).map (halfBraiding e x).hom ≫ eqToHom (D.act_middle x y _) ≫
      ((D.left x).map y y).map (halfBraiding e y).hom ≫ eqToHom (D.actLeft_tensor x y _).symm
  /-- The half-braidings are natural in the object of `E`. -/
  natural_hom {e e' : E} (a : e ⟶ e') {i j : ι} (x : D.hom i j) :
    (D.actRight x).map ((fn i).map a) ≫ (halfBraiding e' x).hom =
      (halfBraiding e x).hom ≫ (D.actLeft x).map ((fn j).map a)
  /-- The half-braidings are monoidal in the object of `E`. -/
  monoidal (e e' : E) {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (Functor.LaxMonoidal.μ (fn i) e e') ≫ (halfBraiding (e ⊗ e') x).hom =
      eqToHom (D.actRight_comp x _ _) ≫
        Bicategory.whiskerRight (halfBraiding e x).hom _ ≫
        Bicategory.whiskerLeft _ (halfBraiding e' x).hom ≫
        eqToHom (D.actLeft_comp x _ _).symm ≫
        (D.actLeft x).map (Functor.LaxMonoidal.μ (fn j) e e')

variable {D} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

instance CentralFunctor.instBraided (J : D.CentralFunctor E) (i : ι) : (J.fn i).Braided :=
  J.braided i

namespace CentralFunctor

/-- The central endomorphism that a central functor assigns to an object. -/
def obj (J : D.CentralFunctor E) (e : E) : D.CentralEnd where
  app i := (J.fn i).obj e
  halfBraiding x := J.halfBraiding e x
  natural f := J.natural e f
  tensor x y := J.tensor e x y

/-- The images of a morphism commute with the half-braidings. -/
theorem comm_map (J : D.CentralFunctor E) {e e' : E} (a : e ⟶ e') {i j : ι} (x : D.hom i j) :
    (D.actRight x).map ((J.fn i).map a) ≫ ((J.obj e').halfBraiding x).hom =
      ((J.obj e).halfBraiding x).hom ≫ (D.actLeft x).map ((J.fn j).map a) :=
  J.natural_hom a x

/-- The functor from `E` to the central endomorphisms. -/
def lift (J : D.CentralFunctor E) : E ⥤ D.CentralEnd where
  obj := J.obj
  map a := { app := fun i => (J.fn i).map a, comm := comm_map J a }
  map_id e := CentralEnd.Hom.ext (funext fun i => (J.fn i).map_id e)
  map_comp a b := CentralEnd.Hom.ext (funext fun i => (J.fn i).map_comp a b)

variable {D' : LinearGrayCat.{w, u} k ι}

/-- A compatibility of central functors `J` and `J'` along a strict functor `Φ`: monoidal
isomorphisms between the image of `J` and `J'` that carry the half-braidings to those of `J'`. Along
the identity they are the monoidal isomorphisms between the functors of `J` and `J'` to the central
endomorphisms: `FurtherNotions.CentralEnd.compatEquiv`.

See more: standard textbooks -/
@[ext]
structure Compat (Φ : D ⟶ D') (J : D.CentralFunctor E) (J' : D'.CentralFunctor E) where
  /-- The isomorphism at each object. -/
  iso (i : ι) : J.fn i ⋙ Φ.endMap i ≅ J'.fn i
  /-- The isomorphisms are monoidal. -/
  isMonoidal (i : ι) : NatTrans.IsMonoidal (iso i).hom
  /-- The isomorphisms carry half-braidings to half-braidings. -/
  halfBraiding (e : E) {i j : ι} (x : D.hom i j) :
    ((Φ.fn i j).map x x).map (J.halfBraiding e x).hom ≫
        eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) _) ≫
        (D'.actLeft (Φ.obj i j x)).map ((iso j).hom.app e) =
      eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) _) ≫
        (D'.actRight (Φ.obj i j x)).map ((iso i).hom.app e) ≫
        (J'.halfBraiding e (Φ.obj i j x)).hom

end CentralFunctor

end CentralFunctor

end LinearGrayCat

namespace LinearGrayCat.Functor

variable {D₁ D₂ D₃ : LinearGrayCat.{w, u} k ι} (Φ : D₁ ⟶ D₂) (Ψ : D₂ ⟶ D₃)

/-- The unit cell of an induced functor is an identity. -/
theorem endMap_ε {ι' : Type} {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'}
    {f : ι → ι'} (Φ : LinearGrayCat.Functor D E f) (i : ι) :
    CategoryTheory.Functor.LaxMonoidal.ε (Φ.endMap i) = eqToHom (Φ.endMap_id i).symm := rfl

/-- The tensor cells of an induced functor are identities. -/
theorem endMap_μ {ι' : Type} {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'}
    {f : ι → ι'} (Φ : LinearGrayCat.Functor D E f) (i : ι)
    (X Y : D.EndUnit i) :
    CategoryTheory.Functor.LaxMonoidal.μ (Φ.endMap i) X Y =
      eqToHom (Φ.endMap_comp i X Y).symm := rfl

/-- The comparison of the functor induced by a composite with the composite functor. -/
def endMapCompIso (i : ι) :
    LinearGrayCat.Functor.endMap (Φ ≫ Ψ) i ≅ Φ.endMap i ⋙ Ψ.endMap i :=
  eqToIso (Φ.endMap_comp_eq Ψ i)

instance endMapCompIso_isMonoidal (i : ι) :
    NatTrans.IsMonoidal (endMapCompIso Φ Ψ i).hom where
  unit := by
    simp only [endMapCompIso, eqToIso.hom, eqToHom_app, Functor.LaxMonoidal.comp_ε, endMap_ε,
      eqToHom_map, eqToHom_trans]
  tensor X Y := by
    simp only [endMapCompIso, eqToIso.hom, eqToHom_app, Functor.LaxMonoidal.comp_μ, endMap_μ,
      eqToHom_map, eqToHom_trans]
    rw [MonoidalCategory.tensorHom_def]
    simp

/-- The functor induced by a composite, on a morphism. -/
theorem endMap_comp_map {i : ι} {X Y : D₁.EndUnit i} (η : X ⟶ Y) :
    (LinearGrayCat.Functor.endMap (Φ ≫ Ψ) i).map η =
      eqToHom (Functor.congr_obj (Φ.endMap_comp_eq Ψ i) X) ≫
        (Ψ.endMap i).map ((Φ.endMap i).map η) ≫
        eqToHom (Functor.congr_obj (Φ.endMap_comp_eq Ψ i) Y).symm :=
  Functor.congr_hom (Φ.endMap_comp_eq Ψ i) η

end LinearGrayCat.Functor

variable (k ι) (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- A linear Gray category over `E`: a linear Gray category on the objects `ι` equipped with a
central functor from `E`.  For one object it is a monoidal 2-category with a braided linear functor
from `E` to the endomorphisms of the unit of the Drinfeld centre:
`FurtherNotions.CentralEnd.exists_centralCat_hom_iff`.  As in Definition 4.16 of Drinfeld, Gelaki,
Nikshych and Ostrik, where a tensor category over `E` is a tensor category with a braided functor
`E ⟶ Z(C)`, the functor need not be fully faithful: that is a property of some categories over `E`,
not part of the definition.  The morphisms between linear Gray categories over `E`, with which these
form a category, are a notion of their own, `CentralCat.Hom`.

See more: dhjnppry-classification-fusion-2 p.9
See more: dgno-braided-fusion-i p.39
See more: standard textbooks
Convention: a tensor category over `E` one level up: a linear Gray category (semistrict monoidal 2-category, several objects) with a linear functor from `E`, only braided, to its `Ω Z`; `E` any braided category (sources: symmetric); multifusion and the equivalence of p.9 imposed where used; morphisms: `Hom`. -/
structure CentralCat where
  /-- The linear Gray category. -/
  toGrayCat : LinearGrayCat.{w, u} k ι
  /-- The central functor from `E`. -/
  central : toGrayCat.CentralFunctor E

variable {k ι E}

namespace CentralCat

/-- A morphism of linear Gray categories over `E`: a strict functor with monoidal isomorphisms
between the central functors that respect the half-braidings. From the delooping of a braided
category `C` over `E` they are the braided functors over `E`, which need not be strict, from `C` to
the endomorphisms of the unit: each morphism restricts to one
(`ShortProofs.HigherFusion.WittVertices.exists_isRestriction`), and each is the restriction of
exactly one morphism (`ShortProofs.HigherFusion.WittVertices.existsUnique_isRestriction`).

See more: dgno-braided-fusion-i p.39
See more: standard textbooks
Convention: one level up, semistrict: strict functors of Gray categories with compatibility isos, a weak functor being a strict one between standard resolutions (`resolution`) or, in nerves, a zigzag; marked objects fixed (maps via `reindex`); no 2-morphisms: a 1-category; weak equivalences singled out. In full: 2-morphisms are not part of this notion: these form a 1-category; 1-morphisms: strict functors of semistrict models on the same marked objects (maps of objects via `reindex`) with compatibility isos; weak equivalences singled out in groupoids; weak functors only via nerves. -/
structure Hom (X Y : CentralCat.{w, u} k ι E) where
  /-- The strict functor. -/
  functor : X.toGrayCat ⟶ Y.toGrayCat
  /-- The compatibility of the central functors. -/
  compat : LinearGrayCat.CentralFunctor.Compat functor X.central Y.central

/-- Morphisms with the same functor and the same components are equal. -/
theorem Hom.ext' {X Y : CentralCat.{w, u} k ι E} {f g : Hom X Y} (h : f.functor = g.functor)
    (h' : ∀ i e, HEq ((f.compat.iso i).hom.app e) ((g.compat.iso i).hom.app e)) : f = g := by
  cases f; cases g; subst h
  congr 1
  exact LinearGrayCat.CentralFunctor.Compat.ext
    (funext fun i => Iso.ext (NatTrans.ext (funext fun e => eq_of_heq (h' i e))))

/-- The right unitors carry half-braidings to half-braidings. -/
theorem id_halfBraiding (X : CentralCat.{w, u} k ι E) (e : E) {i j : ι}
    (x : X.toGrayCat.hom i j) :
    ((LinearGrayCat.Functor.fn (𝟙 X.toGrayCat) i j).map x x).map
          (X.central.halfBraiding e x).hom ≫
        eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actLeft_comp_fn (𝟙 X.toGrayCat) x) _) ≫
        (X.toGrayCat.actLeft x).map
          ((CategoryTheory.Functor.rightUnitor (X.central.fn j)).hom.app e) =
      eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actRight_comp_fn (𝟙 X.toGrayCat) x) _) ≫
        (X.toGrayCat.actRight x).map
          ((CategoryTheory.Functor.rightUnitor (X.central.fn i)).hom.app e) ≫
        (X.central.halfBraiding e x).hom := by
  refine ((congrArg ((X.central.halfBraiding e x).hom ≫ ·) ?_).trans
    (Category.comp_id _)).trans
      (((congrArg (eqToHom _ ≫ ·) ?_).trans (Category.id_comp _)).symm)
  · exact (congrArg (eqToHom _ ≫ ·) ((X.toGrayCat.actLeft x).map_id _)).trans
      (Category.id_comp _)
  · exact (congrArg (· ≫ _) ((X.toGrayCat.actRight x).map_id _)).trans (Category.id_comp _)

/-- The right unitors are monoidal. -/
theorem id_isMonoidal (X : CentralCat.{w, u} k ι E) (i : ι) :
    NatTrans.IsMonoidal (F₁ := X.central.fn i ⋙ LinearGrayCat.Functor.endMap (𝟙 X.toGrayCat) i)
      (F₂ := X.central.fn i) (CategoryTheory.Functor.rightUnitor (X.central.fn i)).hom :=
  ⟨by
    rw [CategoryTheory.Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε]
    exact (Category.comp_id _).trans (Category.id_comp _), fun a b => by
    rw [CategoryTheory.Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ]
    refine ((Category.comp_id _).trans (Category.id_comp _)).trans ?_
    exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm⟩

/-- The identity morphism. -/
protected def Hom.id (X : CentralCat.{w, u} k ι E) : Hom X X where
  functor := 𝟙 X.toGrayCat
  compat :=
    { iso := fun i => CategoryTheory.Functor.rightUnitor (X.central.fn i)
      isMonoidal := id_isMonoidal X
      halfBraiding := fun e {_ _} x => id_halfBraiding X e x }

/-- The isomorphisms of a composite. -/
def compIso {X Y Z : CentralCat.{w, u} k ι E} (f : Hom X Y) (g : Hom Y Z) (i : ι) :
    X.central.fn i ⋙ LinearGrayCat.Functor.endMap (f.functor ≫ g.functor) i ≅ Z.central.fn i :=
  CategoryTheory.Functor.isoWhiskerLeft (X.central.fn i)
      (LinearGrayCat.Functor.endMapCompIso f.functor g.functor i) ≪≫
    (CategoryTheory.Functor.associator (X.central.fn i) (f.functor.endMap i)
      (g.functor.endMap i)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (f.compat.iso i) (g.functor.endMap i) ≪≫
    g.compat.iso i

/-- The isomorphisms of a composite carry half-braidings to half-braidings. -/
theorem comp_halfBraiding {X Y Z : CentralCat.{w, u} k ι E} (f : Hom X Y) (g : Hom Y Z) (e : E)
    {i j : ι} (x : X.toGrayCat.hom i j) :
    ((LinearGrayCat.Functor.fn (f.functor ≫ g.functor) i j).map x x).map
          (X.central.halfBraiding e x).hom ≫
        eqToHom (Functor.congr_obj
          (LinearGrayCat.Functor.actLeft_comp_fn (f.functor ≫ g.functor) x) _) ≫
        (Z.toGrayCat.actLeft ((f.functor ≫ g.functor).obj i j x)).map
          ((compIso f g j).hom.app e) =
      eqToHom (Functor.congr_obj
          (LinearGrayCat.Functor.actRight_comp_fn (f.functor ≫ g.functor) x) _) ≫
        (Z.toGrayCat.actRight ((f.functor ≫ g.functor).obj i j x)).map
          ((compIso f g i).hom.app e) ≫
        (Z.central.halfBraiding e ((f.functor ≫ g.functor).obj i j x)).hom := by
  dsimp only [compIso]
  have hf := congrArg ((g.functor.fn i j).map _ _).map (f.compat.halfBraiding e x)
  have hg := g.compat.halfBraiding e (f.functor.obj i j x)
  have hR := Functor.congr_hom
    (g.functor.actRight_comp_fn (f.functor.obj i j x)) ((f.compat.iso i).hom.app e)
  have hL := Functor.congr_hom
    (g.functor.actLeft_comp_fn (f.functor.obj i j x)) ((f.compat.iso j).hom.app e)
  simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at hf hg hR hL
  rw [hR, hL] at hf
  simp only [Category.assoc, eqToHom_trans_assoc] at hf
  dsimp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.isoWhiskerLeft_hom,
    CategoryTheory.Functor.isoWhiskerRight_hom]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp, Functor.map_comp,
    LinearGrayCat.Functor.endMapCompIso, eqToIso.hom, eqToHom_app, eqToHom_map]
  have hF : ((LinearGrayCat.Functor.fn (f.functor ≫ g.functor) i j).map x x).map
      (X.central.halfBraiding e x).hom =
    ((g.functor.fn i j).map _ _).map
      (((f.functor.fn i j).map x x).map (X.central.halfBraiding e x).hom) := rfl
  rw [hF]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hf' := congrArg (fun t => t ≫ eqToHom (Functor.congr_obj
    (g.functor.actLeft_comp_fn (f.functor.obj i j x)) _) ≫
    (Z.toGrayCat.actLeft (g.functor.obj i j (f.functor.obj i j x))).map
      ((g.compat.iso j).hom.app e)) hf
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hf'
  rw [hg] at hf'
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hf'
  exact hf'

/-- The isomorphisms of a composite are monoidal. -/
theorem comp_isMonoidal {X Y Z : CentralCat.{w, u} k ι E} (f : Hom X Y) (g : Hom Y Z) (i : ι) :
    NatTrans.IsMonoidal (compIso f g i).hom := by
  have := f.compat.isMonoidal i
  have := g.compat.isMonoidal i
  dsimp only [compIso, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.isoWhiskerRight_hom]
  infer_instance

/-- The composite of two morphisms. -/
def Hom.comp {X Y Z : CentralCat.{w, u} k ι E} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  functor := f.functor ≫ g.functor
  compat :=
    { iso := compIso f g
      isMonoidal := comp_isMonoidal f g
      halfBraiding := fun e {_ _} x => comp_halfBraiding f g e x }

/-- Linear Gray categories with a central functor from `E` form a category. -/
instance category : Category (CentralCat.{w, u} k ι E) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := Hom.ext' (Category.id_comp _) fun i e => by
    refine heq_of_eq ?_
    exact (Category.id_comp _).trans ((Category.id_comp _).trans
      ((congrArg (· ≫ _) ((LinearGrayCat.Functor.endMap f.functor i).map_id _)).trans
        (Category.id_comp _)))
  comp_id {X Y} f := Hom.ext' (Category.comp_id _) fun i e => by
    refine heq_of_eq ?_
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))
  assoc {W X Y Z} f g h := Hom.ext' (Category.assoc _ _ _) fun i e => by
    refine heq_of_eq ?_
    simp only [Hom.comp, compIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      CategoryTheory.Functor.isoWhiskerLeft_hom, CategoryTheory.Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
      LinearGrayCat.Functor.endMapCompIso, eqToIso.hom, eqToHom_app,
      LinearGrayCat.Functor.endMap_comp_map, Functor.map_comp, eqToHom_map, Category.assoc,
      Category.id_comp]
    simp only [← Category.assoc, eqToHom_trans]
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _).symm)

/-- The isomorphisms of a twist. -/
def twistIso (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) (i : ι) :
    X.central.fn i ⋙ LinearGrayCat.Functor.endMap (𝟙 X.toGrayCat) i ≅ X.central.fn i :=
  ((Hom.id X).compat.iso i) ≪≫ (CategoryTheory.Functor.leftUnitor _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight θ.natIso (X.central.fn i) ≪≫
    CategoryTheory.Functor.leftUnitor _

/-- The isomorphisms of a twist carry half-braidings to half-braidings. -/
theorem twist_halfBraiding (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) (e : E)
    {i j : ι} (x : X.toGrayCat.hom i j) :
    ((LinearGrayCat.Functor.fn (𝟙 X.toGrayCat) i j).map x x).map
          (X.central.halfBraiding e x).hom ≫
        eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actLeft_comp_fn (𝟙 X.toGrayCat) x) _) ≫
        (X.toGrayCat.actLeft x).map ((twistIso θ X j).hom.app e) =
      eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actRight_comp_fn (𝟙 X.toGrayCat) x) _) ≫
        (X.toGrayCat.actRight x).map ((twistIso θ X i).hom.app e) ≫
        (X.central.halfBraiding e x).hom := by
  change (X.central.halfBraiding e x).hom ≫ eqToHom _ ≫
      (X.toGrayCat.actLeft x).map
        (𝟙 _ ≫ 𝟙 _ ≫ (X.central.fn j).map (θ.natIso.hom.app e) ≫ 𝟙 _) =
    eqToHom _ ≫
      (X.toGrayCat.actRight x).map
        (𝟙 _ ≫ 𝟙 _ ≫ (X.central.fn i).map (θ.natIso.hom.app e) ≫ 𝟙 _) ≫
      (X.central.halfBraiding e x).hom
  simp only [Category.comp_id, Category.id_comp]
  exact ((congrArg ((X.central.halfBraiding e x).hom ≫ ·) (Category.id_comp _)).trans
    (X.central.natural_hom (θ.natIso.hom.app e) x).symm).trans (Category.id_comp _).symm

/-- The isomorphisms of a twist are monoidal. -/
theorem twist_isMonoidal (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) (i : ι) :
    NatTrans.IsMonoidal (twistIso θ X i).hom :=
  have h : NatTrans.IsMonoidal ((CategoryTheory.Functor.leftUnitor (X.central.fn i)).inv ≫
      CategoryTheory.Functor.whiskerRight θ.natIso.hom (X.central.fn i) ≫
      (CategoryTheory.Functor.leftUnitor (X.central.fn i)).hom) := inferInstance
  @CategoryTheory.NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Hom.id X).compat.isMonoidal i) h

/-- The morphism given by the identity functor and a monoidal involution of `E`. -/
def Hom.twist (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) : X ⟶ X where
  functor := 𝟙 X.toGrayCat
  compat :=
    { iso := twistIso θ X
      isMonoidal := twist_isMonoidal θ X
      halfBraiding := fun e {_ _} x => twist_halfBraiding θ X e x }

/-- The component of a twist. -/
theorem Hom.twist_app (θ : MonoidalInvolution E) (X : CentralCat.{w, u} k ι E) (i : ι) (e : E) :
    ((Hom.twist θ X).compat.iso i).hom.app e = (X.central.fn i).map (θ.natIso.hom.app e) :=
  (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- A component of a composite morphism. -/
theorem comp_app {X Y Z : CentralCat.{w, u} k ι E} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ι) (e : E) :
    ((f ≫ g).compat.iso i).hom.app e =
      eqToHom (Functor.congr_obj (f.functor.endMap_comp_eq g.functor i) _) ≫
        (g.functor.endMap i).map ((f.compat.iso i).hom.app e) ≫ (g.compat.iso i).hom.app e := by
  change ((Hom.comp f g).compat.iso i).hom.app e = _
  simp [Hom.comp, compIso, LinearGrayCat.Functor.endMapCompIso]

/-- The action of a monoidal involution of `E` on linear Gray categories with a central functor
from `E`: the identity functor with the central functor twisted by the involution. This is the
action by precomposition with the functor from `E` to the central endomorphisms
(`FurtherNotions.CentralEnd.twist_eq_isoWhiskerRight`); every braided autoequivalence of super vector
spaces is the identity in exactly two ways, which differ by the parity
(`ComplementaryLemmas.SuperVectorAutomorphism.exists_isMonoidal_iff_eq_trans_parity`).

See more: dhjnppry-classification-fusion-2 p.9
See more: standard textbooks
Convention: a monoidal automorphism of the identity of `E` acts on central actions of `E` by precomposition, and so on the category of linear Gray categories with one as a natural involution of the identity functor. -/
def twist (θ : MonoidalInvolution E) : IdInvolution (CentralCat.{w, u} k ι E) where
  app := Hom.twist θ
  naturality {X Y} f :=
    Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm) fun i e => by
      refine heq_of_heq_of_eq ?_ rfl
      rw [comp_app, comp_app, Hom.twist_app, Hom.twist_app]
      refine (eqToHom_comp_heq _ _).trans (HEq.trans ?_ (eqToHom_comp_heq _ _).symm)
      refine heq_of_eq ?_
      change (f.compat.iso i).hom.app e ≫ (Y.central.fn i).map (θ.natIso.hom.app e) = _
      exact ((f.compat.iso i).hom.naturality (θ.natIso.hom.app e)).symm
  square X := Hom.ext' (Category.comp_id _) fun i e => by
    refine heq_of_eq ?_
    rw [comp_app, Hom.twist_app]
    refine (Category.id_comp _).trans ?_
    change (X.central.fn i).map (θ.natIso.hom.app e) ≫
      (X.central.fn i).map (θ.natIso.hom.app e) = 𝟙 _
    rw [← Functor.map_comp]
    exact (congrArg _ (θ.toIdInvolution.square e)).trans ((X.central.fn i).map_id e)

/-- The functor on endomorphisms of a unit induced by a composite morphism is the composite. -/
theorem endMap_comp_eq {X Y Z : CentralCat.{w, u} k ι E} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ι) :
    (f ≫ g).functor.endMap i = f.functor.endMap i ⋙ g.functor.endMap i :=
  f.functor.endMap_comp_eq g.functor i

/-- The comparison of the functor on endomorphisms of a unit induced by a composite morphism
with the composite functor. -/
def endMapCompIso {X Y Z : CentralCat.{w, u} k ι E} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ι) :
    (f ≫ g).functor.endMap i ≅ f.functor.endMap i ⋙ g.functor.endMap i :=
  eqToIso (endMap_comp_eq f g i)

instance endMapCompIso_isMonoidal {X Y Z : CentralCat.{w, u} k ι E} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : ι) : NatTrans.IsMonoidal (endMapCompIso f g i).hom :=
  LinearGrayCat.Functor.endMapCompIso_isMonoidal f.functor g.functor i

/-- The functor on endomorphisms of a unit induced by a composite, on a morphism. -/
theorem endMap_comp_map {X Y Z : CentralCat.{w, u} k ι E} (f : X ⟶ Y) (g : Y ⟶ Z) {i : ι}
    {a b : X.toGrayCat.EndUnit i} (η : a ⟶ b) :
    ((f ≫ g).functor.endMap i).map η =
      eqToHom (Functor.congr_obj (endMap_comp_eq f g i) a) ≫
        (g.functor.endMap i).map ((f.functor.endMap i).map η) ≫
        eqToHom (Functor.congr_obj (endMap_comp_eq f g i) b).symm :=
  Functor.congr_hom (endMap_comp_eq f g i) η

end CentralCat

end HigherFusion
