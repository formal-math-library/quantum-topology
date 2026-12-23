import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linear Gray categories

A linear Gray category on a set `ι` of objects has a linear strict 2-category for every pair of
objects, a tensor product that is a strict 2-functor in each variable, strictly associative and
unital, and interchange isomorphisms.  With one object it is a linear Gray monoid, a semistrict
linear monoidal 2-category.

## Main definitions

* `HigherFusion.LinearTwoCat k`: linear strict 2-categories.
* `HigherFusion.LinearTwoFun k f`: a strict linear 2-functor with object map `f`.
* `HigherFusion.LinearGrayCat k ι`: linear Gray categories on the objects `ι`.
* `HigherFusion.LinearGrayCat.Functor D E f`: strict functors with map of objects `f`.
* `HigherFusion.LinearGrayCat.reindex`: the restriction along a map of sets of objects.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k]

/-- A linear strict 2-category over `k`: its categories of 1-morphisms are `k`-linear with
finite-dimensional spaces of morphisms and horizontal composition is bilinear.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.11
See more: standard textbooks
Convention: composition of 1-morphisms is strict, every linear 2-category being equivalent to a strict one; over any field; finite-dimensionality of the spaces of 2-morphisms is part of local linearity. -/
structure LinearTwoCat where
  /-- The objects. -/
  Obj : Type u
  /-- The 1- and 2-morphisms with their compositions. -/
  [bicategory : Bicategory.{u, u} Obj]
  /-- Horizontal composition is strict. -/
  [strict : Bicategory.Strict Obj]
  /-- The 2-morphisms between two 1-morphisms are added. -/
  [preadditive : ∀ a b : Obj, Preadditive (a ⟶ b)]
  /-- The 2-morphisms are multiplied by scalars. -/
  [linear : ∀ a b : Obj, Linear k (a ⟶ b)]
  /-- Both compositions are bilinear. -/
  [locallyLinear : LocallyLinear k Obj]

namespace LinearTwoCat

instance instBicategory (B : LinearTwoCat.{w, u} k) : Bicategory.{u, u} B.Obj := B.bicategory

instance instStrict (B : LinearTwoCat.{w, u} k) : Bicategory.Strict B.Obj := B.strict

instance instPreadditive (B : LinearTwoCat.{w, u} k) (a b : B.Obj) : Preadditive (a ⟶ b) :=
  B.preadditive a b

instance instLinear (B : LinearTwoCat.{w, u} k) (a b : B.Obj) : Linear k (a ⟶ b) :=
  B.linear a b

instance instLocallyLinear (B : LinearTwoCat.{w, u} k) : LocallyLinear k B.Obj := B.locallyLinear

instance : CoeSort (LinearTwoCat.{w, u} k) (Type u) := ⟨Obj⟩

end LinearTwoCat

variable {k}

/-- A strict linear 2-functor between strict linear 2-categories with object map `f`: linear
functors on the categories of 1-morphisms that preserve identities, composition and both
whiskerings.  Such are the functors `A ⊠ -` and `- ⊠ A` of Definition 2.1.1, D3, made linear as
in Definition 2.1.3.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.36
See more: douglas-reutter-fusion-2-categories-4-manifolds p.37
Convention: the strict 2-functors of D3 (identities and composites preserved on the nose), linear on hom categories; pseudofunctors are not meant; over any field, the map of objects a parameter. -/
structure LinearTwoFun (B C : LinearTwoCat.{w, u} k) (f : B → C) where
  /-- The functors on the categories of 1-morphisms. -/
  map (x y : B) : (x ⟶ y) ⥤ (f x ⟶ f y)
  /-- They are linear. -/
  linear (x y : B) : (map x y).Additive ∧ (map x y).Linear k
  /-- Identity 1-morphisms are preserved. -/
  map_id (x : B) : (map x x).obj (𝟙 x) = 𝟙 (f x)
  /-- Composites of 1-morphisms are preserved. -/
  map_comp {x y z : B} (p : x ⟶ y) (q : y ⟶ z) :
    (map x z).obj (p ≫ q) = (map x y).obj p ≫ (map y z).obj q
  /-- Left whiskering is preserved. -/
  map_whiskerLeft {x y z : B} (p : x ⟶ y) {q q' : y ⟶ z} (θ : q ⟶ q') :
    (map x z).map (p ◁ θ) = eqToHom (map_comp p q) ≫
      ((map x y).obj p ◁ (map y z).map θ) ≫ eqToHom (map_comp p q').symm
  /-- Right whiskering is preserved. -/
  map_whiskerRight {x y z : B} {p p' : x ⟶ y} (η : p ⟶ p') (q : y ⟶ z) :
    (map x z).map (η ▷ q) = eqToHom (map_comp p q) ≫
      ((map x y).map η ▷ (map y z).obj q) ≫ eqToHom (map_comp p' q).symm

namespace LinearTwoFun

/-- The identity 2-functor. -/
protected def id (B : LinearTwoCat.{w, u} k) : LinearTwoFun B B id where
  map _ _ := 𝟭 _
  linear _ _ := ⟨inferInstance, inferInstance⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ := by simp
  map_whiskerRight _ _ := by simp

/-- The composite of two strict linear 2-functors. -/
def comp {B C D : LinearTwoCat.{w, u} k} {f : B → C} {g : C → D} (F : LinearTwoFun B C f)
    (G : LinearTwoFun C D g) : LinearTwoFun B D (g ∘ f) where
  map x y := F.map x y ⋙ G.map (f x) (f y)
  linear x y := by
    have := (F.linear x y).1
    have := (F.linear x y).2
    have := (G.linear (f x) (f y)).1
    have := (G.linear (f x) (f y)).2
    exact ⟨inferInstance, inferInstance⟩
  map_id x := (congrArg (G.map _ _).obj (F.map_id x)).trans (G.map_id _)
  map_comp p q := (congrArg (G.map _ _).obj (F.map_comp p q)).trans (G.map_comp _ _)
  map_whiskerLeft p q q' θ := by
    simp only [Functor.comp_obj, Functor.comp_map, F.map_whiskerLeft, Functor.map_comp,
      eqToHom_map, G.map_whiskerLeft, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  map_whiskerRight η q := by
    simp only [Functor.comp_obj, Functor.comp_map, F.map_whiskerRight, Functor.map_comp,
      eqToHom_map, G.map_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Equal functors after transporting the endpoints stay equal after applying a 2-functor. -/
theorem heq_comp {B C : LinearTwoCat.{w, u} k} {f : B → C} (G : LinearTwoFun B C f)
    {A : Type*} [Category A] {x y x' y' : B} {P : A ⥤ (x ⟶ y)} {P' : A ⥤ (x' ⟶ y')}
    (hx : x = x') (hy : y = y') (h : HEq P P') :
    HEq (P ⋙ G.map x y) (P' ⋙ G.map x' y') := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

/-- A 2-functor carries equal 2-cells, up to transport, to equal 2-cells. -/
theorem heq_map {B C : LinearTwoCat.{w, u} k} {f : B → C} (G : LinearTwoFun B C f)
    {x y x' y' : B} {p q : x ⟶ y} {p' q' : x' ⟶ y'} {η : p ⟶ q} {η' : p' ⟶ q'}
    (hx : x = x') (hy : y = y') (hp : HEq p p') (hq : HEq q q') (h : HEq η η') :
    HEq ((G.map x y).map η) ((G.map x' y').map η') := by
  subst hx; subst hy; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq h; rfl

end LinearTwoFun

variable (k)

/-- A *linear Gray category* on the set of objects `ι`: a linear strict 2-category `hom i j`
for any two objects, units, a tensor product `hom i j × hom j l → hom i l` that is a strict
linear 2-functor in each variable, strictly associative and unital, and interchange isomorphisms
`(f ⊗ 1) ≫ (1 ⊗ g) ≅ (1 ⊗ g) ≫ (f ⊗ 1)`, natural and compatible with composition and with the
tensor product.  With one object it is a linear Gray monoid.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37
See more: standard textbooks
Convention: the semistrict model of linear monoidal 2-categories and of tricategories with a fixed set of objects, every one being equivalent to one of these by the coherence theorem; the composite through `j` of `x : hom i j` and `y : hom j l` is written `x ⊗ y`. -/
structure LinearGrayCat (ι : Type) where
  /-- The 2-category of morphisms from `i` to `j`. -/
  hom (i j : ι) : LinearTwoCat.{w, u} k
  /-- The unit of an object. -/
  unit (i : ι) : hom i i
  /-- The tensor product of objects. -/
  tensor {i j l : ι} : hom i j → hom j l → hom i l
  /-- The tensor product is associative. -/
  tensor_assoc {i j l m : ι} (a : hom i j) (b : hom j l) (c : hom l m) :
    tensor (tensor a b) c = tensor a (tensor b c)
  /-- The unit is a left unit. -/
  unit_tensor {i j : ι} (a : hom i j) : tensor (unit i) a = a
  /-- The unit is a right unit. -/
  tensor_unit {i j : ι} (a : hom i j) : tensor a (unit j) = a
  /-- Tensoring on the left with an object. -/
  left {i j l : ι} (a : hom i j) : LinearTwoFun (hom j l) (hom i l) (tensor a)
  /-- Tensoring on the right with an object. -/
  right {i j l : ι} (b : hom j l) : LinearTwoFun (hom i j) (hom i l) (fun a => tensor a b)
  /-- Tensoring on the left with the unit changes nothing. -/
  left_unit {i j : ι} (x y : hom i j) : HEq ((left (unit i)).map x y) (𝟭 (x ⟶ y))
  /-- Tensoring on the right with the unit changes nothing. -/
  right_unit {i j : ι} (x y : hom i j) : HEq ((right (unit j)).map x y) (𝟭 (x ⟶ y))
  /-- Tensoring on the left is associative. -/
  left_tensor {i j l m : ι} (a : hom i j) (b : hom j l) (x y : hom l m) :
    HEq ((left b).map x y ⋙ (left a).map _ _) ((left (tensor a b)).map x y)
  /-- Tensoring on the right is associative. -/
  right_tensor {i j l m : ι} (a : hom j l) (b : hom l m) (x y : hom i j) :
    HEq ((right a).map x y ⋙ (right b).map _ _) ((right (tensor a b)).map x y)
  /-- Tensoring on the left commutes with tensoring on the right. -/
  left_right {i j l m : ι} (a : hom i j) (b : hom l m) (x y : hom j l) :
    HEq ((right b).map x y ⋙ (left a).map _ _) ((left a).map x y ⋙ (right b).map _ _)
  /-- The interchange isomorphism. -/
  interchange {i j l : ι} {a a' : hom i j} {b b' : hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    ((right b).map a a').obj f ≫ ((left a').map b b').obj g ≅
      ((left a).map b b').obj g ≫ ((right b').map a a').obj f
  /-- The interchange is natural in the first 1-morphism. -/
  interchange_natural_left {i j l : ι} {a a' : hom i j} {b b' : hom j l} {f f' : a ⟶ a'}
    (η : f ⟶ f') (g : b ⟶ b') :
    (((right b).map a a').map η ▷ ((left a').map b b').obj g) ≫ (interchange f' g).hom =
      (interchange f g).hom ≫ (((left a).map b b').obj g ◁ ((right b').map a a').map η)
  /-- The interchange is natural in the second 1-morphism. -/
  interchange_natural_right {i j l : ι} {a a' : hom i j} {b b' : hom j l} (f : a ⟶ a')
    {g g' : b ⟶ b'} (θ : g ⟶ g') :
    (((right b).map a a').obj f ◁ ((left a').map b b').map θ) ≫ (interchange f g').hom =
      (interchange f g).hom ≫ (((left a).map b b').map θ ▷ ((right b').map a a').obj f)
  /-- The interchange respects composition of the first 1-morphisms. -/
  interchange_comp_left {i j l : ι} {a a' a'' : hom i j} {b b' : hom j l} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') :
    (interchange (f ≫ f') g).hom = eqToHom (by rw [(right b).map_comp]) ≫ (α_ _ _ _).hom ≫
      (((right b).map a a').obj f ◁ (interchange f' g).hom) ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ ((right b').map a' a'').obj f') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [(right b').map_comp])
  /-- The interchange respects composition of the second 1-morphisms. -/
  interchange_comp_right {i j l : ι} {a a' : hom i j} {b b' b'' : hom j l} (f : a ⟶ a')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    (interchange f (g ≫ g')).hom = eqToHom (by rw [(left a').map_comp]) ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ ((left a').map b' b'').obj g') ≫ (α_ _ _ _).hom ≫
      (((left a).map b b').obj g ◁ (interchange f g').hom) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [(left a).map_comp])
  /-- The interchange is carried to an interchange by tensoring on the left. -/
  left_interchange {h i j l : ι} (c : hom h i) {a a' : hom i j} {b b' : hom j l}
    (f : a ⟶ a') (g : b ⟶ b') :
    HEq (((left c).map _ _).map (interchange f g).hom)
      (interchange (((left c).map a a').obj f) g).hom
  /-- The interchange is carried to an interchange by tensoring on the right. -/
  right_interchange {i j l m : ι} (c : hom l m) {a a' : hom i j} {b b' : hom j l}
    (f : a ⟶ a') (g : b ⟶ b') :
    HEq (((right c).map _ _).map (interchange f g).hom)
      (interchange f (((right c).map b b').obj g)).hom
  /-- An object in the middle may be tensored onto either side of an interchange. -/
  middle_interchange {h i j l : ι} (c : hom i j) {a a' : hom h i} {b b' : hom j l}
    (f : a ⟶ a') (g : b ⟶ b') :
    HEq (interchange (((right c).map a a').obj f) g).hom
      (interchange f (((left c).map b b').obj g)).hom

namespace LinearGrayCat

variable {k} {ι ι' : Type}

/-- A strict functor of linear Gray categories with map of objects `f : ι → ι'`: strict linear
2-functors from `D.hom i j` to `E.hom (f i) (f j)` that preserve units, tensor products and
interchange.  For one object it is a strict linear monoidal 2-functor of linear monoidal
2-categories, whose map of objects is `obj`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.21
See more: standard textbooks
Convention: the map of objects `F₀` is the parameter `f`, as for `LinearTwoFun`, the identity when omitted between categories on one set of objects; over any field. -/
structure Functor (D : LinearGrayCat.{w, u} k ι) (E : LinearGrayCat.{w, u} k ι')
    (f : ι → ι' := by exact fun i => i) where
  /-- The map of objects of the 2-categories of morphisms. -/
  obj (i j : ι) : D.hom i j → E.hom (f i) (f j)
  /-- The 2-functors. -/
  fn (i j : ι) : LinearTwoFun (D.hom i j) (E.hom (f i) (f j)) (obj i j)
  /-- Units are preserved. -/
  obj_unit (i : ι) : obj i i (D.unit i) = E.unit (f i)
  /-- Tensor products are preserved. -/
  obj_tensor {i j l : ι} (a : D.hom i j) (b : D.hom j l) :
    obj i l (D.tensor a b) = E.tensor (obj i j a) (obj j l b)
  /-- Left tensoring is preserved. -/
  fn_left {i j l : ι} (a : D.hom i j) (x y : D.hom j l) :
    HEq ((D.left a).map x y ⋙ (fn i l).map _ _)
      ((fn j l).map x y ⋙ (E.left (obj i j a)).map _ _)
  /-- Right tensoring is preserved. -/
  fn_right {i j l : ι} (b : D.hom j l) (x y : D.hom i j) :
    HEq ((D.right b).map x y ⋙ (fn i l).map _ _)
      ((fn i j).map x y ⋙ (E.right (obj j l b)).map _ _)
  /-- Interchange is preserved. -/
  fn_interchange {i j l : ι} {a a' : D.hom i j} {b b' : D.hom j l} (p : a ⟶ a') (q : b ⟶ b') :
    HEq (((fn i l).map _ _).map (D.interchange p q).hom)
      (E.interchange (((fn i j).map a a').obj p) (((fn j l).map b b').obj q)).hom

namespace Functor

/-- The identity functor. -/
protected def id (D : LinearGrayCat.{w, u} k ι) : Functor D D where
  obj _ _ := id
  fn _ _ := LinearTwoFun.id _
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

variable {ι'' : Type} {D : LinearGrayCat.{w, u} k ι} {E : LinearGrayCat.{w, u} k ι'}
  {F : LinearGrayCat.{w, u} k ι''} {f : ι → ι'} {g : ι' → ι''}

private theorem heq_whisker {B : LinearTwoCat.{w, u} k} {A A' : Type*} [Category A] [Category A']
    {x y x' y' : B} (P : A ⥤ A') {Q : A' ⥤ (x ⟶ y)} {Q' : A' ⥤ (x' ⟶ y')} (hx : x = x')
    (hy : y = y') (h : HEq Q Q') : HEq (P ⋙ Q) (P ⋙ Q') := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

private theorem heq_obj {B : LinearTwoCat.{w, u} k} {A : Type*} [Category A]
    {x y x' y' : B} {Q : A ⥤ (x ⟶ y)} {Q' : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y')
    (h : HEq Q Q') (a : A) : HEq (Q.obj a) (Q'.obj a) := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

private theorem heq_comp_hom {B : LinearTwoCat.{w, u} k} {x y z x' y' z' : B} {p : x ⟶ y}
    {q : y ⟶ z} {p' : x' ⟶ y'} {q' : y' ⟶ z'} (hx : x = x') (hy : y = y') (hz : z = z')
    (hp : HEq p p') (hq : HEq q q') : HEq (p ≫ q) (p' ≫ q') := by
  subst hx; subst hy; subst hz; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq; rfl

/-- The composite of two functors. -/
def comp (Φ : Functor D E f) (Ψ : Functor E F g) : Functor D F (fun i => g (f i)) where
  obj i j := Ψ.obj (f i) (f j) ∘ Φ.obj i j
  fn i j := (Φ.fn i j).comp (Ψ.fn (f i) (f j))
  obj_unit i := (congrArg (Ψ.obj (f i) (f i)) (Φ.obj_unit i)).trans (Ψ.obj_unit (f i))
  obj_tensor a b := (congrArg (Ψ.obj _ _) (Φ.obj_tensor a b)).trans (Ψ.obj_tensor _ _)
  fn_left {i j l} a x y :=
    ((Ψ.fn (f i) (f l)).heq_comp (Φ.obj_tensor a x) (Φ.obj_tensor a y) (Φ.fn_left a x y)).trans
      (heq_whisker ((Φ.fn j l).map x y) (Ψ.obj_tensor _ _) (Ψ.obj_tensor _ _)
        (Ψ.fn_left (Φ.obj i j a) (Φ.obj j l x) (Φ.obj j l y)))
  fn_right {i j l} b x y :=
    ((Ψ.fn (f i) (f l)).heq_comp (Φ.obj_tensor x b) (Φ.obj_tensor y b) (Φ.fn_right b x y)).trans
      (heq_whisker ((Φ.fn i j).map x y) (Ψ.obj_tensor _ _) (Ψ.obj_tensor _ _)
        (Ψ.fn_right (Φ.obj j l b) (Φ.obj i j x) (Φ.obj i j y)))
  fn_interchange {i j l a a' b b'} p q := by
    refine ((Ψ.fn (f i) (f l)).heq_map (Φ.obj_tensor a b) (Φ.obj_tensor a' b') ?_ ?_
      (Φ.fn_interchange p q)).trans (Ψ.fn_interchange _ _)
    · rw [(Φ.fn i l).map_comp]
      exact heq_comp_hom (Φ.obj_tensor a b) (Φ.obj_tensor a' b) (Φ.obj_tensor a' b')
        (heq_obj (Φ.obj_tensor a b) (Φ.obj_tensor a' b) (Φ.fn_right b a a') p)
        (heq_obj (Φ.obj_tensor a' b) (Φ.obj_tensor a' b') (Φ.fn_left a' b b') q)
    · rw [(Φ.fn i l).map_comp]
      exact heq_comp_hom (Φ.obj_tensor a b) (Φ.obj_tensor a b') (Φ.obj_tensor a' b')
        (heq_obj (Φ.obj_tensor a b) (Φ.obj_tensor a b') (Φ.fn_left a b b') q)
        (heq_obj (Φ.obj_tensor a b') (Φ.obj_tensor a' b') (Φ.fn_right b' a a') p)

end Functor

/-- Linear Gray categories on a fixed set of objects and strict functors form a category. -/
instance category : Category (LinearGrayCat.{w, u} k ι) where
  Hom D E := Functor D E
  id := Functor.id
  comp := Functor.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The restriction of a linear Gray category along a map `f` of sets of objects: the
2-category of morphisms from `a` to `b` is the one from `f a` to `f b`. -/
def reindex (f : ι' → ι) (D : LinearGrayCat.{w, u} k ι) : LinearGrayCat.{w, u} k ι' where
  hom a b := D.hom (f a) (f b)
  unit a := D.unit (f a)
  tensor := D.tensor
  tensor_assoc := D.tensor_assoc
  unit_tensor := D.unit_tensor
  tensor_unit := D.tensor_unit
  left := D.left
  right := D.right
  left_unit := D.left_unit
  right_unit := D.right_unit
  left_tensor := D.left_tensor
  right_tensor := D.right_tensor
  left_right := D.left_right
  interchange := D.interchange
  interchange_natural_left := D.interchange_natural_left
  interchange_natural_right := D.interchange_natural_right
  interchange_comp_left := D.interchange_comp_left
  interchange_comp_right := D.interchange_comp_right
  left_interchange := D.left_interchange
  right_interchange := D.right_interchange
  middle_interchange := D.middle_interchange

/-- Restriction along `f` is a functor. -/
def reindexFunctor (f : ι' → ι) :
    LinearGrayCat.{w, u} k ι ⥤ LinearGrayCat.{w, u} k ι' where
  obj := reindex f
  map Φ :=
    { obj := fun a b => Φ.obj (f a) (f b)
      fn := fun a b => Φ.fn (f a) (f b)
      obj_unit := fun a => Φ.obj_unit (f a)
      obj_tensor := Φ.obj_tensor
      fn_left := Φ.fn_left
      fn_right := Φ.fn_right
      fn_interchange := Φ.fn_interchange }
  map_id _ := rfl
  map_comp _ _ := rfl

end LinearGrayCat

end HigherFusion
