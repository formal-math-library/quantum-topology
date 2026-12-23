import Canon.HigherFusion.FusionTwo.Classification.EndUnit
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The actions of the endomorphisms of units, and their maps

The endomorphisms of the unit of an object of a linear Gray category act on the endomorphisms of
each 1-morphism from both sides, and strict functors induce functors between them.

## Main definitions

* `HigherFusion.LinearGrayCat.actLeft`, `actRight`: the two actions on `x ⟶ x`.
* `HigherFusion.LinearGrayCat.Functor.endMap`: the functor on endomorphisms of units induced by a
  strict functor.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion

variable {k : Type w} [Field k]

namespace LinearTwoCat

variable {B C : LinearTwoCat.{w, u} k}

/-- The identification of the endomorphisms of equal objects. -/
def castEnd {a b : B} (h : a = b) : (a ⟶ a) ⥤ (b ⟶ b) := by
  subst h; exact 𝟭 _

/-- The identification does not change a 1-morphism. -/
theorem castEnd_obj_heq {a b : B} (h : a = b) (p : a ⟶ a) : HEq ((castEnd h).obj p) p := by
  subst h; rfl

/-- The identification does not change a 2-morphism. -/
theorem castEnd_map_heq {a b : B} (h : a = b) {p q : a ⟶ a} (η : p ⟶ q) :
    HEq ((castEnd h).map η) η := by
  subst h; rfl

instance castEnd_additive {a b : B} (h : a = b) : (castEnd h).Additive := by
  subst h; exact inferInstanceAs (𝟭 (a ⟶ a)).Additive

instance castEnd_linear {a b : B} (h : a = b) : (castEnd h).Linear k := by
  subst h; exact inferInstanceAs ((𝟭 (a ⟶ a)).Linear k)

/-- The identification preserves the identity 1-morphism. -/
theorem castEnd_id {a b : B} (h : a = b) : (castEnd h).obj (𝟙 a) = 𝟙 b := by
  subst h; rfl

/-- The identification preserves composition. -/
theorem castEnd_comp {a b : B} (h : a = b) (p q : a ⟶ a) :
    (castEnd h).obj (p ≫ q) = (castEnd h).obj p ≫ (castEnd h).obj q := by
  subst h; rfl

/-- A square `p ≫ q ≅ q ≫ r` moved along equalities of objects. -/
def castSquare {a b a' b' : B} (ha : a = a') (hb : b = b') {p : a ⟶ a} {q : a ⟶ b}
    {r : b ⟶ b} (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) :
    (castEnd ha).obj p ≫ f ≅ f ≫ (castEnd hb).obj r := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; exact e

/-- A moved square is the square. -/
theorem castSquare_hom_heq {a b a' b' : B} (ha : a = a') (hb : b = b') {p : a ⟶ a}
    {q : a ⟶ b} {r : b ⟶ b} (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) :
    HEq (castSquare ha hb e hf).hom e.hom := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; rfl

/-- The values of equal functors are equal, up to transport. -/
theorem heq_obj {A : Type*} [Category A] {x y x' y' : B} {Q : A ⥤ (x ⟶ y)}
    {Q' : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : HEq Q Q') (a : A) :
    HEq (Q.obj a) (Q'.obj a) := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

/-- A 2-functor carries a transported 1-morphism to the transported value. -/
theorem map_obj_heq {f : B → C} (F : LinearTwoFun B C f) {x y x' y' : B} {p : x ⟶ y}
    {p' : x' ⟶ y'} (hx : x = x') (hy : y = y') (h : HEq p p') :
    HEq ((F.map x y).obj p) ((F.map x' y').obj p') := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

end LinearTwoCat

namespace LinearTwoCat

variable {B : LinearTwoCat.{w, u} k}

/-- Isomorphisms with equal underlying morphisms have equal inverses, up to transport. -/
theorem heq_iso_inv {x y x' y' : B} {p q : x ⟶ y} {p' q' : x' ⟶ y'} (e : p ≅ q) (e' : p' ≅ q')
    (hx : x = x') (hy : y = y') (hp : HEq p p') (hq : HEq q q') (h : HEq e.hom e'.hom) :
    HEq e.inv e'.inv := by
  subst hx; subst hy; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq
  obtain rfl := Iso.ext (eq_of_heq h); rfl

/-- Following a functor by an identification does not change it. -/
theorem comp_castEnd_heq {A : Type*} [Category A] {a b : B} (h : a = b) (P : A ⥤ (a ⟶ a)) :
    HEq (P ⋙ castEnd h) P := by
  subst h; rfl

/-- Preceding equal functors by the same functor gives equal functors. -/
theorem heq_precomp {A A' : Type*} [Category A] [Category A'] {x y x' y' : B} (P : A ⥤ A')
    {Q : A' ⥤ (x ⟶ y)} {Q' : A' ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : HEq Q Q') :
    HEq (P ⋙ Q) (P ⋙ Q') := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

/-- Composites of equal 1-morphisms are equal, up to transport. -/
theorem heq_comp {x y z x' y' z' : B} {p : x ⟶ y} {q : y ⟶ z} {p' : x' ⟶ y'} {q' : y' ⟶ z'}
    (hx : x = x') (hy : y = y') (hz : z = z') (hp : HEq p p') (hq : HEq q q') :
    HEq (p ≫ q) (p' ≫ q') := by
  subst hx; subst hy; subst hz; obtain rfl := eq_of_heq hp; obtain rfl := eq_of_heq hq; rfl

end LinearTwoCat

open LinearTwoCat

namespace LinearGrayCat

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι)

instance endUnitMonoidalPreadditive (i : ι) : MonoidalPreadditive (D.EndUnit i) where
  whiskerLeft_zero {f g h} := by
    have h' := LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ h)
    simpa using h'
  zero_whiskerRight {f g h} := by
    have h' := LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : g ⟶ h) f
    simpa using h'
  whiskerLeft_add η θ := LocallyLinear.whiskerLeft_add (k := k) _ η θ
  add_whiskerRight η θ := LocallyLinear.add_whiskerRight (k := k) η θ _

instance endUnitMonoidalLinear (i : ι) : MonoidalLinear k (D.EndUnit i) where
  whiskerLeft_smul f {_ _} r η := LocallyLinear.whiskerLeft_smul (k := k) f r η
  smul_whiskerRight r {_ _} η f := LocallyLinear.smul_whiskerRight (k := k) r η f

/-- The action `z ↦ x ⊗ z` of the endomorphisms of the unit of the target on those of a
1-morphism. -/
def actLeft {i j : ι} (x : D.hom i j) : D.EndUnit j ⥤ (x ⟶ x) :=
  (D.left x).map _ _ ⋙ castEnd (D.tensor_unit x)

/-- The action `z ↦ z ⊗ x` of the endomorphisms of the unit of the source on those of a
1-morphism. -/
def actRight {i j : ι} (x : D.hom i j) : D.EndUnit i ⥤ (x ⟶ x) :=
  (D.right x).map _ _ ⋙ castEnd (D.unit_tensor x)

/-- Equal data have equal interchanges, up to transport. -/
theorem interchange_heq {i j l : ι} {a a' c c' : D.hom i j} {b b' d d' : D.hom j l}
    {f : a ⟶ a'} {g : b ⟶ b'} {f' : c ⟶ c'} {g' : d ⟶ d'} (ha : a = c) (ha' : a' = c')
    (hb : b = d) (hb' : b' = d') (hf : HEq f f') (hg : HEq g g') :
    HEq (D.interchange f g).hom (D.interchange f' g').hom := by
  subst ha; subst ha'; subst hb; subst hb'
  obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; rfl

/-- The exchange of `z ⊗ x` with a 2-morphism `f : x ⟶ y`. -/
def swapRight {i j : ι} {x y : D.hom i j} (z : D.EndUnit i) (f : x ⟶ y) :
    (D.actRight x).obj z ≫ f ≅ f ≫ (D.actRight y).obj z :=
  castSquare (D.unit_tensor x) (D.unit_tensor y) (D.interchange z f)
    (heq_obj (D.unit_tensor x) (D.unit_tensor y) (D.left_unit x y) f)

/-- The exchange of `x ⊗ z` with a 2-morphism `f : x ⟶ y`. -/
def swapLeft {i j : ι} {x y : D.hom i j} (z : D.EndUnit j) (f : x ⟶ y) :
    (D.actLeft x).obj z ≫ f ≅ f ≫ (D.actLeft y).obj z :=
  castSquare (D.tensor_unit x) (D.tensor_unit y) (D.interchange f z).symm
    (heq_obj (D.tensor_unit x) (D.tensor_unit y) (D.right_unit x y) f)

/-- The left action of a composite is the composite of the left actions. -/
theorem actLeft_comp {i j : ι} (x : D.hom i j) (z z' : D.EndUnit j) :
    (D.actLeft x).obj (z ≫ z') = (D.actLeft x).obj z ≫ (D.actLeft x).obj z' :=
  (congrArg (castEnd (D.tensor_unit x)).obj ((D.left x).map_comp z z')).trans
    (castEnd_comp _ _ _)

/-- The right action of a composite is the composite of the right actions. -/
theorem actRight_comp {i j : ι} (x : D.hom i j) (z z' : D.EndUnit i) :
    (D.actRight x).obj (z ≫ z') = (D.actRight x).obj z ≫ (D.actRight x).obj z' :=
  (congrArg (castEnd (D.unit_tensor x)).obj ((D.right x).map_comp z z')).trans
    (castEnd_comp _ _ _)

/-- Acting on the right of `x ⊗ y` is acting on the right of `x`, then tensoring with `y`. -/
theorem actRight_tensor {i j l : ι} (x : D.hom i j) (y : D.hom j l) (z : D.EndUnit i) :
    (D.actRight (D.tensor x y)).obj z = ((D.right y).map x x).obj ((D.actRight x).obj z) := by
  refine eq_of_heq ((castEnd_obj_heq _ _).trans ?_)
  refine HEq.trans ?_ (map_obj_heq (D.right y) (D.unit_tensor x) (D.unit_tensor x)
    (castEnd_obj_heq _ _).symm)
  exact (heq_obj (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _)
    (D.right_tensor x y (D.unit i) (D.unit i)) z).symm

/-- Acting in the middle of `x ⊗ y` can be read in `x` or in `y`. -/
theorem act_middle {i j l : ι} (x : D.hom i j) (y : D.hom j l) (z : D.EndUnit j) :
    ((D.right y).map x x).obj ((D.actLeft x).obj z) =
      ((D.left x).map y y).obj ((D.actRight y).obj z) := by
  refine eq_of_heq ((map_obj_heq (D.right y) (D.tensor_unit x).symm (D.tensor_unit x).symm
    (castEnd_obj_heq _ _)).trans ?_)
  refine HEq.trans ?_ (map_obj_heq (D.left x) (D.unit_tensor y) (D.unit_tensor y)
    (castEnd_obj_heq _ _).symm)
  exact (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
    (D.left_right x y (D.unit j) (D.unit j)) z).symm

/-- Acting on the left of `x ⊗ y` is acting on the left of `y`, then tensoring with `x`. -/
theorem actLeft_tensor {i j l : ι} (x : D.hom i j) (y : D.hom j l) (z : D.EndUnit l) :
    (D.actLeft (D.tensor x y)).obj z = ((D.left x).map y y).obj ((D.actLeft y).obj z) := by
  refine eq_of_heq ((castEnd_obj_heq _ _).trans ?_)
  refine HEq.trans ?_ (map_obj_heq (D.left x) (D.tensor_unit y) (D.tensor_unit y)
    (castEnd_obj_heq _ _).symm)
  exact (heq_obj (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm
    (D.left_tensor x y (D.unit l) (D.unit l)) z).symm

namespace Functor

variable {ι' ι'' : Type} {D} {E : LinearGrayCat.{w, u} k ι'} {F : LinearGrayCat.{w, u} k ι''}
  {f : ι → ι'} {g : ι' → ι''}

/-- The functor that a strict functor induces on the endomorphisms of a unit, `Ω Φ`.

See more: dhjnppry-classification-fusion-2 p.9
See more: standard textbooks
Convention: `Ω` is functorial, so this is the functor of the underlying categories of the braided categories `EndUnit`; it is linear and braided monoidal with identity coherence cells (`endMapBraided`). -/
def endMap (Φ : Functor D E f) (i : ι) : D.EndUnit i ⥤ E.EndUnit (f i) :=
  (Φ.fn i i).map _ _ ⋙ castEnd (Φ.obj_unit i)

/-- The induced functor preserves the identity 1-morphism of the unit. -/
theorem endMap_id (Φ : Functor D E f) (i : ι) :
    (Φ.endMap i).obj (𝟙 (D.unit i)) = 𝟙 (E.unit (f i)) :=
  (congrArg (castEnd (Φ.obj_unit i)).obj ((Φ.fn i i).map_id _)).trans (castEnd_id _)

/-- The induced functor preserves composites. -/
theorem endMap_comp (Φ : Functor D E f) (i : ι) (z z' : D.EndUnit i) :
    (Φ.endMap i).obj (z ≫ z') = (Φ.endMap i).obj z ≫ (Φ.endMap i).obj z' :=
  (congrArg (castEnd (Φ.obj_unit i)).obj ((Φ.fn i i).map_comp z z')).trans (castEnd_comp _ _ _)

/-- The induced functor preserves left whiskering. -/
theorem endMap_whiskerLeft (Φ : Functor D E f) (i : ι) (z : D.EndUnit i) {z' z'' : D.EndUnit i}
    (η : z' ⟶ z'') :
    (Φ.endMap i).map (z ◁ η) = eqToHom (Φ.endMap_comp i z z') ≫
      ((Φ.endMap i).obj z ◁ (Φ.endMap i).map η) ≫ eqToHom (Φ.endMap_comp i z z'').symm := by
  have key : ∀ {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) {p q q' : a ⟶ a} (θ : q ⟶ q'),
      (castEnd h).map (p ◁ θ) = eqToHom (castEnd_comp h p q) ≫
        ((castEnd h).obj p ◁ (castEnd h).map θ) ≫ eqToHom (castEnd_comp h p q').symm := by
    intro B a b h p q q' θ
    subst h
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  simp only [endMap, Functor.comp_obj, Functor.comp_map, (Φ.fn i i).map_whiskerLeft,
    Functor.map_comp, eqToHom_map, key, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The induced functor preserves right whiskering. -/
theorem endMap_whiskerRight (Φ : Functor D E f) (i : ι) {z z' : D.EndUnit i} (η : z ⟶ z')
    (z'' : D.EndUnit i) :
    (Φ.endMap i).map (η ▷ z'') = eqToHom (Φ.endMap_comp i z z'') ≫
      ((Φ.endMap i).map η ▷ (Φ.endMap i).obj z'') ≫ eqToHom (Φ.endMap_comp i z' z'').symm := by
  have key : ∀ {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) {p p' q : a ⟶ a} (θ : p ⟶ p'),
      (castEnd h).map (θ ▷ q) = eqToHom (castEnd_comp h p q) ≫
        ((castEnd h).map θ ▷ (castEnd h).obj q) ≫ eqToHom (castEnd_comp h p' q).symm := by
    intro B a b h p p' q θ
    subst h
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  simp only [endMap, Functor.comp_obj, Functor.comp_map, (Φ.fn i i).map_whiskerRight,
    Functor.map_comp, eqToHom_map, key, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The induced functor of a composite is the composite of the induced functors. -/
theorem endMap_comp_eq (Φ : Functor D E f) (Ψ : Functor E F g) (i : ι) :
    (Φ.comp Ψ).endMap i = Φ.endMap i ⋙ Ψ.endMap (f i) := by
  apply eq_of_heq
  refine (comp_castEnd_heq ((Φ.comp Ψ).obj_unit i) _).trans ?_
  refine HEq.trans ?_ (comp_castEnd_heq (Ψ.obj_unit (f i))
    (Φ.endMap i ⋙ (Ψ.fn (f i) (f i)).map _ _)).symm
  exact ((Ψ.fn (f i) (f i)).heq_comp (Φ.obj_unit i).symm (Φ.obj_unit i).symm
    (comp_castEnd_heq (Φ.obj_unit i) _)).symm

/-- A strict functor commutes with the right action of the endomorphisms of a unit. -/
theorem actRight_comp_fn (Φ : Functor D E f) {i j : ι} (x : D.hom i j) :
    D.actRight x ⋙ (Φ.fn i j).map x x = Φ.endMap i ⋙ E.actRight (Φ.obj i j x) := by
  apply eq_of_heq
  refine ((Φ.fn i j).heq_comp (D.unit_tensor x).symm (D.unit_tensor x).symm
    (comp_castEnd_heq (D.unit_tensor x) _)).trans ?_
  refine HEq.trans ?_ (comp_castEnd_heq (E.unit_tensor _)
    (Φ.endMap i ⋙ (E.right (Φ.obj i j x)).map _ _)).symm
  exact (Φ.fn_right x (D.unit i) (D.unit i)).trans
    ((E.right (Φ.obj i j x)).heq_comp (Φ.obj_unit i).symm (Φ.obj_unit i).symm
      (comp_castEnd_heq (Φ.obj_unit i) _)).symm

/-- A strict functor commutes with the left action of the endomorphisms of a unit. -/
theorem actLeft_comp_fn (Φ : Functor D E f) {i j : ι} (x : D.hom i j) :
    D.actLeft x ⋙ (Φ.fn i j).map x x = Φ.endMap j ⋙ E.actLeft (Φ.obj i j x) := by
  apply eq_of_heq
  refine ((Φ.fn i j).heq_comp (D.tensor_unit x).symm (D.tensor_unit x).symm
    (comp_castEnd_heq (D.tensor_unit x) _)).trans ?_
  refine HEq.trans ?_ (comp_castEnd_heq (E.tensor_unit _)
    (Φ.endMap j ⋙ (E.left (Φ.obj i j x)).map _ _)).symm
  exact (Φ.fn_left x (D.unit j) (D.unit j)).trans
    ((E.left (Φ.obj i j x)).heq_comp (Φ.obj_unit j).symm (Φ.obj_unit j).symm
      (comp_castEnd_heq (Φ.obj_unit j) _)).symm

end Functor

end LinearGrayCat

end HigherFusion
