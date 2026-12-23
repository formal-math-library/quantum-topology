import Canon.CategoryTheory.Bicategory.Semistrict.Fold
import Mathlib.Algebra.Star.Basic

/-!
# A semistrict monoidal 2-category with few equal and many isomorphic 1-morphisms

Let `Q` and `W` be monoids and `K` a commutative monoid.  There is a strict 2-category whose
objects are the elements of `Q`, whose 1-morphisms between any two objects are the elements of
`W`, composed by multiplication, and whose 2-morphisms between any two 1-morphisms are the elements
of `K`, composed by multiplication in both directions.  The multiplication of `Q` is a tensor
product which keeps all elements and has identity interchange 2-isomorphisms.  An anti-involution
of `W` gives every 1-morphism a chosen adjoint.

All parallel 1-morphisms are isomorphic, but for a free monoid `W` two composites of 1-morphisms
are equal only if they are the same word.  So the composites of folds, such as the snakes and the
mates of a 1-morphism, are seen apart in this model.

## Main definitions and results

* `Supplements.CodiscreteGray.monoidal Q W K`: the semistrict monoidal 2-category.
* `Supplements.CodiscreteGray.planarPivotal Q W K`: the monoidal planar pivotal structure that
  chooses `star w` as the adjoint of `w`, with the unit `1` and the counit `1`.
* `Supplements.CodiscreteGray.snake_elt`, `dualSnake_elt`, `rightMate_elt`, `leftMate_elt`: the
  elements of the snakes and of the mates.
-/

open CategoryTheory Bicategory

namespace Supplements.CodiscreteGray

variable {Q W K : Type}

/-- An object: an element of `Q`. -/
@[ext]
structure Obj (Q W K : Type) : Type where
  /-- The element of `Q`. -/
  as : Q

/-- A 1-morphism between two objects: an element of `W`. -/
@[ext]
structure Hom (x y : Obj Q W K) : Type where
  /-- The element of `W`. -/
  val : W

/-- A 2-morphism between two 1-morphisms: an element of `K`. -/
@[ext]
structure Hom₂ {x y : Obj Q W K} (f g : Hom x y) : Type where
  /-- The element of `K`. -/
  val : K

variable [Monoid W] [CommMonoid K]

/-- The category of the 1-morphisms between two objects: identities are `1` and composition is
multiplication in `K`. -/
instance (x y : Obj Q W K) : Category (Hom x y) where
  Hom f g := Hom₂ f g
  id _ := ⟨1⟩
  comp η θ := ⟨η.val * θ.val⟩
  id_comp _ := Hom₂.ext (one_mul _)
  comp_id _ := Hom₂.ext (mul_one _)
  assoc _ _ _ := Hom₂.ext (mul_assoc _ _ _)

omit [Monoid W] in
/-- The identity 2-morphism has the element `1`. -/
@[simp]
theorem id_val {x y : Obj Q W K} (f : Hom x y) : (𝟙 f : f ⟶ f).val = 1 :=
  rfl

omit [Monoid W] in
/-- The element of a vertical composite is the product of the elements. -/
@[simp]
theorem comp_val {x y : Obj Q W K} {f g h : Hom x y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = η.val * θ.val :=
  rfl

omit [Monoid W] in
/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1`. -/
@[simp]
theorem eqToHom_val {x y : Obj Q W K} {f g : Hom x y} (h : f = g) :
    (eqToHom h : f ⟶ g).val = 1 := by
  subst h
  rfl

/-- The composite of two 1-morphisms: the product. -/
def Hom.comp {x y z : Obj Q W K} (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.val * g.val⟩

/-- The identity 1-morphism: the unit of `W`. -/
def Hom.id (x : Obj Q W K) : Hom x x :=
  ⟨1⟩

/-- Whiskering on the left keeps the element of `K`. -/
def whiskerL {x y z : Obj Q W K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) : f.comp g ⟶ f.comp h :=
  Hom₂.mk η.val

/-- Whiskering on the right keeps the element of `K`. -/
def whiskerR {x y z : Obj Q W K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) : f.comp h ⟶ g.comp h :=
  Hom₂.mk η.val

/-- The element of a 2-morphism whiskered on the left. -/
@[simp]
theorem whiskerL_val {x y z : Obj Q W K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) :
    (whiskerL f η).val = η.val :=
  rfl

/-- The element of a 2-morphism whiskered on the right. -/
@[simp]
theorem whiskerR_val {x y z : Obj Q W K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) :
    (whiskerR η h).val = η.val :=
  rfl

omit [CommMonoid K] in
/-- Composition of 1-morphisms is associative. -/
theorem Hom.assoc {w x y z : Obj Q W K} (f : Hom w x) (g : Hom x y) (h : Hom y z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext (mul_assoc _ _ _)

omit [CommMonoid K] in
/-- The identity 1-morphism is a left unit for composition. -/
theorem Hom.id_comp {x y : Obj Q W K} (f : Hom x y) : (Hom.id x).comp f = f :=
  Hom.ext (one_mul _)

omit [CommMonoid K] in
/-- The identity 1-morphism is a right unit for composition. -/
theorem Hom.comp_id {x y : Obj Q W K} (f : Hom x y) : f.comp (Hom.id y) = f :=
  Hom.ext (mul_one _)

/-- The 2-category: 1-morphisms compose by multiplication in `W`, 2-morphisms by multiplication in
`K`, whiskering keeps the element of `K`, and the associator and the unitors are identities. -/
instance : Bicategory (Obj Q W K) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := eqToIso (Hom.assoc f g h)
  leftUnitor f := eqToIso (Hom.id_comp f)
  rightUnitor f := eqToIso (Hom.comp_id f)
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact Hom₂.ext (by simp)
  comp_whiskerLeft := by intros; exact Hom₂.ext (by simp)
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact Hom₂.ext (by simp)
  whiskerRight_comp := by intros; exact Hom₂.ext (by simp)
  whisker_assoc := by intros; exact Hom₂.ext (by simp)
  whisker_exchange := by intros; exact Hom₂.ext (mul_comm _ _)
  pentagon := by intros; exact Hom₂.ext (by simp)
  triangle := by intros; exact Hom₂.ext (by simp)

/-- The 2-category is strict. -/
instance : Bicategory.Strict (Obj Q W K) where
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The 1-morphism of an element of `W` between two objects. -/
def hom (x y : Obj Q W K) (w : W) : x ⟶ y :=
  Hom.mk w

/-- The element of `W` of a 1-morphism. -/
def Hom.elt {x y : Obj Q W K} (f : x ⟶ y) : W :=
  Hom.val f

/-- The element of `K` of a 2-morphism. -/
def Hom₂.elt {x y : Obj Q W K} {f g : x ⟶ y} (η : f ⟶ g) : K :=
  Hom₂.val η

/-- The 2-morphism of an element of `K` between two 1-morphisms. -/
def cell {x y : Obj Q W K} (f g : x ⟶ y) (k : K) : f ⟶ g :=
  Hom₂.mk k

/-- Two 1-morphisms with the same element of `W` are equal. -/
theorem hom_ext {x y : Obj Q W K} {f g : x ⟶ y} (h : Hom.elt f = Hom.elt g) : f = g :=
  Hom.ext h

/-- Two 2-morphisms between the same 1-morphisms with the same element of `K` are equal. -/
theorem elt_injective {x y : Obj Q W K} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Hom₂.elt η = Hom₂.elt θ) :
    η = θ :=
  Hom₂.ext h

/-- 2-morphisms with the same element of `K`, between 1-morphisms with the same elements of `W`
between equal objects, are equal. -/
theorem heq_of_elt_eq {x y x' y' : Obj Q W K} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : Hom.elt f = Hom.elt f') (hg : Hom.elt g = Hom.elt g') {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : Hom₂.elt η = Hom₂.elt θ) : HEq η θ := by
  subst hx hy
  obtain rfl : f = f' := hom_ext hf
  obtain rfl : g = g' := hom_ext hg
  exact heq_of_eq (elt_injective h)

/-- The element of the 1-morphism `hom x y w` is `w`. -/
@[simp]
theorem hom_elt (x y : Obj Q W K) (w : W) : Hom.elt (hom x y w) = w :=
  rfl

/-- The element of a composite of 1-morphisms is the product of their elements. -/
@[simp]
theorem comp_elt₁ {x y z : Obj Q W K} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.elt (f ≫ g) = Hom.elt f * Hom.elt g :=
  rfl

/-- The element of an identity 1-morphism is `1`. -/
@[simp]
theorem id_elt₁ (x : Obj Q W K) : Hom.elt (𝟙 x) = 1 :=
  rfl

/-- The 1-morphism `eqToHom` of an equality of objects has the element `1`. -/
@[simp]
theorem eqToHom_elt₁ {x y : Obj Q W K} (h : x = y) : Hom.elt (eqToHom h) = 1 := by
  subst h
  rfl

/-- The element of the 2-morphism `cell f g k` is `k`. -/
@[simp]
theorem cell_elt {x y : Obj Q W K} (f g : x ⟶ y) (k : K) : Hom₂.elt (cell f g k) = k :=
  rfl

/-- The element of an identity 2-morphism is `1`. -/
@[simp]
theorem id_elt {x y : Obj Q W K} (f : x ⟶ y) : Hom₂.elt (𝟙 f) = 1 :=
  rfl

/-- The element of a vertical composite of 2-morphisms is the product of their elements. -/
@[simp]
theorem comp_elt {x y : Obj Q W K} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    Hom₂.elt (η ≫ θ) = Hom₂.elt η * Hom₂.elt θ :=
  rfl

/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1`. -/
@[simp]
theorem eqToHom_elt {x y : Obj Q W K} {f g : x ⟶ y} (h : f = g) : Hom₂.elt (eqToHom h) = 1 :=
  eqToHom_val h

/-- Whiskering on the left by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerLeft_elt {x y z : Obj Q W K} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    Hom₂.elt (f ◁ η) = Hom₂.elt η :=
  rfl

/-- Whiskering on the right by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerRight_elt {x y z : Obj Q W K} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    Hom₂.elt (η ▷ h) = Hom₂.elt η :=
  rfl

/-- The associator has the element `1`. -/
@[simp]
theorem associator_hom_elt {w x y z : Obj Q W K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).hom = 1 :=
  eqToHom_val (Hom.assoc f g h)

/-- The inverse of the associator has the element `1`. -/
@[simp]
theorem associator_inv_elt {w x y z : Obj Q W K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).inv = 1 :=
  eqToHom_val (Hom.assoc f g h).symm

/-- The left unitor has the element `1`. -/
@[simp]
theorem leftUnitor_hom_elt {x y : Obj Q W K} (f : x ⟶ y) : Hom₂.elt (λ_ f).hom = 1 :=
  eqToHom_val (Hom.id_comp f)

/-- The inverse of the left unitor has the element `1`. -/
@[simp]
theorem leftUnitor_inv_elt {x y : Obj Q W K} (f : x ⟶ y) : Hom₂.elt (λ_ f).inv = 1 :=
  eqToHom_val (Hom.id_comp f).symm

/-- The right unitor has the element `1`. -/
@[simp]
theorem rightUnitor_hom_elt {x y : Obj Q W K} (f : x ⟶ y) : Hom₂.elt (ρ_ f).hom = 1 :=
  eqToHom_val (Hom.comp_id f)

/-- The inverse of the right unitor has the element `1`. -/
@[simp]
theorem rightUnitor_inv_elt {x y : Obj Q W K} (f : x ⟶ y) : Hom₂.elt (ρ_ f).inv = 1 :=
  eqToHom_val (Hom.comp_id f).symm

/-- The elements of the two 2-morphisms of a 2-isomorphism multiply to `1`. -/
theorem hom_elt_mul_inv_elt {x y : Obj Q W K} {f g : x ⟶ y} (e : f ≅ g) :
    Hom₂.elt e.hom * Hom₂.elt e.inv = 1 :=
  congrArg Hom₂.elt e.hom_inv_id

/-- The invertible 2-morphism of a unit of `K` between two 1-morphisms. -/
def isoOfUnit {x y : Obj Q W K} (f g : x ⟶ y) (k : Kˣ) : f ≅ g where
  hom := cell f g k
  inv := cell g f (k⁻¹ : Kˣ)
  hom_inv_id := elt_injective (by simp)
  inv_hom_id := elt_injective (by simp)

/-- The forward 2-morphism of `isoOfUnit f g k` has the element `k`. -/
@[simp]
theorem isoOfUnit_hom_elt {x y : Obj Q W K} (f g : x ⟶ y) (k : Kˣ) :
    Hom₂.elt (isoOfUnit f g k).hom = k :=
  rfl

/-- The inverse 2-morphism of `isoOfUnit f g k` has the element `k⁻¹`. -/
@[simp]
theorem isoOfUnit_inv_elt {x y : Obj Q W K} (f g : x ⟶ y) (k : Kˣ) :
    Hom₂.elt (isoOfUnit f g k).inv = (k⁻¹ : Kˣ) :=
  rfl

/-- Functors into categories of 1-morphisms between equal objects, with the same elements on
objects and on morphisms, are equal. -/
theorem functor_heq {C : Type*} [Category C] {x y x' y' : Obj Q W K} (hx : x = x') (hy : y = y')
    (F : C ⥤ (x ⟶ y)) (G : C ⥤ (x' ⟶ y')) (hobj : ∀ c, Hom.elt (F.obj c) = Hom.elt (G.obj c))
    (hmap : ∀ {c c' : C} (α : c ⟶ c'), Hom₂.elt (F.map α) = Hom₂.elt (G.map α)) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun c => hom_ext (hobj c))
    (fun c c' α => elt_injective (by simp [hmap α])))

section Tensor

/-- The functor between two categories of 1-morphisms that keeps the elements. -/
def keep (x y x' y' : Obj Q W K) : (x ⟶ y) ⥤ (x' ⟶ y') where
  obj f := Hom.mk (Hom.elt f)
  map η := Hom₂.mk (Hom₂.elt η)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `keep` keeps the element of a 1-morphism. -/
@[simp]
theorem keep_obj_elt (x y x' y' : Obj Q W K) (f : x ⟶ y) :
    Hom.elt ((keep x y x' y').obj f) = Hom.elt f :=
  rfl

/-- The functor `keep` keeps the element of a 2-morphism. -/
@[simp]
theorem keep_map_elt (x y x' y' : Obj Q W K) {f g : x ⟶ y} (η : f ⟶ g) :
    Hom₂.elt ((keep x y x' y').map η) = Hom₂.elt η :=
  rfl

variable [Monoid Q]

variable (Q W K) in
/-- The semistrict monoidal 2-category: the tensor product of objects is the multiplication of
`Q`, tensoring with an object keeps the elements, and the interchange 2-isomorphisms have the
element `1`. -/
def monoidal : SemistrictMonoidal (Obj Q W K) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft _ _ _ := keep _ _ _ _
  tensorRight _ _ _ := keep _ _ _ _
  tensorLeft_id _ _ := hom_ext (by simp)
  tensorLeft_comp _ _ _ _ _ _ := hom_ext (by simp)
  tensorLeft_whiskerLeft := by intros; exact elt_injective (by simp)
  tensorLeft_whiskerRight := by intros; exact elt_injective (by simp)
  tensorRight_id _ _ := hom_ext (by simp)
  tensorRight_comp _ _ _ _ _ _ := hom_ext (by simp)
  tensorRight_whiskerLeft := by intros; exact elt_injective (by simp)
  tensorRight_whiskerRight := by intros; exact elt_injective (by simp)
  tensorObj_unit_left _ := Obj.ext (one_mul _)
  tensorObj_unit_right _ := Obj.ext (mul_one _)
  tensorObj_assoc _ _ _ := Obj.ext (mul_assoc _ _ _)
  tensorLeft_unit _ _ := functor_heq (Obj.ext (one_mul _)) (Obj.ext (one_mul _)) _ _
    (fun _ => by simp) (fun _ => by simp)
  tensorRight_unit _ _ := functor_heq (Obj.ext (mul_one _)) (Obj.ext (mul_one _)) _ _
    (fun _ => by simp) (fun _ => by simp)
  tensorLeft_tensorLeft _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => by simp) (fun _ => by simp)
  tensorRight_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) _ _ (fun _ => by simp) (fun _ => by simp)
  tensorLeft_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => by simp) (fun _ => by simp)
  interchange _ _ := isoOfUnit _ _ 1
  interchange_id_left _ _ _ _ := elt_injective (by simp)
  interchange_id_right _ _ := elt_injective (by simp)
  interchange_comp_left _ _ _ := elt_injective (by simp)
  interchange_comp_right _ _ _ := elt_injective (by simp)
  interchange_naturality_left _ _ := elt_injective (by simp)
  interchange_naturality_right {_ _ _ _} _ {_ _} _ := elt_injective (by simp)
  interchange_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp) (by simp) (by simp)
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp) (by simp) (by simp)
  interchange_tensorRight _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) (by simp) (by simp) (by simp)

/-- The tensor product of two objects is their product in `Q`. -/
@[simp]
theorem monoidal_tensorObj_as (x y : Obj Q W K) :
    ((monoidal Q W K).tensorObj x y).as = x.as * y.as :=
  rfl

/-- The unit object is the unit of `Q`. -/
@[simp]
theorem monoidal_tensorUnit_as : ((monoidal Q W K).tensorUnit : Obj Q W K).as = 1 :=
  rfl

/-- The left tensor product keeps the element of a 1-morphism. -/
@[simp]
theorem monoidal_tensorLeft_obj_elt (x : Obj Q W K) {y z : Obj Q W K} (f : y ⟶ z) :
    Hom.elt (((monoidal Q W K).tensorLeft x).obj f) = Hom.elt f :=
  rfl

/-- The left tensor product keeps the element of a 2-morphism. -/
@[simp]
theorem monoidal_tensorLeft_map_elt (x : Obj Q W K) {y z : Obj Q W K} {f g : y ⟶ z}
    (η : f ⟶ g) : Hom₂.elt (((monoidal Q W K).tensorLeft x).map η) = Hom₂.elt η :=
  rfl

/-- The right tensor product keeps the element of a 1-morphism. -/
@[simp]
theorem monoidal_tensorRight_obj_elt (y : Obj Q W K) {x z : Obj Q W K} (f : x ⟶ z) :
    Hom.elt (((monoidal Q W K).tensorRight y).obj f) = Hom.elt f :=
  rfl

/-- The right tensor product keeps the element of a 2-morphism. -/
@[simp]
theorem monoidal_tensorRight_map_elt (y : Obj Q W K) {x z : Obj Q W K} {f g : x ⟶ z}
    (η : f ⟶ g) : Hom₂.elt (((monoidal Q W K).tensorRight y).map η) = Hom₂.elt η :=
  rfl

/-- The interchange 2-isomorphisms have the element `1`. -/
@[simp]
theorem monoidal_interchange_hom_elt {x x' y y' : Obj Q W K} (f : x ⟶ x') (g : y ⟶ y') :
    Hom₂.elt ((monoidal Q W K).interchange f g).hom = 1 :=
  rfl

/-- The inverses of the interchange 2-isomorphisms have the element `1`. -/
@[simp]
theorem monoidal_interchange_inv_elt {x x' y y' : Obj Q W K} (f : x ⟶ x') (g : y ⟶ y') :
    Hom₂.elt ((monoidal Q W K).interchange f g).inv = 1 :=
  congrArg Units.val (inv_one : (1 : Kˣ)⁻¹ = 1)

end Tensor

section Adjoint

/-- The element of the mate of a 2-morphism `α` under two adjunctions is the product of the
elements of the unit of the second, of `α` and of the counit of the first. -/
@[simp]
theorem conjugateEquiv_elt {x y : Obj Q W K} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    Hom₂.elt (conjugateEquiv adj₁ adj₂ α) =
      Hom₂.elt adj₂.unit * Hom₂.elt α * Hom₂.elt adj₁.counit := by
  rw [conjugateEquiv_apply']
  simp [mul_assoc]

/-- The adjunction between any two opposite 1-morphisms with the unit `1` and the counit `1`. -/
def adjOne {x y : Obj Q W K} (f : x ⟶ y) (g : y ⟶ x) : f ⊣ g where
  unit := cell _ _ 1
  counit := cell _ _ 1
  left_triangle := elt_injective (by simp [leftZigzag, bicategoricalComp])
  right_triangle := elt_injective (by simp [rightZigzag, bicategoricalComp])

/-- The unit of `adjOne f g` has the element `1`. -/
@[simp]
theorem adjOne_unit_elt {x y : Obj Q W K} (f : x ⟶ y) (g : y ⟶ x) :
    Hom₂.elt (adjOne f g).unit = 1 :=
  rfl

/-- The counit of `adjOne f g` has the element `1`. -/
@[simp]
theorem adjOne_counit_elt {x y : Obj Q W K} (f : x ⟶ y) (g : y ⟶ x) :
    Hom₂.elt (adjOne f g).counit = 1 :=
  rfl

variable [StarMul W]

/-- The 1-morphism `star w` from `y` to `x` of a 1-morphism `w` from `x` to `y`. -/
def rev {x y : Obj Q W K} (f : x ⟶ y) : y ⟶ x :=
  Hom.mk (star (Hom.elt f))

/-- The element of `rev f` is the star of the element of `f`. -/
@[simp]
theorem rev_elt {x y : Obj Q W K} (f : x ⟶ y) : Hom.elt (rev f) = star (Hom.elt f) :=
  rfl

variable [Monoid Q]

variable (Q W K) in
/-- The monoidal planar pivotal structure that chooses `star w` as the adjoint of `w`, with the
unit `1` and the counit `1`. -/
def planarPivotal : (monoidal Q W K).PlanarPivotal where
  dual f := rev f
  adj f := adjOne f (rev f)
  dual_id _ := hom_ext (by simp)
  dual_comp _ _ := hom_ext (by simp)
  unit_id _ := elt_injective (by simp [Bicategory.Adjunction.id])
  counit_id _ := elt_injective (by simp [Bicategory.Adjunction.id])
  unit_comp _ _ := elt_injective (by simp [Bicategory.Adjunction.comp, bicategoricalComp])
  counit_comp _ _ := elt_injective (by simp [Bicategory.Adjunction.comp, bicategoricalComp])
  dual_dual _ := hom_ext (by simp)
  mate_eq α := by
    rw [Equiv.eq_symm_apply]
    exact elt_injective (by simp)
  dual_tensorLeft _ _ _ _ := hom_ext (by simp)
  dual_tensorRight _ _ _ _ := hom_ext (by simp)
  unit_tensorLeft _ _ _ _ := elt_injective (by simp)
  counit_tensorLeft _ _ _ _ := elt_injective (by simp)
  unit_tensorRight _ _ _ _ := elt_injective (by simp)
  counit_tensorRight _ _ _ _ := elt_injective (by simp)

/-- The element of the chosen unit of a 1-morphism is `1`. -/
@[simp]
theorem planarPivotal_adj_unit_elt {x y : Obj Q W K} (f : x ⟶ y) :
    Hom₂.elt ((planarPivotal Q W K).adj f).unit = 1 :=
  rfl

/-- The element of the chosen counit of a 1-morphism is `1`. -/
@[simp]
theorem planarPivotal_adj_counit_elt {x y : Obj Q W K} (f : x ⟶ y) :
    Hom₂.elt ((planarPivotal Q W K).adj f).counit = 1 :=
  rfl

/-- The element of the chosen adjoint of a 1-morphism `w` is `star w`. -/
@[simp]
theorem planarPivotal_dual_elt {x y : Obj Q W K} (f : x ⟶ y) :
    Hom.elt ((planarPivotal Q W K).dual f) = star (Hom.elt f) :=
  rfl

end Adjoint

section Fold

open SemistrictMonoidal

variable [Monoid Q] (d : Obj Q W K → Obj Q W K)
  (i : ∀ x : Obj Q W K, (monoidal Q W K).tensorUnit ⟶ (monoidal Q W K).tensorObj (d x) x)
  (e : ∀ x : Obj Q W K, (monoidal Q W K).tensorObj x (d x) ⟶ (monoidal Q W K).tensorUnit)

/-- The element of the snake `(e_x ⊠ x) ∘ (x ⊠ i_x)`. -/
@[simp]
theorem snake_elt (x : Obj Q W K) :
    Hom.elt (snake (monoidal Q W K) d i e x) = Hom.elt (i x) * Hom.elt (e x) := by
  simp [snake]

/-- The element of the snake `(x# ⊠ e_x) ∘ (i_x ⊠ x#)`. -/
@[simp]
theorem dualSnake_elt (x : Obj Q W K) :
    Hom.elt (dualSnake (monoidal Q W K) d i e x) = Hom.elt (i x) * Hom.elt (e x) := by
  simp [dualSnake]

/-- The element of the right mate of a 1-morphism. -/
@[simp]
theorem rightMate_elt {x y : Obj Q W K} (f : x ⟶ y) :
    Hom.elt (rightMate (monoidal Q W K) d i e f) =
      Hom.elt (i x) * (Hom.elt f * Hom.elt (e y)) := by
  simp [rightMate]

/-- The element of the right mate of a 2-morphism. -/
@[simp]
theorem rightMateMap_elt {x y : Obj Q W K} {g h : x ⟶ y} (α : g ⟶ h) :
    Hom₂.elt (rightMateMap (monoidal Q W K) d i e α) = Hom₂.elt α :=
  rfl

/-- The element of the left mate of a 1-morphism. -/
@[simp]
theorem leftMate_elt (dd : ∀ x, d (d x) = x) {x y : Obj Q W K} (f : x ⟶ y) :
    Hom.elt (leftMate (monoidal Q W K) d i e dd f) =
      Hom.elt (i (d x)) * (Hom.elt f * Hom.elt (e (d y))) := by
  simp [leftMate]

end Fold

end Supplements.CodiscreteGray
