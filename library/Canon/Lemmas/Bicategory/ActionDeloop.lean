import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Units

/-!
# The delooping of a monoid acting on a commutative group

Let a monoid `Q` act on a commutative group `A` by additive maps, and let `K` be a commutative
monoid.  There is a strict 2-category whose objects are the elements of `Q`, whose 1-morphisms
from an object to itself are the elements of `A`, composed by addition, with no 1-morphisms
between different objects, and whose 2-morphisms from a 1-morphism to itself are the elements of
`K`, composed by multiplication in both directions, with no 2-morphisms between different
1-morphisms.

The multiplication of `Q` is a tensor product of objects.  Given an action of `Q` on `A` by
additive maps and an action of `Q` on `K` by multiplicative maps, tensoring a 1-morphism with an
object on the left lets the object act on it, tensoring a 2-morphism with an object on the right
lets the object act on it, and the other tensor products keep the elements.  A function `c` of
two elements of `A` with values in the units of `K` which turns sums in each argument into
products and is invariant under the two actions makes this a semistrict monoidal 2-category,
with the interchange 2-isomorphism `c a b` of `a` and `b`.

## Main definitions

* `ActionDeloop.Obj Q A K`, `ActionDeloop.Hom`, `ActionDeloop.Hom₂`: the objects, the
  1-morphisms and the 2-morphisms.
* `ActionDeloop.hom`, `ActionDeloop.cell`, `ActionDeloop.isoOfUnit`: the 1-morphism of an
  element of `A`, the 2-morphism of an element of `K` and the 2-isomorphism of a unit of `K`.
* `ActionDeloop.TensorData Q A K`: the two actions and the function `c`.
* `ActionDeloop.monoidal D`: the semistrict monoidal 2-category of the tensor data `D`.
* `ActionDeloop.trivialData Q A K`, `ActionDeloop.zpowData`: the tensor data with trivial
  actions, and those of the two signs acting on the rational numbers by `k ↦ k ^ u`.
* `ActionDeloop.signMonoidal`: the semistrict monoidal 2-category of the two signs acting on the
  integers, with rational numbers as 2-morphisms and identity interchange 2-isomorphisms.
-/

open CategoryTheory Bicategory

namespace ActionDeloop

variable {Q A K : Type}

/-- An object of the delooping: an element of `Q`. -/
@[ext]
structure Obj (Q A K : Type) : Type where
  /-- The element of `Q`. -/
  as : Q

/-- A 1-morphism of the delooping from an object to itself: an element of `A`. -/
@[ext]
structure Hom (x y : Obj Q A K) : Type where
  /-- The element of `A`. -/
  val : A
  eq : x.as = y.as

/-- A 2-morphism from a 1-morphism to itself: an element of `K`. -/
@[ext]
structure Hom₂ {x y : Obj Q A K} (f g : Hom x y) : Type where
  /-- The element of `K`. -/
  val : K
  eq : f.val = g.val

variable [AddCommGroup A] [CommMonoid K]

/-- The category of the 1-morphisms between two objects: identities are `1` and composition is
multiplication in `K`. -/
instance (x y : Obj Q A K) : Category (Hom x y) where
  Hom f g := Hom₂ f g
  id _ := ⟨1, rfl⟩
  comp η θ := ⟨η.val * θ.val, η.eq.trans θ.eq⟩
  id_comp _ := Hom₂.ext (one_mul _)
  comp_id _ := Hom₂.ext (mul_one _)
  assoc _ _ _ := Hom₂.ext (mul_assoc _ _ _)

omit [AddCommGroup A] in
/-- The identity 2-morphism has the element `1` of `K`. -/
@[simp]
theorem id_val {x y : Obj Q A K} (f : Hom x y) : (𝟙 f : f ⟶ f).val = 1 :=
  rfl

omit [AddCommGroup A] in
/-- The element of a vertical composite of 2-morphisms is the product of their elements. -/
@[simp]
theorem comp_val {x y : Obj Q A K} {f g h : Hom x y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = η.val * θ.val :=
  rfl

omit [AddCommGroup A] in
/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1` of `K`. -/
@[simp]
theorem eqToHom_val {x y : Obj Q A K} {f g : Hom x y} (h : f = g) :
    (eqToHom h : f ⟶ g).val = 1 := by
  subst h
  rfl

/-- The composite of two 1-morphisms: the sum. -/
def Hom.comp {x y z : Obj Q A K} (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.val + g.val, f.eq.trans g.eq⟩

/-- The identity 1-morphism: zero. -/
def Hom.id (x : Obj Q A K) : Hom x x :=
  ⟨0, rfl⟩

/-- Whiskering on the left keeps the element of `K`. -/
def whiskerL {x y z : Obj Q A K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) : f.comp g ⟶ f.comp h :=
  ⟨η.val, congrArg (f.val + ·) η.eq⟩

/-- Whiskering on the right keeps the element of `K`. -/
def whiskerR {x y z : Obj Q A K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) : f.comp h ⟶ g.comp h :=
  ⟨η.val, congrArg (· + h.val) η.eq⟩

/-- The element of a 2-morphism whiskered on the left. -/
@[simp]
theorem whiskerL_val {x y z : Obj Q A K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) :
    (whiskerL f η).val = η.val :=
  rfl

/-- The element of a 2-morphism whiskered on the right. -/
@[simp]
theorem whiskerR_val {x y z : Obj Q A K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) :
    (whiskerR η h).val = η.val :=
  rfl

omit [CommMonoid K] in
/-- Composition of 1-morphisms is associative. -/
theorem Hom.assoc {w x y z : Obj Q A K} (f : Hom w x) (g : Hom x y) (h : Hom y z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext (add_assoc _ _ _)

omit [CommMonoid K] in
/-- The identity 1-morphism is a left unit for composition. -/
theorem Hom.id_comp {x y : Obj Q A K} (f : Hom x y) : (Hom.id x).comp f = f :=
  Hom.ext (zero_add _)

omit [CommMonoid K] in
/-- The identity 1-morphism is a right unit for composition. -/
theorem Hom.comp_id {x y : Obj Q A K} (f : Hom x y) : f.comp (Hom.id y) = f :=
  Hom.ext (add_zero _)

/-- The delooping: 1-morphisms compose by addition in `A`, 2-morphisms by multiplication in
`K`, and the associator and the unitors are identities. -/
instance : Bicategory (Obj Q A K) where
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

/-- The delooping is a strict bicategory. -/
instance : Bicategory.Strict (Obj Q A K) where
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The 1-morphism of an element of `A` at an object. -/
def hom (x : Obj Q A K) (a : A) : x ⟶ x :=
  Hom.mk a rfl

/-- The element of `A` of a 1-morphism. -/
def Hom.elt {x y : Obj Q A K} (f : x ⟶ y) : A :=
  Hom.val f

/-- The element of `K` of a 2-morphism. -/
def Hom₂.elt {x y : Obj Q A K} {f g : x ⟶ y} (η : f ⟶ g) : K :=
  Hom₂.val η

/-- The 2-morphism of an element of `K` between two 1-morphisms with the same element. -/
def cell {x y : Obj Q A K} {f g : x ⟶ y} (k : K) (h : Hom.elt f = Hom.elt g) : f ⟶ g :=
  Hom₂.mk k h

/-- There is a 1-morphism between two objects only if they are equal. -/
theorem eq_of_hom {x y : Obj Q A K} (f : x ⟶ y) : x = y :=
  Obj.ext (Hom.eq f)

/-- Two 1-morphisms with the same element of `A` are equal. -/
theorem hom_ext {x y : Obj Q A K} {f g : x ⟶ y} (h : Hom.elt f = Hom.elt g) : f = g :=
  Hom.ext h

/-- Two 2-morphisms between the same 1-morphisms with the same element of `K` are equal. -/
theorem elt_injective {x y : Obj Q A K} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Hom₂.elt η = Hom₂.elt θ) :
    η = θ :=
  Hom₂.ext h

/-- There is a 2-morphism between two 1-morphisms only if they have the same element. -/
theorem elt₁_eq_of_hom₂ {x y : Obj Q A K} {f g : x ⟶ y} (η : f ⟶ g) : Hom.elt f = Hom.elt g :=
  Hom₂.eq η

/-- 1-morphisms which are equal over equalities of objects have the same element of `A`. -/
theorem elt₁_eq_of_heq {x y x' y' : Obj Q A K} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (h : HEq f f') : Hom.elt f = Hom.elt f' := by
  subst hx hy
  rw [eq_of_heq h]

/-- 1-morphisms with the same element of `A`, between equal objects, are equal. -/
theorem heq_of_elt₁_eq {x y x' y' : Obj Q A K} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (h : Hom.elt f = Hom.elt f') : HEq f f' := by
  subst hx hy
  exact heq_of_eq (hom_ext h)

/-- 2-morphisms which are equal over equalities of objects have the same element of `K`. -/
theorem elt_eq_of_heq {x y x' y' : Obj Q A K} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : Hom.elt f = Hom.elt f') (hg : Hom.elt g = Hom.elt g') {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : HEq η θ) : Hom₂.elt η = Hom₂.elt θ := by
  subst hx hy
  obtain rfl : f = f' := hom_ext hf
  obtain rfl : g = g' := hom_ext hg
  rw [eq_of_heq h]

/-- 2-morphisms with the same element of `K`, between 1-morphisms with the same elements of `A`
between equal objects, are equal. -/
theorem heq_of_elt_eq {x y x' y' : Obj Q A K} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : Hom.elt f = Hom.elt f') (hg : Hom.elt g = Hom.elt g') {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : Hom₂.elt η = Hom₂.elt θ) : HEq η θ := by
  subst hx hy
  obtain rfl : f = f' := hom_ext hf
  obtain rfl : g = g' := hom_ext hg
  exact heq_of_eq (elt_injective h)

/-- The element of the 1-morphism `hom x a` is `a`. -/
@[simp]
theorem hom_elt (x : Obj Q A K) (a : A) : Hom.elt (hom x a) = a :=
  rfl

/-- The element of a composite of 1-morphisms is the sum of their elements. -/
@[simp]
theorem comp_elt₁ {x y z : Obj Q A K} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.elt (f ≫ g) = Hom.elt f + Hom.elt g :=
  rfl

/-- The element of an identity 1-morphism is `0`. -/
@[simp]
theorem id_elt₁ (x : Obj Q A K) : Hom.elt (𝟙 x) = 0 :=
  rfl

/-- The 1-morphism `eqToHom` of an equality of objects has the element `0`. -/
@[simp]
theorem eqToHom_elt₁ {x y : Obj Q A K} (h : x = y) : Hom.elt (eqToHom h) = 0 := by
  subst h
  rfl

/-- The element of the 2-morphism `cell k h` is `k`. -/
@[simp]
theorem cell_elt {x y : Obj Q A K} {f g : x ⟶ y} (k : K) (h : Hom.elt f = Hom.elt g) :
    Hom₂.elt (cell k h : f ⟶ g) = k :=
  rfl

/-- The element of an identity 2-morphism is `1`. -/
@[simp]
theorem id_elt {x y : Obj Q A K} (f : x ⟶ y) : Hom₂.elt (𝟙 f) = 1 :=
  rfl

/-- The element of a vertical composite of 2-morphisms is the product of their elements. -/
@[simp]
theorem comp_elt {x y : Obj Q A K} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    Hom₂.elt (η ≫ θ) = Hom₂.elt η * Hom₂.elt θ :=
  rfl

/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the element `1`. -/
@[simp]
theorem eqToHom_elt {x y : Obj Q A K} {f g : x ⟶ y} (h : f = g) : Hom₂.elt (eqToHom h) = 1 :=
  eqToHom_val h

/-- Whiskering on the left by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerLeft_elt {x y z : Obj Q A K} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    Hom₂.elt (f ◁ η) = Hom₂.elt η :=
  rfl

/-- Whiskering on the right by a 1-morphism keeps the element of a 2-morphism. -/
@[simp]
theorem whiskerRight_elt {x y z : Obj Q A K} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    Hom₂.elt (η ▷ h) = Hom₂.elt η :=
  rfl

/-- The associator has the element `1`. -/
@[simp]
theorem associator_hom_elt {w x y z : Obj Q A K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).hom = 1 :=
  eqToHom_val (Hom.assoc f g h)

/-- The inverse of the associator has the element `1`. -/
@[simp]
theorem associator_inv_elt {w x y z : Obj Q A K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    Hom₂.elt (α_ f g h).inv = 1 :=
  eqToHom_val (Hom.assoc f g h).symm

/-- The left unitor has the element `1`. -/
@[simp]
theorem leftUnitor_hom_elt {x y : Obj Q A K} (f : x ⟶ y) : Hom₂.elt (λ_ f).hom = 1 :=
  eqToHom_val (Hom.id_comp f)

/-- The inverse of the left unitor has the element `1`. -/
@[simp]
theorem leftUnitor_inv_elt {x y : Obj Q A K} (f : x ⟶ y) : Hom₂.elt (λ_ f).inv = 1 :=
  eqToHom_val (Hom.id_comp f).symm

/-- The right unitor has the element `1`. -/
@[simp]
theorem rightUnitor_hom_elt {x y : Obj Q A K} (f : x ⟶ y) : Hom₂.elt (ρ_ f).hom = 1 :=
  eqToHom_val (Hom.comp_id f)

/-- The inverse of the right unitor has the element `1`. -/
@[simp]
theorem rightUnitor_inv_elt {x y : Obj Q A K} (f : x ⟶ y) : Hom₂.elt (ρ_ f).inv = 1 :=
  eqToHom_val (Hom.comp_id f).symm

/-- The elements of the two 2-morphisms of a 2-isomorphism multiply to `1`. -/
theorem hom_elt_mul_inv_elt {x y : Obj Q A K} {f g : x ⟶ y} (e : f ≅ g) :
    Hom₂.elt e.hom * Hom₂.elt e.inv = 1 :=
  congrArg Hom₂.elt e.hom_inv_id

/-- The invertible 2-morphism of a unit of `K` between two 1-morphisms with the same element. -/
def isoOfUnit {x y : Obj Q A K} {f g : x ⟶ y} (k : Kˣ) (h : Hom.elt f = Hom.elt g) : f ≅ g where
  hom := cell k h
  inv := cell (k⁻¹ : Kˣ) h.symm
  hom_inv_id := elt_injective (by simp)
  inv_hom_id := elt_injective (by simp)

/-- The forward 2-morphism of `isoOfUnit k h` has the element `k`. -/
@[simp]
theorem isoOfUnit_hom_elt {x y : Obj Q A K} {f g : x ⟶ y} (k : Kˣ) (h : Hom.elt f = Hom.elt g) :
    Hom₂.elt (isoOfUnit k h : f ≅ g).hom = k :=
  rfl

/-- The inverse 2-morphism of `isoOfUnit k h` has the element `k⁻¹`. -/
@[simp]
theorem isoOfUnit_inv_elt {x y : Obj Q A K} {f g : x ⟶ y} (k : Kˣ) (h : Hom.elt f = Hom.elt g) :
    Hom₂.elt (isoOfUnit k h : f ≅ g).inv = (k⁻¹ : Kˣ) :=
  rfl

/-- Functors into categories of 1-morphisms between equal objects, with the same elements on
objects and on morphisms, are equal. -/
theorem functor_heq {C : Type*} [Category C] {x y x' y' : Obj Q A K} (hx : x = x') (hy : y = y')
    (F : C ⥤ (x ⟶ y)) (G : C ⥤ (x' ⟶ y')) (hobj : ∀ c, Hom.elt (F.obj c) = Hom.elt (G.obj c))
    (hmap : ∀ {c c' : C} (α : c ⟶ c'), Hom₂.elt (F.map α) = Hom₂.elt (G.map α)) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun c => hom_ext (hobj c))
    (fun c c' α => elt_injective (by simp [hmap α])))

variable [Monoid Q]

variable (Q A K) in
/-- The data of a tensor product on the delooping: an action `act` of `Q` on `A` by additive
maps, which is the left tensor product on 1-morphisms; an action `twist` of `Q` on `K` by
multiplicative maps, on the right, which is the right tensor product on 2-morphisms; and a
function `c` of two elements of `A` with values in the units of `K`, the interchange
2-isomorphisms, which turns sums in each argument into products and is invariant under the two
actions. -/
structure TensorData where
  /-- The left tensor product of a 1-morphism by an object. -/
  act : Q → A →+ A
  act_one (a : A) : act 1 a = a
  act_mul (x y : Q) (a : A) : act (x * y) a = act x (act y a)
  /-- The right tensor product of a 2-morphism by an object. -/
  twist : Q → K →* K
  twist_one (k : K) : twist 1 k = k
  twist_mul (x y : Q) (k : K) : twist (x * y) k = twist y (twist x k)
  /-- The interchange 2-isomorphism of two 1-morphisms. -/
  c : A → A → Kˣ
  c_add_left (a a' b : A) : c (a + a') b = c a b * c a' b
  c_add_right (a b b' : A) : c a (b + b') = c a b * c a b'
  c_act_left (x : Q) (a b : A) : c (act x a) b = c a b
  c_act_right (x : Q) (a b : A) : c a (act x b) = c a b
  twist_c (x : Q) (a b : A) : twist x (c a b) = c a b

attribute [simp] TensorData.act_one TensorData.twist_one TensorData.c_act_left
  TensorData.c_act_right TensorData.twist_c

variable (D : TensorData Q A K)

/-- The interchange 2-isomorphism of `0` with a 1-morphism is `1`. -/
@[simp]
theorem TensorData.c_zero_left (b : A) : D.c 0 b = 1 := by
  have h := D.c_add_left 0 0 b
  rw [add_zero] at h
  exact left_eq_mul.1 h

/-- The interchange 2-isomorphism of a 1-morphism with `0` is `1`. -/
@[simp]
theorem TensorData.c_zero_right (a : A) : D.c a 0 = 1 := by
  have h := D.c_add_right a 0 0
  rw [add_zero] at h
  exact left_eq_mul.1 h

/-- The interchange 2-isomorphism of `-a` with `b` is the inverse of that of `a` with `b`. -/
@[simp]
theorem TensorData.c_neg_left (a b : A) : D.c (-a) b = (D.c a b)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← D.c_add_left, neg_add_cancel, D.c_zero_left]

/-- The interchange 2-isomorphism of `a` with `-b` is the inverse of that of `a` with `b`. -/
@[simp]
theorem TensorData.c_neg_right (a b : A) : D.c a (-b) = (D.c a b)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← D.c_add_right, neg_add_cancel, D.c_zero_right]

/-- The twists fix the inverses of the interchange 2-isomorphisms. -/
@[simp]
theorem TensorData.twist_c_inv (x : Q) (a b : A) :
    D.twist x ((D.c a b)⁻¹ : Kˣ) = ((D.c a b)⁻¹ : Kˣ) := by
  have h : Units.map (D.twist x) (D.c a b) = D.c a b := Units.ext (D.twist_c x a b)
  simpa using congrArg (fun u : Kˣ => ((u⁻¹ : Kˣ) : K)) h

/-- The left tensor product by an object `x`: it sends a 1-morphism `a` to `D.act x a` and
keeps the element of a 2-morphism. -/
def tensorL (x : Obj Q A K) {y z : Obj Q A K} :
    (y ⟶ z) ⥤ ((⟨x.as * y.as⟩ : Obj Q A K) ⟶ ⟨x.as * z.as⟩) where
  obj f := Hom.mk (D.act x.as (Hom.elt f)) (congrArg (x.as * ·) (Hom.eq f))
  map η := Hom₂.mk (Hom₂.elt η) (congrArg (D.act x.as) (elt₁_eq_of_hom₂ η) :)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The right tensor product by an object `y`: it keeps the element of a 1-morphism and sends
a 2-morphism `k` to `D.twist y k`. -/
def tensorR (y : Obj Q A K) {x z : Obj Q A K} :
    (x ⟶ z) ⥤ ((⟨x.as * y.as⟩ : Obj Q A K) ⟶ ⟨z.as * y.as⟩) where
  obj f := Hom.mk (Hom.elt f) (congrArg (· * y.as) (Hom.eq f))
  map η := Hom₂.mk (D.twist y.as (Hom₂.elt η)) (elt₁_eq_of_hom₂ η :)
  map_id _ := Hom₂.ext (map_one _)
  map_comp _ _ := Hom₂.ext (map_mul _ _ _)

/-- The element of the left tensor product of a 1-morphism `f` by an object `x`. -/
@[simp]
theorem tensorL_obj_elt (x : Obj Q A K) {y z : Obj Q A K} (f : y ⟶ z) :
    Hom.elt ((tensorL D x).obj f) = D.act x.as (Hom.elt f) :=
  rfl

/-- The left tensor product by an object keeps the element of a 2-morphism. -/
@[simp]
theorem tensorL_map_elt (x : Obj Q A K) {y z : Obj Q A K} {f g : y ⟶ z} (η : f ⟶ g) :
    Hom₂.elt ((tensorL D x).map η) = Hom₂.elt η :=
  rfl

/-- The right tensor product by an object keeps the element of a 1-morphism. -/
@[simp]
theorem tensorR_obj_elt (y : Obj Q A K) {x z : Obj Q A K} (f : x ⟶ z) :
    Hom.elt ((tensorR D y).obj f) = Hom.elt f :=
  rfl

/-- The element of the right tensor product of a 2-morphism `η` by an object `y`. -/
@[simp]
theorem tensorR_map_elt (y : Obj Q A K) {x z : Obj Q A K} {f g : x ⟶ z} (η : f ⟶ g) :
    Hom₂.elt ((tensorR D y).map η) = D.twist y.as (Hom₂.elt η) :=
  rfl

/-- The semistrict monoidal 2-category of the tensor data `D`: the tensor product of objects is
the multiplication of `Q`, the left tensor product of a 1-morphism `a` by an object `x` is
`D.act x a`, the right tensor product of a 2-morphism `k` by an object `y` is `D.twist y k`, the
other tensor products keep the elements, and the interchange 2-isomorphism of `a` and `b` is
`D.c a b`. -/
def monoidal : SemistrictMonoidal (Obj Q A K) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft x _ _ := tensorL D x
  tensorRight y _ _ := tensorR D y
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
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => by simp [D.act_mul]) (fun _ => by simp)
  tensorRight_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) _ _ (fun _ => by simp) (fun _ => by simp [D.twist_mul])
  tensorLeft_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => by simp) (fun _ => by simp)
  interchange {x x' _ _} f g := isoOfUnit (D.c (Hom.elt f) (Hom.elt g)) (by
    rw [comp_elt₁, comp_elt₁, tensorL_obj_elt, tensorL_obj_elt, tensorR_obj_elt, tensorR_obj_elt,
      show x.as = x'.as from Hom.eq f, add_comm])
  interchange_id_left _ _ _ g := elt_injective (by simp)
  interchange_id_right f _ := elt_injective (by simp)
  interchange_comp_left f f' g := elt_injective (by simp [D.c_add_left])
  interchange_comp_right f g g' := elt_injective (by simp [D.c_add_right, mul_comm])
  interchange_naturality_left {_ _ y y' f f'} η g := elt_injective (by
    simp only [comp_elt, whiskerLeft_elt, whiskerRight_elt, isoOfUnit_hom_elt, tensorR_map_elt]
    rw [show Hom.elt f = Hom.elt f' from elt₁_eq_of_hom₂ η, show y.as = y'.as from Hom.eq g,
      mul_comm])
  interchange_naturality_right {_ _ _ _} f {g g'} θ := elt_injective (by
    simp only [comp_elt, whiskerLeft_elt, whiskerRight_elt, isoOfUnit_hom_elt, tensorL_map_elt]
    rw [show Hom.elt g = Hom.elt g' from elt₁_eq_of_hom₂ θ, mul_comm])
  interchange_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp [D.act_mul]) (by simp [D.act_mul]) (by simp)
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) (by simp [D.act_mul]) (by simp [D.act_mul]) (by simp)
  interchange_tensorRight _ _ _ _ _ _ _ := heq_of_elt_eq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) (by simp) (by simp) (by simp)

/-- The tensor product of two objects of `monoidal D` is their product in `Q`. -/
@[simp]
theorem monoidal_tensorObj_as (x y : Obj Q A K) : ((monoidal D).tensorObj x y).as = x.as * y.as :=
  rfl

/-- The unit object of `monoidal D` is the unit of `Q`. -/
@[simp]
theorem monoidal_tensorUnit_as : ((monoidal D).tensorUnit : Obj Q A K).as = 1 :=
  rfl

/-- The left tensor product of `monoidal D` sends a 1-morphism `f` to `D.act x f`. -/
@[simp]
theorem monoidal_tensorLeft_obj_elt (x : Obj Q A K) {y z : Obj Q A K} (f : y ⟶ z) :
    Hom.elt (((monoidal D).tensorLeft x).obj f) = D.act x.as (Hom.elt f) :=
  rfl

/-- The left tensor product of `monoidal D` keeps the element of a 2-morphism. -/
@[simp]
theorem monoidal_tensorLeft_map_elt (x : Obj Q A K) {y z : Obj Q A K} {f g : y ⟶ z}
    (η : f ⟶ g) : Hom₂.elt (((monoidal D).tensorLeft x).map η) = Hom₂.elt η :=
  rfl

/-- The right tensor product of `monoidal D` keeps the element of a 1-morphism. -/
@[simp]
theorem monoidal_tensorRight_obj_elt (y : Obj Q A K) {x z : Obj Q A K} (f : x ⟶ z) :
    Hom.elt (((monoidal D).tensorRight y).obj f) = Hom.elt f :=
  rfl

/-- The right tensor product of `monoidal D` sends a 2-morphism `η` to `D.twist y η`. -/
@[simp]
theorem monoidal_tensorRight_map_elt (y : Obj Q A K) {x z : Obj Q A K} {f g : x ⟶ z}
    (η : f ⟶ g) :
    Hom₂.elt (((monoidal D).tensorRight y).map η) = D.twist y.as (Hom₂.elt η) :=
  rfl

/-- The interchange 2-isomorphism of `f` and `g` in `monoidal D` has the element `D.c f g`. -/
@[simp]
theorem monoidal_interchange_hom_elt {x x' y y' : Obj Q A K} (f : x ⟶ x') (g : y ⟶ y') :
    Hom₂.elt ((monoidal D).interchange f g).hom = D.c (Hom.elt f) (Hom.elt g) :=
  rfl

/-- The inverse of the interchange 2-isomorphism of `f` and `g` in `monoidal D` has the element
`(D.c f g)⁻¹`. -/
@[simp]
theorem monoidal_interchange_inv_elt {x x' y y' : Obj Q A K} (f : x ⟶ x') (g : y ⟶ y') :
    Hom₂.elt ((monoidal D).interchange f g).inv = ((D.c (Hom.elt f) (Hom.elt g))⁻¹ : Kˣ) :=
  rfl

/-- The action of the inverse of an element of a group undoes its action. -/
@[simp]
theorem TensorData.act_inv_act {Q : Type} [Group Q] (D : TensorData Q A K) (x : Q) (a : A) :
    D.act x⁻¹ (D.act x a) = a := by
  rw [← D.act_mul, inv_mul_cancel, D.act_one]

/-- The action of an element of a group undoes the action of its inverse. -/
@[simp]
theorem TensorData.act_act_inv {Q : Type} [Group Q] (D : TensorData Q A K) (x : Q) (a : A) :
    D.act x (D.act x⁻¹ a) = a := by
  rw [← D.act_mul, mul_inv_cancel, D.act_one]

/-- The twist by the inverse of an element of a group undoes its twist. -/
@[simp]
theorem TensorData.twist_inv_twist {Q : Type} [Group Q] (D : TensorData Q A K) (x : Q) (k : K) :
    D.twist x⁻¹ (D.twist x k) = k := by
  rw [← D.twist_mul, mul_inv_cancel, D.twist_one]

/-- The twist by an element of a group undoes the twist by its inverse. -/
@[simp]
theorem TensorData.twist_twist_inv {Q : Type} [Group Q] (D : TensorData Q A K) (x : Q) (k : K) :
    D.twist x (D.twist x⁻¹ k) = k := by
  rw [← D.twist_mul, inv_mul_cancel, D.twist_one]

variable (Q A K) in
/-- The tensor data with trivial actions of `Q` on `A` and on `K` and identity interchange
2-isomorphisms. -/
def trivialData : TensorData Q A K where
  act _ := AddMonoidHom.id A
  act_one _ := rfl
  act_mul _ _ _ := rfl
  twist _ := MonoidHom.id K
  twist_one _ := rfl
  twist_mul _ _ _ := rfl
  c _ _ := 1
  c_add_left _ _ _ := (mul_one 1).symm
  c_add_right _ _ _ := (mul_one 1).symm
  c_act_left _ _ _ := rfl
  c_act_right _ _ _ := rfl
  twist_c _ _ _ := rfl

/-- The trivial tensor data act trivially on 1-morphisms. -/
@[simp]
theorem trivialData_act (x : Q) (a : A) : (trivialData Q A K).act x a = a :=
  rfl

/-- The trivial tensor data act trivially on 2-morphisms. -/
@[simp]
theorem trivialData_twist (x : Q) (k : K) : (trivialData Q A K).twist x k = k :=
  rfl

/-- The interchange 2-isomorphisms of the trivial tensor data are identities. -/
@[simp]
theorem trivialData_c (a b : A) : (trivialData Q A K).c a b = 1 :=
  rfl

/-- The tensor data of the two signs acting on the rational numbers: a sign `u` sends a rational
number `k` to `k ^ u`, which is `k` or its inverse, the signs act trivially on the integers, and
the interchange 2-isomorphisms are identities. -/
def zpowData : TensorData ℤˣ ℤ ℚ where
  act _ := AddMonoidHom.id ℤ
  act_one _ := rfl
  act_mul _ _ _ := rfl
  twist u := ⟨⟨fun k => k ^ (u : ℤ), one_zpow _⟩, fun a b => mul_zpow a b _⟩
  twist_one k := zpow_one k
  twist_mul x y k := by
    change k ^ ((x * y : ℤˣ) : ℤ) = (k ^ (x : ℤ)) ^ (y : ℤ)
    rw [Units.val_mul, zpow_mul]
  c _ _ := 1
  c_add_left _ _ _ := (mul_one 1).symm
  c_add_right _ _ _ := (mul_one 1).symm
  c_act_left _ _ _ := rfl
  c_act_right _ _ _ := rfl
  twist_c _ _ _ := one_zpow _

/-- The sign `u` sends the 2-morphism `k` of `zpowData` to `k ^ u`. -/
@[simp]
theorem zpowData_twist (u : ℤˣ) (k : ℚ) : zpowData.twist u k = k ^ (u : ℤ) :=
  rfl

/-- The signs act trivially on the 1-morphisms of `zpowData`. -/
@[simp]
theorem zpowData_act (u : ℤˣ) (a : ℤ) : zpowData.act u a = a :=
  rfl

/-- The interchange 2-isomorphisms of `zpowData` are identities. -/
@[simp]
theorem zpowData_c (a b : ℤ) : zpowData.c a b = 1 :=
  rfl

/-- The tensor data of the two signs acting on the integers: a sign `u` sends an integer `a`
to `u * a`, the signs act trivially on the rational numbers, and the interchange
2-isomorphisms are identities. -/
def signData : TensorData ℤˣ ℤ ℚ where
  act u := AddMonoidHom.mulLeft (u : ℤ)
  act_one a := one_mul a
  act_mul x y a := by
    change ((x * y : ℤˣ) : ℤ) * a = (x : ℤ) * ((y : ℤ) * a)
    rw [Units.val_mul, mul_assoc]
  twist _ := MonoidHom.id ℚ
  twist_one _ := rfl
  twist_mul _ _ _ := rfl
  c _ _ := 1
  c_add_left _ _ _ := (mul_one 1).symm
  c_add_right _ _ _ := (mul_one 1).symm
  c_act_left _ _ _ := rfl
  c_act_right _ _ _ := rfl
  twist_c _ _ _ := rfl

/-- The semistrict monoidal 2-category of the two signs acting on the integers: the objects are
the signs `1` and `-1`, the 1-morphisms from an object to itself are the integers, the
2-morphisms from a 1-morphism to itself are the rational numbers, the left tensor product of a
1-morphism `a` by a sign `u` is `u * a`, the right tensor product is `a`, and the interchange
2-isomorphisms are identities. -/
def signMonoidal : SemistrictMonoidal (Obj ℤˣ ℤ ℚ) :=
  monoidal signData

/-- The tensor product of two objects of `signMonoidal` is their product. -/
@[simp]
theorem signMonoidal_tensorObj_as (x y : Obj ℤˣ ℤ ℚ) :
    (signMonoidal.tensorObj x y).as = x.as * y.as :=
  rfl

/-- The unit object of `signMonoidal` is the sign `1`. -/
@[simp]
theorem signMonoidal_tensorUnit_as : (signMonoidal.tensorUnit : Obj ℤˣ ℤ ℚ).as = 1 :=
  rfl

/-- The left tensor product of `signMonoidal` by a sign `u` sends a 1-morphism `a` to
`u * a`. -/
@[simp]
theorem signMonoidal_tensorLeft_obj_elt (x : Obj ℤˣ ℤ ℚ) {y z : Obj ℤˣ ℤ ℚ} (f : y ⟶ z) :
    Hom.elt ((signMonoidal.tensorLeft x).obj f) = (x.as : ℤ) * Hom.elt f :=
  rfl

/-- The left tensor product of `signMonoidal` keeps the element of a 2-morphism. -/
@[simp]
theorem signMonoidal_tensorLeft_map_elt (x : Obj ℤˣ ℤ ℚ) {y z : Obj ℤˣ ℤ ℚ} {f g : y ⟶ z}
    (η : f ⟶ g) : Hom₂.elt ((signMonoidal.tensorLeft x).map η) = Hom₂.elt η :=
  rfl

/-- The right tensor product of `signMonoidal` keeps the element of a 1-morphism. -/
@[simp]
theorem signMonoidal_tensorRight_obj_elt (y : Obj ℤˣ ℤ ℚ) {x z : Obj ℤˣ ℤ ℚ} (f : x ⟶ z) :
    Hom.elt ((signMonoidal.tensorRight y).obj f) = Hom.elt f :=
  rfl

/-- The right tensor product of `signMonoidal` keeps the element of a 2-morphism. -/
@[simp]
theorem signMonoidal_tensorRight_map_elt (y : Obj ℤˣ ℤ ℚ) {x z : Obj ℤˣ ℤ ℚ} {f g : x ⟶ z}
    (η : f ⟶ g) : Hom₂.elt ((signMonoidal.tensorRight y).map η) = Hom₂.elt η :=
  rfl

/-- The interchange 2-isomorphisms of `signMonoidal` have the element `1`. -/
@[simp]
theorem signMonoidal_interchange_hom_elt {x x' y y' : Obj ℤˣ ℤ ℚ} (f : x ⟶ x') (g : y ⟶ y') :
    Hom₂.elt (signMonoidal.interchange f g).hom = 1 :=
  rfl

end ActionDeloop
