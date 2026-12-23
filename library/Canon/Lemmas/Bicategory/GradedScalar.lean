import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# The semistrict monoidal 2-category of scalars graded by a monoid

Let `Q` be a monoid and `K` a commutative monoid with zero.  The elements of `Q` are the
objects of a strict 2-category in which a 1-morphism `x ⟶ y` is a scalar in `K`, required to be
zero when `x ≠ y`, and a 2-morphism `f ⟶ g` is again a scalar in `K`, required to be zero when
`f ≠ g`; 1-morphisms and 2-morphisms compose by multiplication.  So every pair of objects is
joined by the zero 1-morphism, every pair of parallel 1-morphisms is joined by the zero
2-morphism, and two parallel 1-morphisms are isomorphic only if they are equal, as soon as
`0 ≠ 1` in `K`.

Objects are tensored by the multiplication of `Q`, and a 1-morphism or a 2-morphism tensored
with an object keeps its scalar.  This is a semistrict monoidal 2-category, with identity
interchange 2-isomorphisms.

## Main definitions

* `GradedScalar.Obj Q K`, `GradedScalar.Hom`, `GradedScalar.Hom₂`: the objects, the 1-morphisms
  and the 2-morphisms.
* `GradedScalar.val`, `GradedScalar.val₂`: the scalar of a 1-morphism and of a 2-morphism.
* `GradedScalar.semistrict Q K`: the semistrict monoidal 2-category.
-/

open CategoryTheory Bicategory

namespace GradedScalar

/-- An object of the 2-category of scalars graded by `Q`: an element of `Q`. -/
@[ext]
structure Obj (Q K : Type) : Type where
  /-- The element of `Q`. -/
  as : Q

variable {Q K : Type}

/-- A 1-morphism of the 2-category of scalars graded by `Q`: an element of `K` which is zero
unless the two objects are equal. -/
@[ext]
structure Hom [Zero K] (x y : Obj Q K) : Type where
  /-- The element of `K`. -/
  val : K
  eq_or : x = y ∨ val = 0

/-- A 2-morphism of the 2-category of scalars graded by `Q`: an element of `K` which is zero
unless the two 1-morphisms are equal. -/
@[ext]
structure Hom₂ [Zero K] {x y : Obj Q K} (f g : Hom x y) : Type where
  /-- The element of `K`. -/
  val : K
  eq_or : f = g ∨ val = 0

variable [CommMonoidWithZero K]

/-- The category of the 1-morphisms between two objects: identities are `1` and composition is
multiplication in `K`. -/
instance (x y : Obj Q K) : Category (Hom x y) where
  Hom f g := Hom₂ f g
  id _ := ⟨1, Or.inl rfl⟩
  comp η θ := ⟨η.val * θ.val, by
    rcases η.eq_or with rfl | h
    · exact θ.eq_or.imp id fun h' => by rw [h', mul_zero]
    · exact Or.inr (by rw [h, zero_mul])⟩
  id_comp _ := Hom₂.ext (one_mul _)
  comp_id _ := Hom₂.ext (mul_one _)
  assoc _ _ _ := Hom₂.ext (mul_assoc _ _ _)

/-- The identity 2-morphism has the scalar `1`. -/
@[simp]
theorem id_val {x y : Obj Q K} (f : Hom x y) : (𝟙 f : f ⟶ f).val = 1 :=
  rfl

/-- The scalar of a vertical composite of 2-morphisms is the product of their scalars. -/
@[simp]
theorem comp_val {x y : Obj Q K} {f g h : Hom x y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).val = η.val * θ.val :=
  rfl

/-- The 2-morphism `eqToHom` of an equality of 1-morphisms has the scalar `1`. -/
@[simp]
theorem eqToHom_val {x y : Obj Q K} {f g : Hom x y} (h : f = g) :
    (eqToHom h : f ⟶ g).val = 1 := by
  subst h
  rfl

/-- The composite of two 1-morphisms: the product of their scalars. -/
def Hom.comp {x y z : Obj Q K} (f : Hom x y) (g : Hom y z) : Hom x z :=
  ⟨f.val * g.val, by
    rcases f.eq_or with rfl | h
    · exact g.eq_or.imp id fun h' => by rw [h', mul_zero]
    · exact Or.inr (by rw [h, zero_mul])⟩

/-- The identity 1-morphism: the scalar `1`. -/
def Hom.id (x : Obj Q K) : Hom x x :=
  ⟨1, Or.inl rfl⟩

/-- Whiskering on the left keeps the scalar of a 2-morphism. -/
def whiskerL {x y z : Obj Q K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) :
    f.comp g ⟶ f.comp h :=
  ⟨η.val, η.eq_or.imp (fun e => by rw [e]) _root_.id⟩

/-- Whiskering on the right keeps the scalar of a 2-morphism. -/
def whiskerR {x y z : Obj Q K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) :
    f.comp h ⟶ g.comp h :=
  ⟨η.val, η.eq_or.imp (fun e => by rw [e]) _root_.id⟩

/-- The scalar of a 2-morphism whiskered on the left. -/
@[simp]
theorem whiskerL_val {x y z : Obj Q K} (f : Hom x y) {g h : Hom y z} (η : g ⟶ h) :
    (whiskerL f η).val = η.val :=
  rfl

/-- The scalar of a 2-morphism whiskered on the right. -/
@[simp]
theorem whiskerR_val {x y z : Obj Q K} {f g : Hom x y} (η : f ⟶ g) (h : Hom y z) :
    (whiskerR η h).val = η.val :=
  rfl

/-- Composition of 1-morphisms is associative. -/
theorem Hom.assoc {w x y z : Obj Q K} (f : Hom w x) (g : Hom x y) (h : Hom y z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext (mul_assoc _ _ _)

/-- The identity 1-morphism is a left unit for composition. -/
theorem Hom.id_comp {x y : Obj Q K} (f : Hom x y) : (Hom.id x).comp f = f :=
  Hom.ext (one_mul _)

/-- The identity 1-morphism is a right unit for composition. -/
theorem Hom.comp_id {x y : Obj Q K} (f : Hom x y) : f.comp (Hom.id y) = f :=
  Hom.ext (mul_one _)

/-- The 2-category of scalars graded by `Q`: 1-morphisms and 2-morphisms compose by
multiplication in `K`, and the associator and the unitors are identities. -/
instance : Bicategory (Obj Q K) where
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

/-- The 2-category of scalars graded by `Q` is strict. -/
instance : Bicategory.Strict (Obj Q K) where
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The scalar of a 1-morphism. -/
def val {x y : Obj Q K} (f : x ⟶ y) : K :=
  Hom.val f

/-- The scalar of a 2-morphism. -/
def val₂ {x y : Obj Q K} {f g : x ⟶ y} (η : f ⟶ g) : K :=
  Hom₂.val η

/-- The 1-morphism of a scalar which is zero unless the two objects are equal. -/
def hom {x y : Obj Q K} (r : K) (h : x = y ∨ r = 0) : x ⟶ y :=
  Hom.mk r h

/-- The 2-morphism of a scalar which is zero unless the two 1-morphisms are equal. -/
def cell {x y : Obj Q K} {f g : x ⟶ y} (r : K) (h : f = g ∨ r = 0) : f ⟶ g :=
  Hom₂.mk r h

/-- The scalar of the 1-morphism of a scalar. -/
@[simp]
theorem val_hom {x y : Obj Q K} (r : K) (h : x = y ∨ r = 0) : val (hom r h) = r :=
  rfl

/-- The scalar of the 2-morphism of a scalar. -/
@[simp]
theorem val₂_cell {x y : Obj Q K} {f g : x ⟶ y} (r : K) (h : f = g ∨ r = 0) :
    val₂ (cell r h) = r :=
  rfl

/-- Two parallel 1-morphisms with the same scalar are equal. -/
theorem hom_ext {x y : Obj Q K} {f g : x ⟶ y} (h : val f = val g) : f = g :=
  Hom.ext h

/-- Two 2-morphisms between the same 1-morphisms with the same scalar are equal. -/
theorem cell_ext {x y : Obj Q K} {f g : x ⟶ y} {η θ : f ⟶ g} (h : val₂ η = val₂ θ) : η = θ :=
  Hom₂.ext h

/-- A 1-morphism between two different objects is zero. -/
theorem val_eq_zero {x y : Obj Q K} (f : x ⟶ y) (h : x ≠ y) : val f = 0 :=
  (Hom.eq_or f).resolve_left h

/-- A 2-morphism between two different 1-morphisms is zero. -/
theorem val₂_eq_zero {x y : Obj Q K} {f g : x ⟶ y} (η : f ⟶ g) (h : f ≠ g) : val₂ η = 0 :=
  (Hom₂.eq_or η).resolve_left h

/-- There is a 1-morphism between any two objects: the zero scalar. -/
theorem nonempty_hom (x y : Obj Q K) : Nonempty (x ⟶ y) :=
  ⟨hom 0 (Or.inr rfl)⟩

/-- There is a 2-morphism between any two parallel 1-morphisms: the zero scalar. -/
theorem nonempty_cell {x y : Obj Q K} (f g : x ⟶ y) : Nonempty (f ⟶ g) :=
  ⟨cell 0 (Or.inr rfl)⟩

/-- The scalar of an identity 1-morphism is `1`. -/
@[simp]
theorem val_id (x : Obj Q K) : val (𝟙 x) = 1 :=
  rfl

/-- The scalar of a composite of 1-morphisms is the product of their scalars. -/
@[simp]
theorem val_comp {x y z : Obj Q K} (f : x ⟶ y) (g : y ⟶ z) : val (f ≫ g) = val f * val g :=
  rfl

/-- The scalar of the 1-morphism `eqToHom` of an equality of objects is `1`. -/
@[simp]
theorem val_eqToHom {x y : Obj Q K} (h : x = y) : val (eqToHom h) = 1 := by
  subst h
  rfl

/-- The scalar of an identity 2-morphism is `1`. -/
@[simp]
theorem val₂_id {x y : Obj Q K} (f : x ⟶ y) : val₂ (𝟙 f) = 1 :=
  rfl

/-- The scalar of a vertical composite of 2-morphisms is the product of their scalars. -/
@[simp]
theorem val₂_comp {x y : Obj Q K} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    val₂ (η ≫ θ) = val₂ η * val₂ θ :=
  rfl

/-- The scalar of the 2-morphism `eqToHom` of an equality of 1-morphisms is `1`. -/
@[simp]
theorem val₂_eqToHom {x y : Obj Q K} {f g : x ⟶ y} (h : f = g) : val₂ (eqToHom h) = 1 :=
  eqToHom_val h

/-- Whiskering on the left by a 1-morphism keeps the scalar of a 2-morphism. -/
@[simp]
theorem val₂_whiskerLeft {x y z : Obj Q K} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    val₂ (f ◁ η) = val₂ η :=
  rfl

/-- Whiskering on the right by a 1-morphism keeps the scalar of a 2-morphism. -/
@[simp]
theorem val₂_whiskerRight {x y z : Obj Q K} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    val₂ (η ▷ h) = val₂ η :=
  rfl

/-- The associator has the scalar `1`. -/
@[simp]
theorem val₂_associator_hom {w x y z : Obj Q K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    val₂ (α_ f g h).hom = 1 :=
  eqToHom_val (Hom.assoc f g h)

/-- The inverse of the associator has the scalar `1`. -/
@[simp]
theorem val₂_associator_inv {w x y z : Obj Q K} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    val₂ (α_ f g h).inv = 1 :=
  eqToHom_val (Hom.assoc f g h).symm

/-- Two isomorphic parallel 1-morphisms are equal, when `0 ≠ 1` in `K`: the scalars of the two
2-morphisms of an isomorphism multiply to `1`, so they are not zero. -/
theorem eq_of_iso [Nontrivial K] {x y : Obj Q K} {f g : x ⟶ y} (e : f ≅ g) : f = g := by
  by_contra hne
  have h : val₂ e.hom * val₂ e.inv = 1 := congrArg val₂ e.hom_inv_id
  rw [val₂_eq_zero e.hom hne, zero_mul] at h
  exact zero_ne_one h

/-- Functors into categories of 1-morphisms between equal objects, with the same scalars on
objects and on morphisms, are equal. -/
theorem functor_heq {C : Type*} [Category C] {x y x' y' : Obj Q K} (hx : x = x') (hy : y = y')
    (F : C ⥤ (x ⟶ y)) (G : C ⥤ (x' ⟶ y')) (hobj : ∀ c, val (F.obj c) = val (G.obj c))
    (hmap : ∀ {c c' : C} (α : c ⟶ c'), val₂ (F.map α) = val₂ (G.map α)) : HEq F G := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun c => hom_ext (hobj c))
    (fun c c' α => cell_ext (by simp [hmap α])))

/-- 2-morphisms with the same scalar, between 1-morphisms with the same scalars between equal
objects, are equal. -/
theorem cell_heq {x y x' y' : Obj Q K} {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : val f = val f') (hg : val g = val g') {η : f ⟶ g} {θ : f' ⟶ g'}
    (h : val₂ η = val₂ θ) : HEq η θ := by
  subst hx hy
  obtain rfl : f = f' := hom_ext hf
  obtain rfl : g = g' := hom_ext hg
  exact heq_of_eq (cell_ext h)

/-- The functor between categories of 1-morphisms given by a map `t` of the objects: it keeps
the scalars. -/
def tensor (t : Q → Q) {x y : Obj Q K} : (x ⟶ y) ⥤ ((⟨t x.as⟩ : Obj Q K) ⟶ ⟨t y.as⟩) where
  obj f := Hom.mk (val f) ((Hom.eq_or f).imp (fun h => by rw [h]) _root_.id)
  map η := Hom₂.mk (val₂ η) ((Hom₂.eq_or η).imp (fun h => by rw [h]) _root_.id)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor of a map of the objects keeps the scalar of a 1-morphism. -/
@[simp]
theorem val_tensor_obj (t : Q → Q) {x y : Obj Q K} (f : x ⟶ y) :
    val ((tensor t).obj f) = val f :=
  rfl

/-- The functor of a map of the objects keeps the scalar of a 2-morphism. -/
@[simp]
theorem val₂_tensor_map (t : Q → Q) {x y : Obj Q K} {f g : x ⟶ y} (η : f ⟶ g) :
    val₂ ((tensor t).map η) = val₂ η :=
  rfl

variable (Q K) [Monoid Q]

/-- The semistrict monoidal 2-category of scalars graded by a monoid `Q`.  An object is an
element of `Q`; a 1-morphism `x ⟶ y` is a scalar in `K`, zero when `x ≠ y`; a 2-morphism is a
scalar in `K`, zero when its two 1-morphisms differ.  Objects are tensored by the multiplication
of `Q`, with unit object `1`, a 1-morphism or 2-morphism tensored with an object keeps its
scalar, and the interchange 2-isomorphisms are identities. -/
def semistrict : SemistrictMonoidal (Obj Q K) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft x _ _ := tensor (x.as * ·)
  tensorRight y _ _ := tensor (· * y.as)
  tensorLeft_id _ _ := hom_ext rfl
  tensorLeft_comp _ _ _ _ _ _ := hom_ext rfl
  tensorLeft_whiskerLeft := by intros; exact cell_ext (by simp)
  tensorLeft_whiskerRight := by intros; exact cell_ext (by simp)
  tensorRight_id _ _ := hom_ext rfl
  tensorRight_comp _ _ _ _ _ _ := hom_ext rfl
  tensorRight_whiskerLeft := by intros; exact cell_ext (by simp)
  tensorRight_whiskerRight := by intros; exact cell_ext (by simp)
  tensorObj_unit_left _ := Obj.ext (one_mul _)
  tensorObj_unit_right _ := Obj.ext (mul_one _)
  tensorObj_assoc _ _ _ := Obj.ext (mul_assoc _ _ _)
  tensorLeft_unit _ _ := functor_heq (Obj.ext (one_mul _)) (Obj.ext (one_mul _)) _ _
    (fun _ => rfl) (fun _ => rfl)
  tensorRight_unit _ _ := functor_heq (Obj.ext (mul_one _)) (Obj.ext (mul_one _)) _ _
    (fun _ => rfl) (fun _ => rfl)
  tensorLeft_tensorLeft _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => rfl) (fun _ => rfl)
  tensorRight_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) _ _ (fun _ => rfl) (fun _ => rfl)
  tensorLeft_tensorRight _ _ _ _ := functor_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) _ _ (fun _ => rfl) (fun _ => rfl)
  interchange _ _ := eqToIso (hom_ext (mul_comm _ _))
  interchange_id_left _ _ _ _ := cell_ext (by simp)
  interchange_id_right _ _ := cell_ext (by simp)
  interchange_comp_left _ _ _ := cell_ext (by simp)
  interchange_comp_right _ _ _ := cell_ext (by simp)
  interchange_naturality_left := by intros; exact cell_ext (by simp [mul_comm])
  interchange_naturality_right := by intros; exact cell_ext (by simp [mul_comm])
  interchange_tensorLeft _ _ _ _ _ _ _ := cell_heq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) rfl rfl (by simp)
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := cell_heq (Obj.ext (mul_assoc _ _ _))
    (Obj.ext (mul_assoc _ _ _)) rfl rfl (by simp)
  interchange_tensorRight _ _ _ _ _ _ _ := cell_heq (Obj.ext (mul_assoc _ _ _).symm)
    (Obj.ext (mul_assoc _ _ _).symm) rfl rfl (by simp)

/-- Tensoring a 1-morphism with an object on the left keeps its scalar. -/
@[simp]
theorem val_tensorLeft (a : Obj Q K) {x y : Obj Q K} (f : x ⟶ y) :
    val (((semistrict Q K).tensorLeft a).obj f) = val f :=
  rfl

/-- Tensoring a 1-morphism with an object on the right keeps its scalar. -/
@[simp]
theorem val_tensorRight (a : Obj Q K) {x y : Obj Q K} (f : x ⟶ y) :
    val (((semistrict Q K).tensorRight a).obj f) = val f :=
  rfl

end GradedScalar
