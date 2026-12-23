import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.Tactic.Abel

/-!
# The double delooping of an abelian group

For an abelian group `A`, the bicategory `B²A` has one object, one 1-cell and the elements of `A`
as 2-cells; both compositions of 2-cells are the addition of `A`.

* `CategoryTheory.Bicategory.DoubleDeloop A`: the bicategory `B²A`; `DoubleDeloop.val` reads a
  2-cell as an element of `A`.
* `DoubleDeloop.tensor c φ`: the homomorphism `B²A × B²A ⥤ᵖ B²A` that sends a pair of 2-cells
  `(η, θ)` to `η + φ θ`, with composition constraint `c`.
* `DoubleDeloop.trans`, `DoubleDeloop.modIso`, `DoubleDeloop.equiv`: strong transformations,
  invertible modifications and adjoint equivalences between homomorphisms into `B²A`, from
  their 2-cells in `A`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The objects of the double delooping `B²A` of an abelian group `A`: a single object. -/
structure DoubleDeloop (A : Type u) : Type where

namespace DoubleDeloop

section Homomorphisms

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
  {B₃ : Type u₃} [Bicategory.{w₃, v₃} B₃]

/-- A composite of two homomorphisms acts on 2-cells by the two in turn. -/
@[simp] theorem comp_map₂ (F : B₁ ⥤ᵖ B₂) (H : B₂ ⥤ᵖ B₃) {X Y : B₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    (F.comp H).map₂ η = H.map₂ (F.map₂ η) := rfl

/-- The identity homomorphism fixes objects. -/
@[simp] theorem id_obj (X : B₁) : (Pseudofunctor.id B₁).obj X = X := rfl

/-- The identity homomorphism fixes 1-cells. -/
@[simp] theorem id_map {X Y : B₁} (f : X ⟶ Y) : (Pseudofunctor.id B₁).map f = f := rfl

/-- The identity homomorphism fixes 2-cells. -/
@[simp] theorem id_map₂ {X Y : B₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Pseudofunctor.id B₁).map₂ η = η := rfl

end Homomorphisms

/-- The 1-cells of `B²A`: a single 1-cell. -/
structure Cell (A : Type u) : Type where

variable {A : Type u} [AddCommGroup A]

/-- The category of 1-cells of `B²A`: its morphisms are the elements of `A`, composed by
addition. -/
instance : Category.{u} (Cell A) where
  Hom _ _ := A
  id _ := (0 : A)
  comp a b := (a + b : A)
  id_comp a := zero_add (a : A)
  comp_id a := add_zero (a : A)
  assoc a b c := add_assoc (a : A) b c

/-- The bicategory `B²A`: one object, one 1-cell, 2-cells the elements of `A`; vertical and
horizontal composition of 2-cells are the addition of `A`, and the associator and the unitors
are `0`. -/
instance : Bicategory.{u, 0} (DoubleDeloop A) where
  Hom _ _ := Cell A
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intro _ _ _ _ η; exact ((zero_add _).trans (add_zero (η : A))).symm
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ η; exact ((zero_add _).trans (add_zero (η : A))).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intro _ _ _ _ η; exact ((zero_add _).trans (add_zero (η : A))).symm
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η _ _; exact ((zero_add _).trans (add_zero (η : A))).symm
  whisker_assoc := by
    intro _ _ _ _ _ _ _ η _; exact ((zero_add _).trans (add_zero (η : A))).symm
  whisker_exchange := by intro _ _ _ _ _ _ _ η θ; exact add_comm (θ : A) η
  pentagon := by intros; exact congrArg (fun a : A => (0 : A) + a) (add_zero (0 : A))
  triangle := by intros; exact add_zero (0 : A)

variable (A) in
/-- The element of `A` that a 2-cell of `B²A` is. -/
def val (a : A) : A := a

variable (A) in
/-- The object of `B²A`. -/
def pt : DoubleDeloop A := ⟨⟩

variable {x y : DoubleDeloop A}

/-- The 2-cell of `B²A` that an element of `A` is. -/
def cell (f g : x ⟶ y) (a : A) : f ⟶ g := a

/-- The invertible 2-cell of `B²A` that an element of `A` is. -/
def isoOf {f g : x ⟶ y} (a : A) : f ≅ g where
  hom := cell f g a
  inv := cell g f (-a)
  hom_inv_id := add_neg_cancel a
  inv_hom_id := neg_add_cancel a

/-- Two parallel 2-cells of `B²A` with the same element of `A` are equal. -/
theorem val_injective {f g : x ⟶ y} {η θ : f ⟶ g} (h : val A η = val A θ) : η = θ := h

/-- The 2-cell of the element `a` is `a`. -/
@[simp] theorem val_cell (f g : x ⟶ y) (a : A) : val A (cell f g a) = a := rfl

/-- The invertible 2-cell of the element `a` is `a`. -/
@[simp] theorem val_isoOf_hom {f g : x ⟶ y} (a : A) : val A (isoOf (f := f) (g := g) a).hom = a :=
  rfl

/-- The inverse of the invertible 2-cell of the element `a` is `-a`. -/
@[simp] theorem val_isoOf_inv {f g : x ⟶ y} (a : A) :
    val A (isoOf (f := f) (g := g) a).inv = -a := rfl

/-- Identity 2-cells of `B²A` are `0`. -/
@[simp] theorem val_id (f : x ⟶ y) : val A (𝟙 f) = 0 := rfl

/-- Vertical composition of 2-cells of `B²A` is addition. -/
@[simp] theorem val_comp {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    val A (η ≫ θ) = val A η + val A θ := rfl

/-- Left whiskering in `B²A` does not change a 2-cell. -/
@[simp] theorem val_whiskerLeft {z : DoubleDeloop A} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    val A (f ◁ η) = val A η := rfl

/-- Right whiskering in `B²A` does not change a 2-cell. -/
@[simp] theorem val_whiskerRight {z : DoubleDeloop A} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    val A (η ▷ h) = val A η := rfl

/-- The associator of `B²A` is `0`. -/
@[simp] theorem val_associator_hom {z w : DoubleDeloop A} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) :
    val A (α_ f g h).hom = 0 := rfl

/-- The inverse associator of `B²A` is `0`. -/
@[simp] theorem val_associator_inv {z w : DoubleDeloop A} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) :
    val A (α_ f g h).inv = 0 := rfl

/-- The left unitor of `B²A` is `0`. -/
@[simp] theorem val_leftUnitor_hom (f : x ⟶ y) : val A (λ_ f).hom = 0 := rfl

/-- The inverse left unitor of `B²A` is `0`. -/
@[simp] theorem val_leftUnitor_inv (f : x ⟶ y) : val A (λ_ f).inv = 0 := rfl

/-- The right unitor of `B²A` is `0`. -/
@[simp] theorem val_rightUnitor_hom (f : x ⟶ y) : val A (ρ_ f).hom = 0 := rfl

/-- The inverse right unitor of `B²A` is `0`. -/
@[simp] theorem val_rightUnitor_inv (f : x ⟶ y) : val A (ρ_ f).inv = 0 := rfl

/-- The 2-cells of `B²A` that come from equalities of 1-cells are `0`. -/
@[simp] theorem val_eqToHom {f g : x ⟶ y} (h : f = g) : val A (eqToHom h) = 0 := by
  cases h; rfl

/-- The inverse of an invertible 2-cell of `B²A` is its negative. -/
@[simp] theorem val_inv {f g : x ⟶ y} (e : f ≅ g) : val A e.inv = -val A e.hom :=
  eq_neg_of_add_eq_zero_right e.hom_inv_id

section Tensor

/-- The tensor homomorphism of `B²A` with weight `φ` and constraint `c`: a pair of 2-cells
`(η, θ)` goes to `η + φ θ`, the composition constraint is `c` and the unit constraint is
`-c`. -/
def tensor (c : A) (φ : A →+ A) : DoubleDeloop A × DoubleDeloop A ⥤ᵖ DoubleDeloop A where
  obj _ := ⟨⟩
  map _ := ⟨⟩
  map₂ η := cell _ _ (val A η.1 + φ (val A η.2))
  map₂_id _ := val_injective (by simp)
  map₂_comp η θ := val_injective (by simp; abel)
  mapId _ := isoOf (-c)
  mapComp _ _ := isoOf c
  map₂_whisker_left := by intros; exact val_injective (by simp)
  map₂_whisker_right := by intros; exact val_injective (by simp)
  map₂_associator := by intros; exact val_injective (by simp)
  map₂_left_unitor := by intros; exact val_injective (by simp)
  map₂_right_unitor := by intros; exact val_injective (by simp)

/-- The homomorphism `tensor c φ` sends the pair of 2-cells `(η, θ)` to `η + φ θ`. -/
@[simp] theorem val_tensor_map₂ (c : A) (φ : A →+ A)
    {a b : DoubleDeloop A × DoubleDeloop A} {f g : a ⟶ b} (η : f ⟶ g) :
    val A ((tensor c φ).map₂ η) = val A η.1 + φ (val A η.2) := rfl

/-- The unit constraint of `tensor c φ` is `-c`. -/
@[simp] theorem val_tensor_mapId_hom (c : A) (φ : A →+ A) (a : DoubleDeloop A × DoubleDeloop A) :
    val A ((tensor c φ).mapId a).hom = -c := rfl

/-- The inverse of the unit constraint of `tensor c φ` is `c`. -/
@[simp] theorem val_tensor_mapId_inv (c : A) (φ : A →+ A) (a : DoubleDeloop A × DoubleDeloop A) :
    val A ((tensor c φ).mapId a).inv = c := neg_neg c

/-- The composition constraint of `tensor c φ` is `c`. -/
@[simp] theorem val_tensor_mapComp_hom (c : A) (φ : A →+ A)
    {a b d : DoubleDeloop A × DoubleDeloop A} (f : a ⟶ b) (g : b ⟶ d) :
    val A ((tensor c φ).mapComp f g).hom = c := rfl

/-- The inverse of the composition constraint of `tensor c φ` is `-c`. -/
@[simp] theorem val_tensor_mapComp_inv (c : A) (φ : A →+ A)
    {a b d : DoubleDeloop A × DoubleDeloop A} (f : a ⟶ b) (g : b ⟶ d) :
    val A ((tensor c φ).mapComp f g).inv = -c := rfl

variable (A) in
/-- The two weights used for examples of tensor homomorphisms of `B²A`: the identity of `A` for
`true` and the zero map for `false`. -/
def weight (b : Bool) : A →+ A := bif b then AddMonoidHom.id A else 0

/-- The weight of `true` is the identity. -/
@[simp] theorem weight_true (a : A) : weight A true a = a := rfl

/-- The weight of `false` is zero. -/
@[simp] theorem weight_false (a : A) : weight A false a = 0 := rfl

/-- Both weights are idempotent. -/
@[simp] theorem weight_weight (b : Bool) (a : A) : weight A b (weight A b a) = weight A b a := by
  cases b <;> simp

end Tensor

section Transformation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ DoubleDeloop A}

/-- A strong transformation between homomorphisms into `B²A`: its naturality 2-cells are the
elements `n f`, subject to the three laws of a strong transformation. -/
def trans (n : ∀ {a b : B}, (a ⟶ b) → A)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      val A (F.map₂ η) + n g = n f + val A (G.map₂ η))
    (hid : ∀ a : B, n (𝟙 a) + val A (G.mapId a).hom = val A (F.mapId a).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      n (f ≫ g) + val A (G.mapComp f g).hom = val A (F.mapComp f g).hom + (n g + n f)) :
    F ⟶ G where
  app _ := ⟨⟩
  naturality f := isoOf (n f)
  naturality_naturality η := val_injective (by simpa using h₂ η)
  naturality_id a := val_injective (by simpa using hid a)
  naturality_comp f g := val_injective (by simpa using hcomp f g)

/-- The naturality 2-cells of `trans n h₂ hid hcomp` are the elements `n f`. -/
@[simp] theorem val_trans_naturality_hom (n : ∀ {a b : B}, (a ⟶ b) → A)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      val A (F.map₂ η) + n g = n f + val A (G.map₂ η))
    (hid : ∀ a : B, n (𝟙 a) + val A (G.mapId a).hom = val A (F.mapId a).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      n (f ≫ g) + val A (G.mapComp f g).hom = val A (F.mapComp f g).hom + (n g + n f))
    {a b : B} (f : a ⟶ b) :
    val A ((trans n h₂ hid hcomp).naturality f).hom = n f := rfl

/-- The naturality 2-cells of an identity transformation into `B²A` are `0`. -/
@[simp] theorem val_id_naturality_hom {a b : B} (f : a ⟶ b) :
    val A ((𝟙 F : F ⟶ F).naturality f).hom = (0 : A) := by
  simp

/-- The naturality 2-cells of a composite of transformations into `B²A` add up. -/
@[simp] theorem val_comp_naturality_hom {H : B ⥤ᵖ DoubleDeloop A} (η : F ⟶ G) (θ : G ⟶ H)
    {a b : B} (f : a ⟶ b) :
    val A ((η ≫ θ).naturality f).hom = val A (η.naturality f).hom + val A (θ.naturality f).hom := by
  simp

/-- An invertible modification between transformations into `B²A`: its components are the
elements `m a`. -/
def modIso {η θ : F ⟶ G} (m : B → A)
    (h : ∀ {a b : B} (f : a ⟶ b),
      m b + val A (θ.naturality f).hom = val A (η.naturality f).hom + m a) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => isoOf (m a))
    (fun f => val_injective (by simpa using h f))

/-- The components of `modIso m h` are the elements `m a`. -/
@[simp] theorem val_modIso_hom_app {η θ : F ⟶ G} (m : B → A)
    (h : ∀ {a b : B} (f : a ⟶ b),
      m b + val A (θ.naturality f).hom = val A (η.naturality f).hom + m a) (a : B) :
    val A ((modIso m h).hom.as.app a) = m a := rfl

/-- The components of the inverse of `modIso m h` are the elements `-m a`. -/
@[simp] theorem val_modIso_inv_app {η θ : F ⟶ G} (m : B → A)
    (h : ∀ {a b : B} (f : a ⟶ b),
      m b + val A (θ.naturality f).hom = val A (η.naturality f).hom + m a) (a : B) :
    val A ((modIso m h).inv.as.app a) = -m a := rfl

/-- An adjoint equivalence between homomorphisms into `B²A`: the naturality 2-cells of its
transformation are the elements `n f`, those of the inverse are `-n f`, the unit is the
constant modification `e` and the counit is `-e`. -/
def equiv (n : ∀ {a b : B}, (a ⟶ b) → A)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      val A (F.map₂ η) + n g = n f + val A (G.map₂ η))
    (hid : ∀ a : B, n (𝟙 a) + val A (G.mapId a).hom = val A (F.mapId a).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      n (f ≫ g) + val A (G.mapComp f g).hom = val A (F.mapComp f g).hom + (n g + n f))
    (e : A) : F ≌ G where
  hom := trans n h₂ hid hcomp
  inv := trans (fun f => -n f)
    (fun {a b f g} η => by
      have h := h₂ η
      rw [← sub_eq_iff_eq_add'] at h
      rw [← h]; abel)
    (fun a => by rw [← hid a]; abel)
    (fun f g => by
      have h := hcomp f g
      rw [← sub_eq_iff_eq_add] at h
      rw [← h]; abel)
  unit := modIso (fun _ => e) (fun f => by simp)
  counit := modIso (fun _ => -e) (fun f => by simp)
  left_triangle := by
    ext a
    apply val_injective
    simp [leftZigzagIso, leftZigzag, bicategoricalComp]

end Transformation

end DoubleDeloop

end CategoryTheory.Bicategory
