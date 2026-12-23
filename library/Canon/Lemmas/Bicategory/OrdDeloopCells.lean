/-
Tests and counter-proofs of the modification laws of monoidal bicategories evaluate them in this
model, which has 1-cells between distinct objects.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.Tactic.Abel

/-!
# A preordered set of objects with an abelian group of 2-cells

For a preordered type `G` and an abelian group `A`, the bicategory `OrdDeloop G A` has the
elements of `G` as objects, exactly one 1-cell from `a` to `b` when `a ≤ b` and none otherwise,
and the elements of `A` as 2-cells between any two parallel 1-cells; 2-cells are composed by
addition, vertically and horizontally.

A family of 2-cells indexed by objects is a modification only if its values at `a` and at `b`
are related whenever `a ≤ b`, so that here the modification laws are conditions, while in a
bicategory with one 1-cell at each object they hold for every family.

* `OrdDeloop.val`, `OrdDeloop.cell`, `OrdDeloop.isoOf`: the value of a 2-cell and the 2-cell with
  a given value.
* `OrdDeloop.transOfLE`, `OrdDeloop.equivOfEq`: strong transformations and adjoint equivalences
  with naturality 2-cells `0` between homomorphisms into `OrdDeloop G A`.
* `OrdDeloop.tensor`: when `G` is a monoid whose sum is monotone, the sum of `G` on objects and
  the sum of `A` on 2-cells, a homomorphism `OrdDeloop G A × OrdDeloop G A ⥤ᵖ OrdDeloop G A`.
-/

universe w u u₁ v₁ w₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The objects of `OrdDeloop G A`: the elements of `G`. -/
@[ext] structure OrdDeloop (G : Type u) (A : Type w) : Type u where
  /-- The element of `G`. -/
  pt : G

namespace OrdDeloop

variable {G : Type u} {A : Type w}

/-- The 1-cells from `a` to `b`: a single one when `a ≤ b`, none otherwise. -/
structure Cell [LE G] (a b : OrdDeloop G A) : Type where
  /-- The source is below the target. -/
  le : a.pt ≤ b.pt

variable [Preorder G] [AddCommGroup A]

/-- The 2-cells between two parallel 1-cells are the elements of `A`, composed by addition. -/
instance (a b : OrdDeloop G A) : Category.{w} (Cell a b) where
  Hom _ _ := A
  id _ := (0 : A)
  comp x y := (x + y : A)
  id_comp x := zero_add (x : A)
  comp_id x := add_zero (x : A)
  assoc x y z := add_assoc (x : A) y z

/-- The bicategory `OrdDeloop G A`: whiskering does not change a 2-cell, and the associator
and the unitors are `0`. -/
instance : Bicategory.{w, 0} (OrdDeloop G A) where
  Hom a b := Cell a b
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.le.trans g.le⟩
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

variable {x y z t : OrdDeloop G A}

/-- The 1-cell from `x` to `y` of an inequality `x.pt ≤ y.pt`. -/
def homOfLE (h : x.pt ≤ y.pt) : x ⟶ y := ⟨h⟩

/-- A 1-cell from `x` to `y` exists only if `x.pt ≤ y.pt`. -/
theorem le_of_hom (f : x ⟶ y) : x.pt ≤ y.pt := f.le

variable (A) in
/-- The element of `A` that a 2-cell is. -/
def val (a : A) : A := a

/-- The 2-cell that an element of `A` is. -/
def cell {f g : x ⟶ y} (a : A) : f ⟶ g := a

/-- The invertible 2-cell that an element of `A` is; its inverse is the negative. -/
def isoOf {f g : x ⟶ y} (a : A) : f ≅ g where
  hom := cell a
  inv := cell (-a)
  hom_inv_id := add_neg_cancel a
  inv_hom_id := neg_add_cancel a

/-- Two parallel 2-cells with the same value are equal. -/
theorem val_injective {f g : x ⟶ y} {η θ : f ⟶ g} (h : val A η = val A θ) : η = θ := h

/-- The 2-cell `cell a` has the value `a`. -/
@[simp] theorem val_cell {f g : x ⟶ y} (a : A) : val A (cell a : f ⟶ g) = a := rfl

/-- The forward 2-cell of `isoOf a` has the value `a`. -/
@[simp] theorem val_isoOf_hom {f g : x ⟶ y} (a : A) : val A (isoOf a : f ≅ g).hom = a := rfl

/-- The inverse 2-cell of `isoOf a` has the value `-a`. -/
@[simp] theorem val_isoOf_inv {f g : x ⟶ y} (a : A) : val A (isoOf a : f ≅ g).inv = -a := rfl

/-- An identity 2-cell has the value `0`. -/
@[simp] theorem val_id (f : x ⟶ y) : val A (𝟙 f) = 0 := rfl

/-- The value of a vertical composite of 2-cells is the sum of their values. -/
@[simp↓, simp] theorem val_comp {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    val A (η ≫ θ) = val A η + val A θ := rfl

/-- Whiskering on the left does not change the value of a 2-cell. -/
@[simp↓, simp] theorem val_whiskerLeft (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    val A (f ◁ η) = val A η := rfl

/-- Whiskering on the right does not change the value of a 2-cell. -/
@[simp↓, simp] theorem val_whiskerRight {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    val A (η ▷ h) = val A η := rfl

/-- The associator has the value `0`. -/
@[simp] theorem val_associator_hom (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    val A (α_ f g h).hom = 0 := rfl

/-- The inverse of the associator has the value `0`. -/
@[simp] theorem val_associator_inv (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    val A (α_ f g h).inv = 0 := rfl

/-- The left unitor has the value `0`. -/
@[simp] theorem val_leftUnitor_hom (f : x ⟶ y) : val A (λ_ f).hom = 0 := rfl

/-- The inverse of the left unitor has the value `0`. -/
@[simp] theorem val_leftUnitor_inv (f : x ⟶ y) : val A (λ_ f).inv = 0 := rfl

/-- The right unitor has the value `0`. -/
@[simp] theorem val_rightUnitor_hom (f : x ⟶ y) : val A (ρ_ f).hom = 0 := rfl

/-- The inverse of the right unitor has the value `0`. -/
@[simp] theorem val_rightUnitor_inv (f : x ⟶ y) : val A (ρ_ f).inv = 0 := rfl

/-- The 2-cell `eqToHom` of an equality of 1-cells has the value `0`. -/
@[simp] theorem val_eqToHom {f g : x ⟶ y} (h : f = g) : val A (eqToHom h) = 0 := by
  cases h; rfl

/-- The inverse of an invertible 2-cell has the negative value. -/
@[simp] theorem val_inv {f g : x ⟶ y} (e : f ≅ g) : val A e.inv = -val A e.hom :=
  eq_neg_of_add_eq_zero_right e.hom_inv_id

section Homomorphisms

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₁} [Bicategory.{w₁, v₁} B₂]
  {B₃ : Type u₁} [Bicategory.{w₁, v₁} B₃]

/-- A composite of two homomorphisms of bicategories acts on 2-cells by the one and then the other.
-/
@[simp] theorem comp_map₂ (F : B₁ ⥤ᵖ B₂) (H : B₂ ⥤ᵖ B₃) {X Y : B₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    (F.comp H).map₂ η = H.map₂ (F.map₂ η) := rfl

/-- The identity homomorphism of a bicategory does not change a 2-cell. -/
@[simp] theorem id_map₂ {X Y : B₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Pseudofunctor.id B₁).map₂ η = η := rfl

end Homomorphisms

section Transformations

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] {F F' : X ⥤ᵖ OrdDeloop G A}

/-- The strong transformation between two homomorphisms into `OrdDeloop G A` with
`F a ≤ F' a` on objects and with the same values on 2-cells and on their constraints: its
naturality 2-cells are `0`. -/
def transOfLE (hc : ∀ a, (F.obj a).pt ≤ (F'.obj a).pt)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val A (F.map₂ η) = val A (F'.map₂ η))
    (hid : ∀ a : X, val A (F.mapId a).hom = val A (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val A (F.mapComp f g).hom = val A (F'.mapComp f g).hom) : F ⟶ F' where
  app a := ⟨hc a⟩
  naturality _ := isoOf 0
  naturality_naturality η := val_injective (by simp [h₂ η])
  naturality_id a := val_injective (by simp [hid a])
  naturality_comp f g := val_injective (by simp [hcomp f g])

/-- The naturality 2-cells of the transformation `transOfLE` have the value `0`. -/
@[simp] theorem val_transOfLE_naturality_hom (hc : ∀ a, (F.obj a).pt ≤ (F'.obj a).pt)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val A (F.map₂ η) = val A (F'.map₂ η))
    (hid : ∀ a : X, val A (F.mapId a).hom = val A (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val A (F.mapComp f g).hom = val A (F'.mapComp f g).hom) {a b : X} (f : a ⟶ b) :
    val A ((transOfLE hc h₂ hid hcomp).naturality f).hom = 0 := rfl

/-- The naturality 2-cells of an identity transformation are `0`. -/
@[simp] theorem val_id_naturality_hom {a b : X} (f : a ⟶ b) :
    val A ((𝟙 F : F ⟶ F).naturality f).hom = 0 := by
  simp

/-- The naturality 2-cells of a composite of two transformations add up. -/
@[simp↓] theorem val_comp_naturality_hom {H : X ⥤ᵖ OrdDeloop G A} (η : F ⟶ F') (θ : F' ⟶ H)
    {a b : X} (f : a ⟶ b) :
    val A ((η ≫ θ).naturality f).hom =
      val A (η.naturality f).hom + val A (θ.naturality f).hom := by
  show val A ((α_ _ _ _).inv ≫ (η.naturality f).hom ▷ θ.app b ≫ (α_ _ _ _).hom ≫
    η.app a ◁ (θ.naturality f).hom ≫ (α_ _ _ _).inv) = _
  simp

/-- The adjoint equivalence with forward transformation `transOfLE`, between two homomorphisms
that agree on objects. -/
def equivOfEq (F F' : X ⥤ᵖ OrdDeloop G A) (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val A (F.map₂ η) = val A (F'.map₂ η))
    (hid : ∀ a : X, val A (F.mapId a).hom = val A (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val A (F.mapComp f g).hom = val A (F'.mapComp f g).hom) : Bicategory.Equivalence F F' :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := transOfLE (fun a => (congrArg OrdDeloop.pt (hc a)).le) h₂ hid hcomp)
    (g := transOfLE (fun a => (congrArg OrdDeloop.pt (hc a)).ge) (fun η => (h₂ η).symm)
      (fun a => (hid a).symm) fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => val_injective (by simp))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => val_injective (by simp))

end Transformations

section Tensor

variable [Add G] [AddLeftMono G] [AddRightMono G]

variable (G A) in
/-- The tensor homomorphism: the sum of `G` on objects and the sum of `A` on 2-cells, with
constraints `0`. -/
def tensor : OrdDeloop G A × OrdDeloop G A ⥤ᵖ OrdDeloop G A where
  obj p := ⟨p.1.pt + p.2.pt⟩
  map f := ⟨add_le_add f.1.le f.2.le⟩
  map₂ θ := cell (val A θ.1 + val A θ.2)
  map₂_id _ := val_injective (add_zero (0 : A))
  map₂_comp η θ :=
    val_injective (add_add_add_comm (val A η.1) (val A θ.1) (val A η.2) (val A θ.2))
  mapId _ := isoOf 0
  mapComp _ _ := isoOf 0
  map₂_whisker_left := by intros; exact val_injective (by simp)
  map₂_whisker_right := by intros; exact val_injective (by simp)
  map₂_associator := by intros; exact val_injective (by simp)
  map₂_left_unitor := by intros; exact val_injective (by simp)
  map₂_right_unitor := by intros; exact val_injective (by simp)

/-- The tensor of `OrdDeloop G A` sends a pair of objects to the sum of their elements of `G`. -/
@[simp] theorem tensor_obj_pt (p : OrdDeloop G A × OrdDeloop G A) :
    ((tensor G A).obj p).pt = p.1.pt + p.2.pt := rfl

/-- The tensor of a pair of 2-cells of `OrdDeloop G A` has the sum of their values. -/
@[simp] theorem val_tensor_map₂ {p q : OrdDeloop G A × OrdDeloop G A} {f g : p ⟶ q}
    (θ : f ⟶ g) : val A ((tensor G A).map₂ θ) = val A θ.1 + val A θ.2 := rfl

/-- The identity constraint of the tensor of `OrdDeloop G A` has the value `0`. -/
@[simp] theorem val_tensor_mapId_hom (p : OrdDeloop G A × OrdDeloop G A) :
    val A ((tensor G A).mapId p).hom = 0 := rfl

/-- The inverse of the identity constraint of the tensor of `OrdDeloop G A` has the value `0`. -/
@[simp] theorem val_tensor_mapId_inv (p : OrdDeloop G A × OrdDeloop G A) :
    val A ((tensor G A).mapId p).inv = 0 := neg_zero

/-- The composition constraint of the tensor of `OrdDeloop G A` has the value `0`. -/
@[simp] theorem val_tensor_mapComp_hom {p q s : OrdDeloop G A × OrdDeloop G A} (f : p ⟶ q)
    (g : q ⟶ s) : val A ((tensor G A).mapComp f g).hom = 0 := rfl

/-- The inverse of the composition constraint of the tensor of `OrdDeloop G A` has the value `0`. -/
@[simp] theorem val_tensor_mapComp_inv {p q s : OrdDeloop G A × OrdDeloop G A} (f : p ⟶ q)
    (g : q ⟶ s) : val A ((tensor G A).mapComp f g).inv = 0 := neg_zero

end Tensor

end OrdDeloop

end CategoryTheory.Bicategory
