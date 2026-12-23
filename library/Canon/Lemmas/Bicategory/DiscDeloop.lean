/-
Tests and counter-proofs of the monoidal bicategory axioms evaluate them in this model.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.Tactic.Abel

/-!
# A monoid of objects with an abelian group of 2-cells

For an additive monoid `G` and an abelian group `A`, the bicategory `DiscDeloop G A` has the
elements of `G` as objects, exactly one 1-cell from each object to itself and none between
distinct objects, and the elements of `A` as 2-cells of each 1-cell; 2-cells are composed by
addition, vertically and horizontally. The sum of `G` on objects and the sum of `A` on 2-cells
is a tensor homomorphism whose associator and unitors have identity components.

A pentagonator for this tensor is an arbitrary function `f : G → G → G → G → A` and 2-unitors
are three arbitrary functions `l m r : G → G → A`, since all modification laws hold. Every
coherence axiom is then an equation between values in `A`.

* `DiscDeloop.tensorAssociator`, `DiscDeloop.tensorUnit`: the tensor with its associator, and
  the unit object `0` with its unitors.
* `DiscDeloop.pentagonator f`, `DiscDeloop.twoUnitors l m r`: the pentagonator with components
  `f a b c d` and the 2-unitors with inverse components `l a b`, `m a b`, `r a b`.
* `DiscDeloop.associahedron_iff`: the associahedron axiom for `pentagonator f` is the 4-cocycle
  equation `f(b,c,d,e) + f(a,b+c,d,e) + f(a,b,c,d+e) = f(a,b,c,d) + f(a,b,c+d,e) + f(a+b,c,d,e)`.
* `DiscDeloop.val_*`: the values of the cells from which the axioms are pasted.
-/

universe w v u u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The objects of `DiscDeloop G A`: the elements of `G`. -/
@[ext] structure DiscDeloop (G : Type u) (A : Type w) : Type u where
  /-- The element of `G`. -/
  pt : G

namespace DiscDeloop

variable {G : Type u} {A : Type w}

/-- The 1-cells from `a` to `b`: a single one when `a = b`, none otherwise. -/
structure Cell (a b : DiscDeloop G A) : Type where
  /-- Source and target agree. -/
  eq : a = b

variable [AddCommGroup A]

/-- The 2-cells between two parallel 1-cells are the elements of `A`, composed by addition. -/
instance (a b : DiscDeloop G A) : Category.{w} (Cell a b) where
  Hom _ _ := A
  id _ := (0 : A)
  comp x y := (x + y : A)
  id_comp x := zero_add (x : A)
  comp_id x := add_zero (x : A)
  assoc x y z := add_assoc (x : A) y z

/-- The bicategory `DiscDeloop G A`: whiskering does not change a 2-cell, and the associator
and the unitors are `0`. -/
instance : Bicategory.{w, 0} (DiscDeloop G A) where
  Hom a b := Cell a b
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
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

variable {x y z t : DiscDeloop G A}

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

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
  {B₃ : Type u₃} [Bicategory.{w₃, v₃} B₃] {B₄ : Type u₄} [Bicategory.{w₄, v₄} B₄]

/-- A composite of two homomorphisms of bicategories acts on 2-cells by the one and then the other.
-/
@[simp] theorem comp_map₂ (F : B₁ ⥤ᵖ B₂) (H : B₂ ⥤ᵖ B₃) {X Y : B₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    (F.comp H).map₂ η = H.map₂ (F.map₂ η) := rfl

/-- The identity homomorphism of a bicategory does not change a 2-cell. -/
@[simp] theorem id_map₂ {X Y : B₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Pseudofunctor.id B₁).map₂ η = η := rfl

/-- A product of two homomorphisms of bicategories acts on a pair of 2-cells componentwise. -/
@[simp] theorem prod_map₂ (F : B₁ ⥤ᵖ B₃) (H : B₂ ⥤ᵖ B₄) {X Y : B₁ × B₂} {f g : X ⟶ Y}
    (η : f ⟶ g) : (F.prod H).map₂ η = F.map₂ η.1 ×ₘ H.map₂ η.2 := rfl

/-- The identity constraint of a product of two homomorphisms is the pair of their identity
constraints. -/
@[simp] theorem prod_mapId (F : B₁ ⥤ᵖ B₃) (H : B₂ ⥤ᵖ B₄) (X : B₁ × B₂) :
    (F.prod H).mapId X = Iso.prod (F.mapId X.1) (H.mapId X.2) := rfl

/-- The composition constraint of a product of two homomorphisms is the pair of their composition
constraints. -/
@[simp] theorem prod_mapComp (F : B₁ ⥤ᵖ B₃) (H : B₂ ⥤ᵖ B₄) {X Y Z : B₁ × B₂} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (F.prod H).mapComp f g = Iso.prod (F.mapComp f.1 g.1) (H.mapComp f.2 g.2) :=
  rfl

variable (B₁ B₂ B₃)

/-- The reassociation homomorphism `(B₁ × B₂) × B₃ ⥤ B₁ × (B₂ × B₃)` rebrackets a triple of 2-cells.
-/
@[simp] theorem associator_map₂ {X Y : (B₁ × B₂) × B₃} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.map₂ η = η.1.1 ×ₘ (η.1.2 ×ₘ η.2) := rfl

/-- The identity constraint of the reassociation homomorphism is an identity. -/
@[simp] theorem associator_mapId (X : (B₁ × B₂) × B₃) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapId X = Iso.refl _ := rfl

/-- The composition constraint of the reassociation homomorphism is an identity. -/
@[simp] theorem associator_mapComp {X Y Z : (B₁ × B₂) × B₃} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapComp f g = Iso.refl _ := rfl

end Homomorphisms

section Transformations

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] {F F' : X ⥤ᵖ DiscDeloop G A}

/-- The strong transformation between two homomorphisms into `DiscDeloop G A` that agree on
objects and have the same values on 2-cells and on their constraints: its naturality 2-cells
are `0`. -/
def transOfEq (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val A (F.map₂ η) = val A (F'.map₂ η))
    (hid : ∀ a : X, val A (F.mapId a).hom = val A (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val A (F.mapComp f g).hom = val A (F'.mapComp f g).hom) : F ⟶ F' where
  app a := ⟨hc a⟩
  naturality _ := isoOf 0
  naturality_naturality η := val_injective (by simp [h₂ η])
  naturality_id a := val_injective (by simp [hid a])
  naturality_comp f g := val_injective (by simp [hcomp f g])

/-- The naturality 2-cells of the transformation `transOfEq` have the value `0`. -/
@[simp] theorem val_transOfEq_naturality_hom (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val A (F.map₂ η) = val A (F'.map₂ η))
    (hid : ∀ a : X, val A (F.mapId a).hom = val A (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val A (F.mapComp f g).hom = val A (F'.mapComp f g).hom) {a b : X} (f : a ⟶ b) :
    val A ((transOfEq hc h₂ hid hcomp).naturality f).hom = 0 := rfl

/-- The naturality 2-cells of an identity transformation are `0`. -/
@[simp] theorem val_id_naturality_hom {a b : X} (f : a ⟶ b) :
    val A ((𝟙 F : F ⟶ F).naturality f).hom = 0 := by
  simp

/-- The naturality 2-cells of a composite of two transformations add up. -/
@[simp↓] theorem val_comp_naturality_hom {H : X ⥤ᵖ DiscDeloop G A} (η : F ⟶ F') (θ : F' ⟶ H)
    {a b : X} (f : a ⟶ b) :
    val A ((η ≫ θ).naturality f).hom =
      val A (η.naturality f).hom + val A (θ.naturality f).hom := by
  show val A ((α_ _ _ _).inv ≫ (η.naturality f).hom ▷ θ.app b ≫ (α_ _ _ _).hom ≫
    η.app a ◁ (θ.naturality f).hom ≫ (α_ _ _ _).inv) = _
  simp

/-- The adjoint equivalence with forward transformation `transOfEq`. -/
def equivOfEq (F F' : X ⥤ᵖ DiscDeloop G A) (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val A (F.map₂ η) = val A (F'.map₂ η))
    (hid : ∀ a : X, val A (F.mapId a).hom = val A (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val A (F.mapComp f g).hom = val A (F'.mapComp f g).hom) : Bicategory.Equivalence F F' :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := transOfEq hc h₂ hid hcomp)
    (g := transOfEq (fun a => (hc a).symm) (fun η => (h₂ η).symm) (fun a => (hid a).symm)
      fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => val_injective (by simp))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => val_injective (by simp))

end Transformations

section Pasting

/-- A pasting of two naturality squares has the sum of their values. -/
@[simp] theorem val_pasteNat_hom {a b c a' b' c' : DiscDeloop G A} {u : a ⟶ a'} {v : b ⟶ b'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    val A (pasteNat n₁ n₂).hom = val A n₁.hom + val A n₂.hom := by
  simp [pasteNat]

/-- The naturality square of an identity transformation is `0`. -/
@[simp] theorem val_idNat_hom {a b : DiscDeloop G A} (f : a ⟶ b) : val A (idNat f).hom = 0 := by
  simp [idNat]

end Pasting

section Tensor

variable [AddMonoid G]

variable (G A) in
/-- The tensor homomorphism: the sum of `G` on objects and the sum of `A` on 2-cells, with
constraints `0`. -/
def tensor : DiscDeloop G A × DiscDeloop G A ⥤ᵖ DiscDeloop G A where
  obj p := ⟨p.1.pt + p.2.pt⟩
  map f := ⟨by rw [f.1.eq, f.2.eq]⟩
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

/-- The tensor of a pair of 2-cells of `DiscDeloop G A` has the sum of their values. -/
@[simp] theorem val_tensor_map₂ {p q : DiscDeloop G A × DiscDeloop G A} {f g : p ⟶ q}
    (θ : f ⟶ g) : val A ((tensor G A).map₂ θ) = val A θ.1 + val A θ.2 := rfl

/-- The identity constraint of the tensor of `DiscDeloop G A` has the value `0`. -/
@[simp] theorem val_tensor_mapId_hom (p : DiscDeloop G A × DiscDeloop G A) :
    val A ((tensor G A).mapId p).hom = 0 := rfl

/-- The inverse of the identity constraint of the tensor of `DiscDeloop G A` has the value `0`. -/
@[simp] theorem val_tensor_mapId_inv (p : DiscDeloop G A × DiscDeloop G A) :
    val A ((tensor G A).mapId p).inv = 0 := neg_zero

/-- The composition constraint of the tensor of `DiscDeloop G A` has the value `0`. -/
@[simp] theorem val_tensor_mapComp_hom {p q s : DiscDeloop G A × DiscDeloop G A} (f : p ⟶ q)
    (g : q ⟶ s) : val A ((tensor G A).mapComp f g).hom = 0 := rfl

/-- The inverse of the composition constraint of the tensor of `DiscDeloop G A` has the value `0`.
-/
@[simp] theorem val_tensor_mapComp_inv {p q s : DiscDeloop G A × DiscDeloop G A} (f : p ⟶ q)
    (g : q ⟶ s) : val A ((tensor G A).mapComp f g).inv = 0 := neg_zero

variable (G A) in
/-- The tensor of `DiscDeloop G A` with its associator; the components of the associator are
the 1-cells of the equations `(a + b) + c = a + (b + c)` and its naturality 2-cells are `0`. -/
def tensorAssociator : TensorAssociator (DiscDeloop G A) :=
  ⟨tensor G A, equivOfEq _ _ (fun _ => DiscDeloop.ext (add_assoc _ _ _))
    (fun η => add_assoc (val A η.1.1) (val A η.1.2) (val A η.2))
    (fun _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp)
    fun _ _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp⟩

variable (G A) in
/-- The unit object `0` with its unitors; their components are the 1-cells of the equations
`0 + a = a` and `a + 0 = a` and their naturality 2-cells are `0`. -/
def tensorUnit : TensorUnit (tensorAssociator G A) :=
  ⟨⟨0⟩,
    equivOfEq _ _ (fun _ => DiscDeloop.ext (zero_add _)) (fun η => zero_add (val A η))
      (fun _ => by
        show ((0 : A) + 0) + 0 = 0
        simp)
      fun _ _ => by
        show ((0 : A) + 0) + 0 = 0
        simp,
    equivOfEq _ _ (fun _ => DiscDeloop.ext (add_zero _)) (fun η => add_zero (val A η))
      (fun _ => by
        show ((0 : A) + 0) + 0 = 0
        simp)
      fun _ _ => by
        show ((0 : A) + 0) + 0 = 0
        simp⟩

open TensorAssociator TensorUnit

variable {X X' Y Y' Z Z' : DiscDeloop G A}

/-- The unit object of `DiscDeloop G A` is the element `0` of `G`. -/
@[simp] theorem tensorUnit_unit_pt : (tensorUnit G A).unit.pt = 0 := rfl

/-- The tensor product of two objects of `DiscDeloop G A` is the sum of their elements of `G`. -/
@[simp] theorem tensorObj_pt (X Y : DiscDeloop G A) :
    ((tensorAssociator G A).tensorObj X Y).pt = X.pt + Y.pt := rfl

/-- The tensor of two invertible 2-cells has the sum of their values. -/
@[simp] theorem val_tensorHomIso_hom {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') :
    val A ((tensorAssociator G A).tensorHomIso e₁ e₂).hom = val A e₁.hom + val A e₂.hom := rfl

/-- The tensorator is `0`. -/
@[simp] theorem val_tensorator_hom {a a' a'' b b' b'' : DiscDeloop G A} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    val A (tensorator (tensorAssociator G A).tensor f f' g g').hom = 0 := neg_zero

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is `0`. -/
@[simp] theorem val_tensorIdIso_hom (X Y : DiscDeloop G A) :
    val A ((tensorAssociator G A).tensorIdIso X Y).hom = 0 := rfl

/-- The naturality 2-cells of the associator are `0`. -/
@[simp] theorem val_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val A ((tensorAssociator G A).assocNat f g h).hom = 0 := rfl

/-- The naturality 2-cells of the left unitor are `0`. -/
@[simp] theorem val_lNat_hom (f : X ⟶ X') : val A ((tensorUnit G A).lNat f).hom = 0 := rfl

/-- The naturality 2-cells of the right unitor are `0`. -/
@[simp] theorem val_rNat_hom (f : X ⟶ X') : val A ((tensorUnit G A).rNat f).hom = 0 := rfl

/-- The tensor of two naturality squares has the sum of their values. -/
@[simp] theorem val_tensorNat_hom {a b a' b' c d c' d' : DiscDeloop G A} {u : a ⟶ a'}
    {u' : b ⟶ b'} {p : a ⟶ b} {p' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {q : c ⟶ d}
    {q' : c' ⟶ d'} (σ : u ≫ p' ≅ p ≫ u') (τ : v ≫ q' ≅ q ≫ v') :
    val A ((tensorAssociator G A).tensorNat σ τ).hom = val A σ.hom + val A τ.hom := by
  simp [tensorNat]

/-- The tensor of two pentagon-shaped 2-cells has the sum of their values. -/
@[simp] theorem val_tensorIso3_hom {a b c d b' a' e f g e' : DiscDeloop G A} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f}
    {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
    (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    val A ((tensorAssociator G A).tensorIso3 π₁ π₂).hom = val A π₁.hom + val A π₂.hom := by
  simp [tensorIso3]

variable (A) in
/-- The pentagonator with components `π_{a,b,c,d} = f a b c d`. Every function is one: a 1-cell
of `DiscDeloop G A` has the same source and target, so the modification law compares a
component with itself. -/
def pentagonator (f : G → G → G → G → A) : Pentagonator (tensorAssociator G A) where
  app a b c d := isoOf (f a.pt b.pt c.pt d.pt)
  naturality := by
    intro a b c d a' b' c' d' p q r s
    obtain ⟨rfl⟩ := p
    obtain ⟨rfl⟩ := q
    obtain ⟨rfl⟩ := r
    obtain ⟨rfl⟩ := s
    apply val_injective
    simp [pentagonTargetNat, pentagonSourceNat]

/-- The component of the pentagonator `pentagonator A f` at four objects has the value of `f` at
their elements. -/
@[simp] theorem val_pentagonator_app_hom (f : G → G → G → G → A) (a b c d : DiscDeloop G A) :
    val A ((pentagonator A f).app a b c d).hom = f a.pt b.pt c.pt d.pt := rfl

variable (A) in
/-- The 2-unitors whose inverse components `λ⁻¹`, `μ⁻¹`, `ρ⁻¹` at `(a, b)` are `l`, `m`, `r`.
Any three functions are 2-unitors, for the same reason as for `pentagonator`. -/
def twoUnitors (l m r : G → G → A) : TwoUnitors (tensorUnit G A) :=
  TwoUnitors.ofInverse
    (leftApp := fun a b => isoOf (l a.pt b.pt))
    (left_naturality := by
      intro a b a' b' p q
      obtain ⟨rfl⟩ := p
      obtain ⟨rfl⟩ := q
      apply val_injective
      simp)
    (middleApp := fun a b => isoOf (m a.pt b.pt))
    (middle_naturality := by
      intro a b a' b' p q
      obtain ⟨rfl⟩ := p
      obtain ⟨rfl⟩ := q
      apply val_injective
      simp)
    (rightApp := fun a b => isoOf (r a.pt b.pt))
    (right_naturality := by
      intro a b a' b' p q
      obtain ⟨rfl⟩ := p
      obtain ⟨rfl⟩ := q
      apply val_injective
      simp)

/-- The component of the left 2-unitor of `twoUnitors A l m r` at two objects has the value of `l`
at their elements. -/
@[simp] theorem val_twoUnitors_leftApp_hom (l m r : G → G → A) (a b : DiscDeloop G A) :
    val A ((twoUnitors A l m r).leftApp a b).hom = l a.pt b.pt := rfl

/-- The component of the middle 2-unitor of `twoUnitors A l m r` at two objects has the value of `m`
at their elements. -/
@[simp] theorem val_twoUnitors_middleApp_hom (l m r : G → G → A) (a b : DiscDeloop G A) :
    val A ((twoUnitors A l m r).middleApp a b).hom = m a.pt b.pt := rfl

/-- The component of the right 2-unitor of `twoUnitors A l m r` at two objects has the value of `r`
at their elements. -/
@[simp] theorem val_twoUnitors_rightApp_hom (l m r : G → G → A) (a b : DiscDeloop G A) :
    val A ((twoUnitors A l m r).rightApp a b).hom = r a.pt b.pt := rfl

/-- The associahedron axiom for `pentagonator A f` is the 4-cocycle equation for `f`. -/
theorem associahedron_iff (f : G → G → G → G → A) :
    (pentagonator A f).Associahedron ↔
      ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
        f a b c d + f a b (c + d) e + f (a + b) c d e := by
  constructor
  · intro h a b c d e
    have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩)
    simp [bicategoricalComp] at h'
    exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp h').symm
  · intro h a b c d e
    apply val_injective
    simp [bicategoricalComp]
    exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp (h a.pt b.pt c.pt d.pt e.pt)).symm

end Tensor

end DiscDeloop

end CategoryTheory.Bicategory
