/-
The symmetric monoidal category of torsors over the integers.
-/
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Tactic.Abel

/-!
# The category of `ℤ`-torsors

A `ℤ`-torsor is a nonempty set with an action of the additive group of integers in which any
point is carried to any other point by exactly one integer.  The `ℤ`-torsors and the equivariant
maps form a category `Tor_ℤ`, which is symmetric monoidal: the tensor product of two torsors is
their balanced product, the quotient of the product set in which an integer may be moved from
one factor to the other, and the unit is `ℤ` acting on itself by translation.

The construction is carried out for the sets with an action of any commutative group `G`.  These
form a symmetric monoidal category under the balanced product, and the torsors form a full
subcategory of it which contains the unit and is closed under the balanced product.

## Main definitions

* `TorZ.ActSet G`: the sets with an action of the commutative group `G`; the morphisms of this
  category are the equivariant maps, Mathlib's `AddActionHom`.
* `TorZ.Balanced G X Y`: the balanced product of two sets with an action of `G`.
* `TorZ.torsors G`: the property of a set with an action of `G` of being a torsor.
* `TorZ`: the symmetric monoidal category of `ℤ`-torsors.
-/

open CategoryTheory MonoidalCategory

namespace TorZ

/-- The sets with an action of the commutative group `G`, written additively: a set with an
action of `G` is a pair of a type, the underlying set, and an additive action of `G` on it. -/
def ActSet (G : Type) [AddCommGroup G] : Type 1 :=
  (X : Type) × AddAction G X

variable {G : Type} [AddCommGroup G]

/-- The underlying set of a set with an action of `G`. -/
def ActSet.carrier (X : ActSet G) : Type :=
  X.1

instance : CoeSort (ActSet G) Type := ⟨ActSet.carrier⟩

/-- The action of the group on the underlying set of a set with an action of `G`. -/
instance ActSet.addAction (X : ActSet G) : AddAction G X.carrier :=
  X.2

/-- The set `X` with a given action of `G`, as a set with an action of `G`. -/
def ActSet.of (X : Type) [AddAction G X] : ActSet G :=
  ⟨X, inferInstance⟩

/-- The category of the sets with an action of `G`: a morphism is an equivariant map, a map `f`
of the underlying sets with `f (g +ᵥ x) = g +ᵥ f x` for every `g` in `G` and every point `x`,
and the morphisms are composed as maps. -/
instance ActSet.category : Category (ActSet G) where
  Hom X Y := X →[G] Y
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun a x =>
    (congrArg g.toFun (f.map_vadd' a x)).trans (g.map_vadd' a (f.toFun x))⟩

variable (G) in
/-- The balanced product of two sets `X` and `Y` with an action of `G`: the quotient of the
product `X × Y` by the relation `(g +ᵥ x, y) ∼ (x, g +ᵥ y)`. -/
def Balanced (X Y : Type) [AddAction G X] [AddAction G Y] : Type :=
  Quot fun p q : X × Y => ∃ (g : G) (x : X) (y : Y), p = (g +ᵥ x, y) ∧ q = (x, g +ᵥ y)

/-- The class of the pair `(x, y)` in the balanced product. -/
def Balanced.mk {X Y : Type} [AddAction G X] [AddAction G Y] (x : X) (y : Y) : Balanced G X Y :=
  Quot.mk _ (x, y)

theorem Balanced.mk_vadd_left {X Y : Type} [AddAction G X] [AddAction G Y] (g : G) (x : X)
    (y : Y) : Balanced.mk (G := G) (g +ᵥ x) y = Balanced.mk x (g +ᵥ y) :=
  Quot.sound ⟨g, x, y, rfl, rfl⟩

theorem Balanced.ind {X Y : Type} [AddAction G X] [AddAction G Y] {p : Balanced G X Y → Prop}
    (h : ∀ x y, p (Balanced.mk x y)) (t : Balanced G X Y) : p t :=
  Quot.ind (fun a => h a.1 a.2) t

theorem Balanced.exists_mk {X Y : Type} [AddAction G X] [AddAction G Y] (t : Balanced G X Y) :
    ∃ x y, t = Balanced.mk x y :=
  Balanced.ind (p := fun t => ∃ x y, t = Balanced.mk x y) (fun x y => ⟨x, y, rfl⟩) t

/-- The map out of the balanced product given by a map `f` on pairs with
`f (g +ᵥ x) y = f x (g +ᵥ y)`. -/
def Balanced.lift {X Y : Type} [AddAction G X] [AddAction G Y] {Z : Type} (f : X → Y → Z)
    (hf : ∀ (g : G) (x : X) (y : Y), f (g +ᵥ x) y = f x (g +ᵥ y)) : Balanced G X Y → Z :=
  Quot.lift (fun a => f a.1 a.2) fun _ _ h => by
    obtain ⟨g, x, y, rfl, rfl⟩ := h
    exact hf g x y

/-- The action of `G` on the balanced product, through the first factor:
`g +ᵥ [x, y] = [g +ᵥ x, y]`, which is also `[x, g +ᵥ y]`. -/
instance Balanced.addAction (X Y : Type) [AddAction G X] [AddAction G Y] :
    AddAction G (Balanced G X Y) where
  vadd g := Balanced.lift (fun x y => Balanced.mk (g +ᵥ x) y) fun h x y => by
    rw [vadd_vadd, add_comm, ← vadd_vadd]
    exact Balanced.mk_vadd_left h (g +ᵥ x) y
  zero_vadd := Balanced.ind fun x y => congrArg (fun z => Balanced.mk z y) (zero_vadd G x)
  add_vadd g h := Balanced.ind fun x y => congrArg (fun z => Balanced.mk z y) (add_vadd g h x)

theorem Balanced.vadd_mk {X Y : Type} [AddAction G X] [AddAction G Y] (g : G) (x : X) (y : Y) :
    g +ᵥ Balanced.mk (G := G) x y = Balanced.mk (g +ᵥ x) y :=
  rfl

/-- The balanced product of two sets with an action of `G`, with the action of `G` through the
first factor. -/
def tensorObj (X Y : ActSet G) : ActSet G :=
  ActSet.of (Balanced G X Y)

/-- The unit of the balanced product: the group `G` acting on itself by translation,
`g +ᵥ x = g + x`. -/
def unitObj (G : Type) [AddCommGroup G] : ActSet G :=
  @ActSet.of G _ G (AddMonoid.toAddAction G)

/-- The element of the group `G` that is a point of the unit `G`. -/
def unitObj.val (a : unitObj G) : G :=
  a

/-- The point of the unit `G` that is an element of the group `G`. -/
def unitObj.of (g : G) : unitObj G :=
  g

theorem unitObj.val_vadd (g : G) (a : unitObj G) :
    unitObj.val (g +ᵥ a) = g + unitObj.val a :=
  rfl

theorem unitObj.vadd_of_zero (g : G) : g +ᵥ unitObj.of (0 : G) = unitObj.of g :=
  congrArg (unitObj.of (G := G)) (add_zero g)

/-- The map `[x, y] ↦ [x, f y]` of balanced products given by an equivariant map `f`. -/
def whiskerLeft (X : ActSet G) {Y₁ Y₂ : ActSet G} (f : Y₁ ⟶ Y₂) :
    tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  AddActionHom.mk (Balanced.lift (fun x y => Balanced.mk x (f.toFun y)) fun g x y => by
      rw [f.map_vadd']
      exact Balanced.mk_vadd_left g x (f.toFun y))
    fun _ => Balanced.ind fun _ _ => rfl

/-- The map `[x, y] ↦ [f x, y]` of balanced products given by an equivariant map `f`. -/
def whiskerRight {X₁ X₂ : ActSet G} (f : X₁ ⟶ X₂) (Y : ActSet G) :
    tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  AddActionHom.mk (Balanced.lift (fun x y => Balanced.mk (f.toFun x) y) fun g x y => by
      rw [f.map_vadd']
      exact Balanced.mk_vadd_left g (f.toFun x) y)
    fun g => Balanced.ind fun x y => congrArg (fun z => Balanced.mk z y) (f.map_vadd' g x)

/-- The map `[x, y] ↦ [x, [y, z]]` of balanced products, for a fixed point `z`. -/
def assocLeft (X Y Z : ActSet G) (z : Z) : Balanced G X Y → Balanced G X (Balanced G Y Z) :=
  Balanced.lift (fun x y => Balanced.mk x (Balanced.mk y z)) fun g x y =>
    Balanced.mk_vadd_left g x (Balanced.mk y z)

/-- The map `[y, z] ↦ [[x, y], z]` of balanced products, for a fixed point `x`. -/
def assocRight (X Y Z : ActSet G) (x : X) : Balanced G Y Z → Balanced G (Balanced G X Y) Z :=
  Balanced.lift (fun y z => Balanced.mk (Balanced.mk x y) z) fun g y z =>
    (congrArg (fun w => Balanced.mk w z) (Balanced.mk_vadd_left g x y).symm).trans
      (Balanced.mk_vadd_left g (Balanced.mk x y) z)

/-- The map `[[x, y], z] ↦ [x, [y, z]]` of iterated balanced products. -/
def associatorHom (X Y Z : ActSet G) :
    tensorObj (tensorObj X Y) Z ⟶ tensorObj X (tensorObj Y Z) :=
  AddActionHom.mk
    (Balanced.lift (fun (t : Balanced G X Y) (z : Z) => assocLeft X Y Z z t) fun g t z => by
      obtain ⟨x, y, rfl⟩ := Balanced.exists_mk t
      exact (Balanced.mk_vadd_left g x (Balanced.mk y z)).trans
        (congrArg (fun w => Balanced.mk x w) (Balanced.mk_vadd_left g y z)))
    fun g s => by
      obtain ⟨t, z, rfl⟩ := Balanced.exists_mk s
      obtain ⟨x, y, rfl⟩ := Balanced.exists_mk t
      rfl

/-- The map `[x, [y, z]] ↦ [[x, y], z]` of iterated balanced products. -/
def associatorInv (X Y Z : ActSet G) :
    tensorObj X (tensorObj Y Z) ⟶ tensorObj (tensorObj X Y) Z :=
  AddActionHom.mk
    (Balanced.lift (fun (x : X) (t : Balanced G Y Z) => assocRight X Y Z x t) fun g x t => by
      obtain ⟨y, z, rfl⟩ := Balanced.exists_mk t
      exact congrArg (fun w => Balanced.mk w z) (Balanced.mk_vadd_left g x y))
    fun g s => by
      obtain ⟨x, t, rfl⟩ := Balanced.exists_mk s
      obtain ⟨y, z, rfl⟩ := Balanced.exists_mk t
      rfl

/-- The associativity isomorphism of the balanced product, `[[x, y], z] ↦ [x, [y, z]]`. -/
def associator (X Y Z : ActSet G) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) where
  hom := associatorHom X Y Z
  inv := associatorInv X Y Z
  hom_inv_id := AddActionHom.ext fun s => by
    obtain ⟨t, z, rfl⟩ := Balanced.exists_mk s
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk t
    rfl
  inv_hom_id := AddActionHom.ext fun s => by
    obtain ⟨x, t, rfl⟩ := Balanced.exists_mk s
    obtain ⟨y, z, rfl⟩ := Balanced.exists_mk t
    rfl

/-- The exchange map `[x, y] ↦ [y, x]` of balanced products. -/
def swapHom (X Y : ActSet G) : tensorObj X Y ⟶ tensorObj Y X :=
  AddActionHom.mk (Balanced.lift (fun x y => Balanced.mk y x) fun g x y =>
      (Balanced.mk_vadd_left g y x).symm)
    fun g s => by
      obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
      exact (Balanced.mk_vadd_left g y x).symm

/-- The symmetry of the balanced product: the isomorphism `[x, y] ↦ [y, x]`, which is its own
inverse after the exchange of `X` and `Y`. -/
def braiding (X Y : ActSet G) : tensorObj X Y ≅ tensorObj Y X where
  hom := swapHom X Y
  inv := swapHom Y X
  hom_inv_id := AddActionHom.ext fun s => by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
    rfl
  inv_hom_id := AddActionHom.ext fun s => by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
    rfl

/-- The left unit isomorphism of the balanced product, `[g, x] ↦ g +ᵥ x`, from the balanced
product of the unit `G` and `X` to `X`; its inverse is `x ↦ [0, x]`. -/
def leftUnitor (X : ActSet G) : tensorObj (unitObj G) X ≅ X where
  hom := AddActionHom.mk
    (Balanced.lift (fun (a : unitObj G) (x : X) => unitObj.val a +ᵥ x) fun g a x => by
      rw [unitObj.val_vadd, vadd_vadd, add_comm])
    fun g s => by
      obtain ⟨a, x, rfl⟩ := Balanced.exists_mk s
      exact add_vadd g (unitObj.val a) x
  inv := AddActionHom.mk (fun x => Balanced.mk (unitObj.of (0 : G)) x) fun g x =>
    (Balanced.mk_vadd_left g (unitObj.of (0 : G)) x).symm
  hom_inv_id := AddActionHom.ext fun s => by
    obtain ⟨a, x, rfl⟩ := Balanced.exists_mk s
    exact (Balanced.mk_vadd_left (unitObj.val a) (unitObj.of (0 : G)) x).symm.trans
      (congrArg (fun b => Balanced.mk b x) (unitObj.vadd_of_zero (unitObj.val a)))
  inv_hom_id := AddActionHom.ext fun x => zero_vadd G x

/-- The right unit isomorphism of the balanced product, `[x, g] ↦ g +ᵥ x`, from the balanced
product of `X` and the unit `G` to `X`: the exchange `[x, g] ↦ [g, x]` followed by the left unit
isomorphism.  Its inverse is `x ↦ [x, 0]`. -/
def rightUnitor (X : ActSet G) : tensorObj X (unitObj G) ≅ X :=
  braiding X (unitObj G) ≪≫ leftUnitor X

/-! ### The laws of the balanced product -/

theorem whiskerLeft_id (X Y : ActSet G) : whiskerLeft X (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  AddActionHom.ext fun s => by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
    rfl

theorem id_whiskerRight (X Y : ActSet G) : whiskerRight (𝟙 X) Y = 𝟙 (tensorObj X Y) :=
  AddActionHom.ext fun s => by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
    rfl

theorem whisker_comp_whisker {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ActSet G} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (whiskerRight f₁ X₂ ≫ whiskerLeft Y₁ f₂) ≫ whiskerRight g₁ Y₂ ≫ whiskerLeft Z₁ g₂ =
      whiskerRight (f₁ ≫ g₁) X₂ ≫ whiskerLeft Z₁ (f₂ ≫ g₂) :=
  AddActionHom.ext fun s => by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
    rfl

theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : ActSet G} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    (whiskerRight (whiskerRight f₁ X₂ ≫ whiskerLeft Y₁ f₂) X₃ ≫
        whiskerLeft (tensorObj Y₁ Y₂) f₃) ≫ (associator Y₁ Y₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ whiskerRight f₁ (tensorObj X₂ X₃) ≫
        whiskerLeft Y₁ (whiskerRight f₂ X₃ ≫ whiskerLeft Y₂ f₃) :=
  AddActionHom.ext fun s => by
    obtain ⟨t, z, rfl⟩ := Balanced.exists_mk s
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk t
    rfl

theorem leftUnitor_naturality {X Y : ActSet G} (f : X ⟶ Y) :
    whiskerLeft (unitObj G) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f :=
  AddActionHom.ext fun s => by
    obtain ⟨a, x, rfl⟩ := Balanced.exists_mk s
    exact (f.map_vadd' (unitObj.val a) x).symm

theorem rightUnitor_naturality {X Y : ActSet G} (f : X ⟶ Y) :
    whiskerRight f (unitObj G) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f :=
  AddActionHom.ext fun s => by
    obtain ⟨x, a, rfl⟩ := Balanced.exists_mk s
    exact (f.map_vadd' (unitObj.val a) x).symm

theorem pentagon (W X Y Z : ActSet G) :
    whiskerRight (associator W X Y).hom Z ≫ (associator W (tensorObj X Y) Z).hom ≫
        whiskerLeft W (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom :=
  AddActionHom.ext fun s => by
    obtain ⟨t, z, rfl⟩ := Balanced.exists_mk s
    obtain ⟨u, y, rfl⟩ := Balanced.exists_mk t
    obtain ⟨w, x, rfl⟩ := Balanced.exists_mk u
    rfl

theorem triangle (X Y : ActSet G) :
    (associator X (unitObj G) Y).hom ≫ whiskerLeft X (leftUnitor Y).hom =
      whiskerRight (rightUnitor X).hom Y :=
  AddActionHom.ext fun s => by
    obtain ⟨t, y, rfl⟩ := Balanced.exists_mk s
    obtain ⟨x, a, rfl⟩ := Balanced.exists_mk t
    exact (Balanced.mk_vadd_left (unitObj.val a) x y).symm

/-- The monoidal category of the sets with an action of `G`: the tensor product is the balanced
product, with the maps `[x, y] ↦ [f x, g y]` on morphisms, the unit is `G` acting on itself by
translation, and the associativity and unit isomorphisms are `[[x, y], z] ↦ [x, [y, z]]`,
`[g, x] ↦ g +ᵥ x` and `[x, g] ↦ g +ᵥ x`. -/
instance ActSet.monoidalCategory : MonoidalCategory (ActSet G) where
  tensorObj := tensorObj
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorUnit := unitObj G
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y :=
    (congrArg₂ (· ≫ ·) (id_whiskerRight X Y) (whiskerLeft_id X Y)).trans (Category.comp_id _)
  tensorHom_comp_tensorHom := whisker_comp_whisker
  whiskerLeft_id := whiskerLeft_id
  id_whiskerRight := id_whiskerRight
  associator_naturality := associator_naturality
  leftUnitor_naturality := leftUnitor_naturality
  rightUnitor_naturality := rightUnitor_naturality
  pentagon := pentagon
  triangle := triangle

theorem braiding_naturality_right (X : ActSet G) {Y Z : ActSet G} (f : Y ⟶ Z) :
    whiskerLeft X f ≫ (braiding X Z).hom = (braiding X Y).hom ≫ whiskerRight f X :=
  AddActionHom.ext fun s => by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
    rfl

theorem braiding_naturality_left {X Y : ActSet G} (f : X ⟶ Y) (Z : ActSet G) :
    whiskerRight f Z ≫ (braiding Y Z).hom = (braiding X Z).hom ≫ whiskerLeft Z f :=
  AddActionHom.ext fun s => by
    obtain ⟨x, z, rfl⟩ := Balanced.exists_mk s
    rfl

theorem hexagon_forward (X Y Z : ActSet G) :
    (associator X Y Z).hom ≫ (braiding X (tensorObj Y Z)).hom ≫ (associator Y Z X).hom =
      whiskerRight (braiding X Y).hom Z ≫ (associator Y X Z).hom ≫
        whiskerLeft Y (braiding X Z).hom :=
  AddActionHom.ext fun s => by
    obtain ⟨t, z, rfl⟩ := Balanced.exists_mk s
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk t
    rfl

theorem hexagon_reverse (X Y Z : ActSet G) :
    (associator X Y Z).inv ≫ (braiding (tensorObj X Y) Z).hom ≫ (associator Z X Y).inv =
      whiskerLeft X (braiding Y Z).hom ≫ (associator X Z Y).inv ≫
        whiskerRight (braiding X Z).hom Y :=
  AddActionHom.ext fun s => by
    obtain ⟨x, t, rfl⟩ := Balanced.exists_mk s
    obtain ⟨y, z, rfl⟩ := Balanced.exists_mk t
    rfl

theorem braiding_symmetry (X Y : ActSet G) :
    (braiding X Y).hom ≫ (braiding Y X).hom = 𝟙 (tensorObj X Y) :=
  (braiding X Y).hom_inv_id

/-- The symmetric monoidal category of the sets with an action of `G`: the symmetry of the
balanced product is the exchange `[x, y] ↦ [y, x]`. -/
instance ActSet.symmetricCategory : SymmetricCategory (ActSet G) where
  braiding := braiding
  braiding_naturality_right := braiding_naturality_right
  braiding_naturality_left := braiding_naturality_left
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse
  symmetry := braiding_symmetry

/-! ### Torsors -/

variable (G) in
/-- The property of a set `X` with an action of `G` of being a *torsor*: the set is not empty,
and for any two points `x` and `y` of `X` there is exactly one element `g` of `G` with
`g +ᵥ x = y`.  So the action is free and transitive. -/
def torsors : ObjectProperty (ActSet G) := fun X =>
  Nonempty X ∧ ∀ x y : X, ∃! g : G, g +ᵥ x = y

theorem torsors_unitObj : torsors G (unitObj G) :=
  ⟨⟨unitObj.of 0⟩, fun x y => ⟨unitObj.val y - unitObj.val x,
    sub_add_cancel (unitObj.val y) (unitObj.val x), fun _ hg => eq_sub_of_add_eq hg⟩⟩

theorem torsors_tensorObj {X Y : ActSet G} (hX : torsors G X) (hY : torsors G Y) :
    torsors G (tensorObj X Y) := by
  obtain ⟨⟨x₀⟩, hX⟩ := hX
  obtain ⟨⟨y₀⟩, hY⟩ := hY
  choose dX hdX hdX' using hX
  choose dY hdY hdY' using hY
  replace hdX : ∀ x x' : X, dX x x' +ᵥ x = x' := hdX
  replace hdY : ∀ y y' : Y, dY y y' +ᵥ y = y' := hdY
  have keyX : ∀ (g : G) (x : X), dX x₀ (g +ᵥ x) = g + dX x₀ x := fun g x =>
    (hdX' x₀ (g +ᵥ x) (g + dX x₀ x) ((add_vadd g _ x₀).trans (congrArg (g +ᵥ ·) (hdX x₀ x)))).symm
  have keyY : ∀ (g : G) (y : Y), dY y₀ (g +ᵥ y) = g + dY y₀ y := fun g y =>
    (hdY' y₀ (g +ᵥ y) (g + dY y₀ y) ((add_vadd g _ y₀).trans (congrArg (g +ᵥ ·) (hdY y₀ y)))).symm
  have hφ : ∀ (g : G) (x : X) (y : Y), dX x₀ (g +ᵥ x) + dY y₀ y = dX x₀ x + dY y₀ (g +ᵥ y) :=
    fun g x y => by rw [keyX, keyY]; abel
  have move : ∀ (x x' : X) (y y' : Y),
      (dX x x' + dY y y') +ᵥ Balanced.mk (G := G) x y = Balanced.mk x' y' := fun x x' y y' => by
    rw [Balanced.vadd_mk, add_comm, add_vadd, Balanced.mk_vadd_left, hdX, hdY]
  refine ⟨⟨Balanced.mk x₀ y₀⟩, fun s t => ?_⟩
  obtain ⟨x, y, rfl⟩ := Balanced.exists_mk s
  obtain ⟨x', y', rfl⟩ := Balanced.exists_mk t
  refine ⟨dX x x' + dY y y', move x x' y y', fun g hg => ?_⟩
  have h := congrArg (Balanced.lift (fun x y => dX x₀ x + dY y₀ y) hφ)
    (hg.trans (move x x' y y').symm)
  change dX x₀ (g +ᵥ x) + dY y₀ y = dX x₀ ((dX x x' + dY y y') +ᵥ x) + dY y₀ y at h
  rw [keyX, keyX] at h
  exact add_right_cancel (add_right_cancel h)

/-- The torsors contain the unit of the balanced product and are closed under the balanced
product. -/
instance torsors_isMonoidal : (torsors G).IsMonoidal where
  prop_unit := torsors_unitObj
  prop_tensor _ _ h₁ h₂ := torsors_tensorObj h₁ h₂

end TorZ

/-- The symmetric monoidal category `Tor_ℤ` of `ℤ`-torsors, with all its structure.

The first component is the type of objects.  An object is a `ℤ`-torsor: a set with an action
`n +ᵥ x` of the additive group of integers which is not empty and in which for any two points
`x`, `y` there is exactly one integer `n` with `n +ᵥ x = y`.  The further components are:

* the category structure, in which a morphism is an equivariant map, a map `f` with
  `f (n +ᵥ x) = n +ᵥ f x`;
* the monoidal structure.  The tensor product of `X` and `Y` is the quotient of the product
  `X × Y` by the relation `(n +ᵥ x, y) ∼ (x, n +ᵥ y)`, on which an integer acts through the
  first factor, which is the same as through the second factor, and the tensor product of two
  morphisms is `[x, y] ↦ [f x, g y]`.  The unit is `ℤ` acting on itself by translation.  The
  associativity isomorphism is `[[x, y], z] ↦ [x, [y, z]]` and the unit isomorphisms are
  `[n, x] ↦ n +ᵥ x` and `[x, n] ↦ n +ᵥ x`;
* the symmetry, which is induced by the exchange `(x, y) ↦ (y, x)`.

See more: standard textbooks
Convention: a set is a type of the lowest universe and the action is written additively; the category is the whole tuple: its type of objects is `TorZ.1`, an object `X` has the set `X.obj.carrier`, and the category, monoidal and symmetric structures of `TorZ.1` are the further components. -/
def TorZ : (C : Type 1) × (_ : Category.{0} C) × (_ : MonoidalCategory C) × SymmetricCategory C :=
  ⟨(TorZ.torsors ℤ).FullSubcategory, ObjectProperty.FullSubcategory.category (TorZ.torsors ℤ),
    ObjectProperty.fullMonoidalSubcategory (TorZ.torsors ℤ),
    ObjectProperty.fullSymmetricSubcategory (TorZ.torsors ℤ)⟩

namespace TorZ

instance instCategory : Category TorZ.1 := TorZ.2.1

instance instMonoidalCategory : MonoidalCategory TorZ.1 := TorZ.2.2.1

instance instSymmetricCategory : SymmetricCategory TorZ.1 := TorZ.2.2.2

end TorZ
