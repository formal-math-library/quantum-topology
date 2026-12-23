/-
Graded scalars: a family of monoidal categories with candidate braidings and twists.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.Abel

/-!
# Graded scalars

For an additive monoid `G` and an additive commutative group `A`, the category
`GradedScalar G A` has the elements of `G` as objects, and a morphism `x ⟶ y` is an element of
`A`, which exists only when `x = y`.  Composition is addition in `A`.  It is a monoidal category:
the tensor product adds the degrees of objects and the values of morphisms.

When `G` is commutative, every function `c : G → G → A` gives a natural isomorphism
`x ⊗ y ≅ y ⊗ x`, and every function `θ : G → A` gives a natural automorphism of the identity
functor.  The equations of a braiding and of a twist for them are equations between the values:

* `GradedScalar.hexagon_forward_iff`: the first hexagon says that `c` is additive in its second
  variable;
* `GradedScalar.hexagon_reverse_iff`: the second hexagon says that `c` is additive in its first
  variable;
* `GradedScalar.balance_iff`: the balance equation says that
  `θ (x + y) = θ x + θ y + (c x y + c y x)`;
* `GradedScalar.twist_unit_iff`: the twist of the unit is the identity exactly when `θ 0 = 0`.

So functions on the integers separate the equations: `c x y = x * y` with `θ x = x ^ 2`
satisfies all four, with a twist which is not the identity; `c x y = 3 * x ^ 2 * y` with
`θ x = x ^ 3` satisfies all but the second hexagon; `c x y = x * y` with `θ = 0` satisfies all
but the balance equation.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- An object of the category of `A`-valued scalars graded by `G`: a degree in `G`. -/
structure GradedScalar (G : Type u) (A : Type v) : Type u where
  /-- The degree of the object. -/
  deg : G

namespace GradedScalar

variable {G : Type u} {A : Type v}

/-- A morphism of graded scalars is a value in `A` between objects of the same degree. -/
@[ext]
structure Hom (x y : GradedScalar G A) : Type v where
  /-- The value of the morphism. -/
  val : A
  /-- Morphisms exist only between objects of the same degree. -/
  deg_eq : x.deg = y.deg

variable [AddCommGroup A]

/-- The category of graded scalars: identities have the value `0` and composition adds values. -/
instance : Category.{v} (GradedScalar G A) where
  Hom := Hom
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.val + g.val, f.deg_eq.trans g.deg_eq⟩
  id_comp _ := Hom.ext (zero_add _)
  comp_id _ := Hom.ext (add_zero _)
  assoc _ _ _ := Hom.ext (add_assoc _ _ _)

/-- Two morphisms of graded scalars are equal when their values are. -/
theorem hom_ext_iff {x y : GradedScalar G A} {f g : x ⟶ y} : f = g ↔ f.val = g.val :=
  Hom.ext_iff

/-- The identity has value `0`. -/
@[simp]
theorem val_id (x : GradedScalar G A) : Hom.val (𝟙 x) = 0 := rfl

/-- Composition adds values. -/
@[simp]
theorem val_comp {x y z : GradedScalar G A} (f : x ⟶ y) (g : y ⟶ z) :
    Hom.val (f ≫ g) = f.val + g.val := rfl

/-- The isomorphism with a given value between two objects of the same degree. -/
@[simps]
def isoOfVal {x y : GradedScalar G A} (h : x.deg = y.deg) (a : A) : x ≅ y where
  hom := ⟨a, h⟩
  inv := ⟨-a, h.symm⟩
  hom_inv_id := Hom.ext (add_neg_cancel a)
  inv_hom_id := Hom.ext (neg_add_cancel a)

/-- The natural automorphism of the identity functor whose value at `x` is `θ x`. -/
def twistIso (θ : G → A) : 𝟭 (GradedScalar G A) ≅ 𝟭 (GradedScalar G A) :=
  NatIso.ofComponents (fun x => isoOfVal rfl (θ x.deg)) (by
    rintro ⟨x⟩ ⟨x'⟩ ⟨a, hx⟩
    obtain rfl : x = x' := hx
    exact Hom.ext (by simp; abel))

/-- The value of `twistIso θ` at `x` is `θ x`. -/
@[simp]
theorem val_twistIso_hom_app (θ : G → A) (x : GradedScalar G A) :
    ((twistIso θ).hom.app x).val = θ x.deg := rfl

/-- The value of the inverse of `twistIso θ` at `x` is `- θ x`. -/
@[simp]
theorem val_twistIso_inv_app (θ : G → A) (x : GradedScalar G A) :
    ((twistIso θ).inv.app x).val = - θ x.deg := rfl

/-- The component of `twistIso θ` at `x` is the identity exactly when `θ x = 0`. -/
theorem twistIso_hom_app_eq_id_iff (θ : G → A) (x : GradedScalar G A) :
    (twistIso θ).hom.app x = 𝟙 x ↔ θ x.deg = 0 :=
  hom_ext_iff

section Monoidal

variable [AddMonoid G]

/-- The tensor product of graded scalars: it adds the degrees of objects and the values of
morphisms, the unit has degree `0`, and the associator and the unitors have the value `0`. -/
instance : MonoidalCategoryStruct (GradedScalar G A) where
  tensorObj x y := ⟨x.deg + y.deg⟩
  whiskerLeft x _ _ f := ⟨f.val, congrArg (x.deg + ·) f.deg_eq⟩
  whiskerRight f y := ⟨f.val, congrArg (· + y.deg) f.deg_eq⟩
  tensorHom f g := ⟨f.val + g.val, congrArg₂ (· + ·) f.deg_eq g.deg_eq⟩
  tensorUnit := ⟨0⟩
  associator x y z := isoOfVal (add_assoc x.deg y.deg z.deg) 0
  leftUnitor x := isoOfVal (zero_add x.deg) 0
  rightUnitor x := isoOfVal (add_zero x.deg) 0

/-- The tensor product adds degrees. -/
@[simp]
theorem deg_tensorObj (x y : GradedScalar G A) : (x ⊗ y).deg = x.deg + y.deg := rfl

/-- The unit has degree `0`. -/
@[simp]
theorem deg_tensorUnit : (𝟙_ (GradedScalar G A)).deg = 0 := rfl

/-- Whiskering on the left keeps the value. -/
@[simp]
theorem val_whiskerLeft (x : GradedScalar G A) {y z : GradedScalar G A} (f : y ⟶ z) :
    (x ◁ f).val = f.val := rfl

/-- Whiskering on the right keeps the value. -/
@[simp]
theorem val_whiskerRight {x y : GradedScalar G A} (f : x ⟶ y) (z : GradedScalar G A) :
    (f ▷ z).val = f.val := rfl

/-- The tensor product of morphisms adds values. -/
@[simp]
theorem val_tensorHom {x x' y y' : GradedScalar G A} (f : x ⟶ x') (g : y ⟶ y') :
    (f ⊗ₘ g).val = f.val + g.val := rfl

/-- The associator has value `0`. -/
@[simp]
theorem val_associator_hom (x y z : GradedScalar G A) : (α_ x y z).hom.val = 0 := rfl

/-- The inverse of the associator has value `0`. -/
@[simp]
theorem val_associator_inv (x y z : GradedScalar G A) : (α_ x y z).inv.val = 0 := neg_zero

/-- The left unitor has value `0`. -/
@[simp]
theorem val_leftUnitor_hom (x : GradedScalar G A) : (λ_ x).hom.val = 0 := rfl

/-- The inverse of the left unitor has value `0`. -/
@[simp]
theorem val_leftUnitor_inv (x : GradedScalar G A) : (λ_ x).inv.val = 0 := neg_zero

/-- The right unitor has value `0`. -/
@[simp]
theorem val_rightUnitor_hom (x : GradedScalar G A) : (ρ_ x).hom.val = 0 := rfl

/-- The inverse of the right unitor has value `0`. -/
@[simp]
theorem val_rightUnitor_inv (x : GradedScalar G A) : (ρ_ x).inv.val = 0 := neg_zero

/-- The monoidal category of graded scalars. -/
instance : MonoidalCategory (GradedScalar G A) where
  tensorHom_def _ _ := Hom.ext rfl
  id_tensorHom_id _ _ := Hom.ext (add_zero _)
  tensorHom_comp_tensorHom _ _ _ _ := Hom.ext (by simp; abel)
  whiskerLeft_id _ _ := Hom.ext rfl
  id_whiskerRight _ _ := Hom.ext rfl
  associator_naturality _ _ _ := Hom.ext (by simp [add_assoc])
  leftUnitor_naturality _ := Hom.ext (by simp)
  rightUnitor_naturality _ := Hom.ext (by simp)
  pentagon _ _ _ _ := Hom.ext (by simp)
  triangle _ _ := Hom.ext (by simp)

/-- The twist `twistIso θ` of the unit is the identity when `θ 0 = 0`, and only then. -/
theorem twist_unit_iff (θ : G → A) :
    (twistIso θ).hom.app (𝟙_ (GradedScalar G A)) = 𝟙 _ ↔ θ 0 = 0 :=
  twistIso_hom_app_eq_id_iff θ _

end Monoidal

section Braided

variable [AddCommMonoid G]

/-- The natural isomorphism `x ⊗ y ≅ y ⊗ x` whose value at `(x, y)` is `c x y`. -/
def braidIso (c : G → G → A) :
    tensor (GradedScalar G A) ≅ Prod.swap _ _ ⋙ tensor (GradedScalar G A) :=
  NatIso.ofComponents (fun p => isoOfVal (add_comm p.1.deg p.2.deg) (c p.1.deg p.2.deg)) (by
    rintro ⟨⟨x⟩, ⟨y⟩⟩ ⟨⟨x'⟩, ⟨y'⟩⟩ ⟨⟨a, hx⟩, ⟨b, hy⟩⟩
    obtain rfl : x = x' := hx
    obtain rfl : y = y' := hy
    exact Hom.ext (by simp; abel))

/-- The value of `braidIso c` at `(x, y)` is `c x y`. -/
@[simp]
theorem val_braidIso_hom_app (c : G → G → A) (p : GradedScalar G A × GradedScalar G A) :
    ((braidIso c).hom.app p).val = c p.1.deg p.2.deg := rfl

/-- The value of the inverse of `braidIso c` at `(x, y)` is `- c x y`. -/
@[simp]
theorem val_braidIso_inv_app (c : G → G → A) (p : GradedScalar G A × GradedScalar G A) :
    ((braidIso c).inv.app p).val = - c p.1.deg p.2.deg := rfl

/-- The first hexagon equation for `braidIso c` says that `c` is additive in its second
variable. -/
theorem hexagon_forward_iff (c : G → G → A) :
    (∀ x y z : GradedScalar G A,
      (α_ x y z).hom ≫ (braidIso c).hom.app (x, y ⊗ z) ≫ (α_ y z x).hom =
        (braidIso c).hom.app (x, y) ▷ z ≫ (α_ y x z).hom ≫ y ◁ (braidIso c).hom.app (x, z)) ↔
      ∀ x y z : G, c x (y + z) = c x y + c x z := by
  simp only [hom_ext_iff]
  constructor
  · intro h x y z
    simpa using h ⟨x⟩ ⟨y⟩ ⟨z⟩
  · intro h x y z
    simpa using h x.deg y.deg z.deg

/-- The second hexagon equation for `braidIso c` says that `c` is additive in its first
variable. -/
theorem hexagon_reverse_iff (c : G → G → A) :
    (∀ x y z : GradedScalar G A,
      (α_ x y z).inv ≫ (braidIso c).hom.app (x ⊗ y, z) ≫ (α_ z x y).inv =
        x ◁ (braidIso c).hom.app (y, z) ≫ (α_ x z y).inv ≫ (braidIso c).hom.app (x, z) ▷ y) ↔
      ∀ x y z : G, c (x + y) z = c y z + c x z := by
  simp only [hom_ext_iff]
  constructor
  · intro h x y z
    simpa using h ⟨x⟩ ⟨y⟩ ⟨z⟩
  · intro h x y z
    simpa using h x.deg y.deg z.deg

/-- The balance equation for `braidIso c` and `twistIso θ` says that the twist of a sum is the
sum of the twists and of the two braidings. -/
theorem balance_iff (c : G → G → A) (θ : G → A) :
    (∀ x y : GradedScalar G A,
      (twistIso θ).hom.app (x ⊗ y) =
        ((twistIso θ).hom.app x ⊗ₘ (twistIso θ).hom.app y) ≫ (braidIso c).hom.app (x, y) ≫
          (braidIso c).hom.app (y, x)) ↔
      ∀ x y : G, θ (x + y) = θ x + θ y + (c x y + c y x) := by
  simp only [hom_ext_iff]
  constructor
  · intro h x y
    simpa using h ⟨x⟩ ⟨y⟩
  · intro h x y
    simpa using h x.deg y.deg

end Braided

end GradedScalar

end CategoryTheory
