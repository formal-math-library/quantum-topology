/-
Tests for braided monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `CategoryTheory.BraidedMonoidalCategory`

* The axioms: the braiding is natural in both variables and satisfies the hexagon identities
  (H1) and (H2); conversely a natural family of isomorphisms with (H1) and (H2) is a braiding,
  and the braidings correspond exactly to such families.
* Consequences: the Yang–Baxter equation, and the braiding with the unit object.
* An example: the integers as a monoidal category of degrees with nonzero rational scalars,
  braided by the bicharacter `(m, n) ↦ 2 ^ (m * n)`.  Its braiding is not a symmetry.
* Families that are not braidings: on the same category, no braiding has all its scalars equal
  to `2`, since (H1) fails.
* A monoidal category with no braiding: a non-commutative group as a discrete monoidal category.
-/

namespace CategoryTheory

universe v u

open MonoidalCategory BraidedCategory

/-! ### The axioms -/

section Axioms

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The braiding is natural in both variables. -/
theorem BraidedMonoidalCategory.naturality [BraidedMonoidalCategory C] {V V' W W' : C}
    (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ (β_ V' W').hom = (β_ V W).hom ≫ (g ⊗ₘ f) :=
  braiding_naturality f g

/-- The hexagon identity (H1): `c_{U, V ⊗ W}` is the composite of `a⁻¹_{U,V,W}`,
`c_{U,V} ⊗ id_W`, `a_{V,U,W}`, `id_V ⊗ c_{U,W}` and `a⁻¹_{V,W,U}`. -/
theorem BraidedMonoidalCategory.hexagon_one [BraidedMonoidalCategory C] (U V W : C) :
    (β_ U (V ⊗ W)).hom =
      (α_ U V W).inv ≫ (β_ U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ (β_ U W).hom ≫
        (α_ V W U).inv :=
  braiding_tensor_right_hom U V W

/-- The hexagon identity (H2): `c_{U ⊗ V, W}` is the composite of `a_{U,V,W}`,
`id_U ⊗ c_{V,W}`, `a⁻¹_{U,W,V}`, `c_{U,W} ⊗ id_V` and `a_{W,U,V}`. -/
theorem BraidedMonoidalCategory.hexagon_two [BraidedMonoidalCategory C] (U V W : C) :
    (β_ (U ⊗ V) W).hom =
      (α_ U V W).hom ≫ U ◁ (β_ V W).hom ≫ (α_ U W V).inv ≫ (β_ U W).hom ▷ V ≫
        (α_ W U V).hom :=
  braiding_tensor_left_hom U V W

/-- The families of isomorphisms `c_{V,W} : V ⊗ W ≅ W ⊗ V` that are natural in both variables
and satisfy the hexagon identities (H1) and (H2). -/
def IsHexagonFamily (c : ∀ V W : C, V ⊗ W ≅ W ⊗ V) : Prop :=
  (∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'),
      (f ⊗ₘ g) ≫ (c V' W').hom = (c V W).hom ≫ (g ⊗ₘ f)) ∧
    (∀ U V W : C, (c U (V ⊗ W)).hom =
      (α_ U V W).inv ≫ (c U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ (c U W).hom ≫
        (α_ V W U).inv) ∧
    ∀ U V W : C, (c (U ⊗ V) W).hom =
      (α_ U V W).hom ≫ U ◁ (c V W).hom ≫ (α_ U W V).inv ≫ (c U W).hom ▷ V ≫
        (α_ W U V).hom

/-- A braided monoidal category is exactly a monoidal category with a family of isomorphisms
`c_{V,W} : V ⊗ W ≅ W ⊗ V`, natural in both variables, that satisfies (H1) and (H2). -/
def BraidedMonoidalCategory.equivHexagonFamily :
    BraidedMonoidalCategory C ≃ { c : ∀ V W : C, V ⊗ W ≅ W ⊗ V // IsHexagonFamily C c } where
  toFun b :=
    ⟨b.braiding, fun f g => braiding_naturality f g, fun U V W => braiding_tensor_right_hom U V W,
      fun U V W => braiding_tensor_left_hom U V W⟩
  invFun c :=
    { braiding := c.1
      braiding_naturality_right := fun X {Y Z} f => by
        have h := c.2.1 (𝟙 X) f
        simpa using h
      braiding_naturality_left := fun {X Y} f Z => by
        have h := c.2.1 f (𝟙 Z)
        simpa using h
      hexagon_forward := fun X Y Z => by
        rw [c.2.2.1 X Y Z]
        simp
      hexagon_reverse := fun X Y Z => by
        rw [c.2.2.2 X Y Z]
        simp }
  left_inv b := by
    cases b
    rfl
  right_inv c := rfl

/-- The braiding of the braided monoidal category built from a family is that family. -/
theorem BraidedMonoidalCategory.equivHexagonFamily_symm_braiding
    (c : { c : ∀ V W : C, V ⊗ W ≅ W ⊗ V // IsHexagonFamily C c }) (V W : C) :
    ((BraidedMonoidalCategory.equivHexagonFamily C).symm c).braiding V W = c.1 V W :=
  rfl

/-- The Yang–Baxter equation holds in every braided monoidal category. -/
theorem BraidedMonoidalCategory.yang_baxter [BraidedMonoidalCategory C] (X Y Z : C) :
    (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫
        (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
        Z ◁ (β_ X Y).hom :=
  BraidedCategory.yang_baxter X Y Z

/-- The braiding with the unit object is given by the unit constraints. -/
theorem BraidedMonoidalCategory.braiding_unit [BraidedMonoidalCategory C] (X : C) :
    (β_ X (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  rw [← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Axioms

/-! ### An example: degrees with the bicharacter `2 ^ (m * n)` -/

/-- Objects of the test category: integers, thought of as degrees. -/
structure Deg where
  /-- The degree. -/
  deg : ℤ

/-- A morphism of the test category: it exists only between objects of equal degree, and then it
is a nonzero rational number. -/
@[ext]
structure Deg.Hom (a b : Deg) where
  /-- Source and target have the same degree. -/
  eq : a.deg = b.deg
  /-- The scalar. -/
  scalar : ℚˣ

/-- The test category: composition multiplies the scalars. -/
instance Deg.category : Category Deg where
  Hom := Deg.Hom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.scalar * g.scalar⟩
  id_comp _ := Deg.Hom.ext (one_mul _)
  comp_id _ := Deg.Hom.ext (mul_one _)
  assoc _ _ _ := Deg.Hom.ext (mul_assoc _ _ _)

theorem Deg.hom_ext {a b : Deg} (f g : a ⟶ b) (h : Deg.Hom.scalar f = Deg.Hom.scalar g) :
    f = g :=
  Deg.Hom.ext h

/-- An isomorphism of the test category from an equality of degrees and a scalar. -/
def Deg.mkIso {a b : Deg} (h : a.deg = b.deg) (q : ℚˣ) : a ≅ b where
  hom := ⟨h, q⟩
  inv := ⟨h.symm, q⁻¹⟩
  hom_inv_id := Deg.hom_ext _ _ (mul_inv_cancel q)
  inv_hom_id := Deg.hom_ext _ _ (inv_mul_cancel q)

/-- The test category is monoidal: degrees add, scalars multiply, and the associativity and unit
constraints have scalar `1`. -/
instance Deg.monoidalCategory : MonoidalCategory Deg where
  tensorObj a b := ⟨a.deg + b.deg⟩
  whiskerLeft a _ _ f := ⟨congrArg (a.deg + ·) f.eq, f.scalar⟩
  whiskerRight f c := ⟨congrArg (· + c.deg) f.eq, f.scalar⟩
  tensorHom f g := ⟨congrArg₂ (· + ·) f.eq g.eq, f.scalar * g.scalar⟩
  tensorUnit := ⟨0⟩
  associator a b c := Deg.mkIso (add_assoc _ _ _) 1
  leftUnitor a := Deg.mkIso (zero_add _) 1
  rightUnitor a := Deg.mkIso (add_zero _) 1
  tensorHom_def f g := Deg.hom_ext _ _ rfl
  id_tensorHom_id a b := Deg.hom_ext _ _ (mul_one _)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Deg.hom_ext _ _ (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id a b := Deg.hom_ext _ _ rfl
  id_whiskerRight a b := Deg.hom_ext _ _ rfl
  associator_naturality f₁ f₂ f₃ := Deg.hom_ext _ _ (by
    change f₁.scalar * f₂.scalar * f₃.scalar * 1 = 1 * (f₁.scalar * (f₂.scalar * f₃.scalar))
    rw [mul_one, one_mul, mul_assoc])
  leftUnitor_naturality f := Deg.hom_ext _ _ (by
    change f.scalar * 1 = 1 * f.scalar
    rw [mul_one, one_mul])
  rightUnitor_naturality f := Deg.hom_ext _ _ (by
    change f.scalar * 1 = 1 * f.scalar
    rw [mul_one, one_mul])
  pentagon a b c d := Deg.hom_ext _ _ (by
    change (1 : ℚˣ) * (1 * 1) = 1 * 1
    rw [mul_one, mul_one])
  triangle a b := Deg.hom_ext _ _ (by
    change (1 : ℚˣ) * 1 = 1
    rw [mul_one])

/-- The bicharacter `(m, n) ↦ 2 ^ (m * n)` of the integers, on objects of the test category. -/
def Deg.chi (a b : Deg) : ℚˣ :=
  Units.mk0 2 two_ne_zero ^ (a.deg * b.deg)

/-- The test category is braided: the braiding of the objects of degrees `m` and `n` is the
scalar `2 ^ (m * n)`. -/
@[instance_reducible]
def Deg.braided : BraidedMonoidalCategory Deg where
  braiding a b := Deg.mkIso (add_comm _ _) (Deg.chi a b)
  braiding_naturality_right a b c f := Deg.hom_ext _ _ (by
    change f.scalar * Deg.chi a c = Deg.chi a b * f.scalar
    rw [mul_comm, Deg.chi, Deg.chi, f.eq])
  braiding_naturality_left f c := Deg.hom_ext _ _ (by
    rename_i a b
    change f.scalar * Deg.chi b c = Deg.chi a c * f.scalar
    rw [mul_comm, Deg.chi, Deg.chi, f.eq])
  hexagon_forward a b c := Deg.hom_ext _ _ (by
    change 1 * (Deg.chi a (b ⊗ c) * 1) = Deg.chi a b * (1 * Deg.chi a c)
    simp only [one_mul, mul_one, Deg.chi]
    change Units.mk0 (2 : ℚ) two_ne_zero ^ (a.deg * (b.deg + c.deg)) = _
    rw [mul_add, zpow_add])
  hexagon_reverse a b c := Deg.hom_ext _ _ (by
    change 1⁻¹ * (Deg.chi (a ⊗ b) c * 1⁻¹) = Deg.chi b c * (1⁻¹ * Deg.chi a c)
    simp only [inv_one, one_mul, mul_one, Deg.chi]
    change Units.mk0 (2 : ℚ) two_ne_zero ^ ((a.deg + b.deg) * c.deg) = _
    rw [add_mul, zpow_add, mul_comm])

/-- The braiding of the example on the objects of degrees `m` and `n` is the scalar
`2 ^ (m * n)`. -/
theorem Deg.braided_braiding_scalar (m n : ℤ) :
    ((Deg.braided.braiding ⟨m⟩ ⟨n⟩).hom.scalar : ℚ) = 2 ^ (m * n) := by
  change ((Units.mk0 (2 : ℚ) two_ne_zero ^ (m * n) : ℚˣ) : ℚ) = 2 ^ (m * n)
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The braiding of the example is not a symmetry: on the object of degree `1` the double
braiding is the scalar `4`. -/
theorem Deg.braided_double_braiding_scalar :
    (((Deg.braided.braiding ⟨1⟩ ⟨1⟩).hom ≫ (Deg.braided.braiding ⟨1⟩ ⟨1⟩).hom).scalar : ℚ) =
      4 := by
  change ((Units.mk0 (2 : ℚ) two_ne_zero ^ ((1 : ℤ) * 1) *
    Units.mk0 (2 : ℚ) two_ne_zero ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ) = 4
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  norm_num

/-- Some braided monoidal category is not symmetric: a braiding need not be its own inverse. -/
theorem BraidedMonoidalCategory.exists_double_braiding_ne_id :
    ∃ (b : BraidedMonoidalCategory Deg) (x : Deg),
      (b.braiding x x).hom ≫ (b.braiding x x).hom ≠ 𝟙 (x ⊗ x) := by
  refine ⟨Deg.braided, ⟨1⟩, fun h => ?_⟩
  have h4 := Deg.braided_double_braiding_scalar
  rw [h] at h4
  change ((1 : ℚˣ) : ℚ) = 4 at h4
  norm_num at h4

/-- The hexagon identities exclude some natural families: no braiding of the example category
has all its scalars equal to `2`. -/
theorem Deg.not_braiding_scalar_eq_two (b : BraidedMonoidalCategory Deg) :
    ¬ ∀ x y : Deg, ((b.braiding x y).hom.scalar : ℚ) = 2 := by
  intro h
  have h1 := congrArg (fun f => (Deg.Hom.scalar f : ℚ))
    (BraidedMonoidalCategory.hexagon_one Deg (⟨0⟩ : Deg) (⟨0⟩ : Deg) (⟨0⟩ : Deg))
  change ((b.braiding ⟨0⟩ (⟨0⟩ ⊗ ⟨0⟩)).hom.scalar : ℚ) =
    ((1⁻¹ * ((b.braiding ⟨0⟩ ⟨0⟩).hom.scalar * (1 * ((b.braiding ⟨0⟩ ⟨0⟩).hom.scalar * 1⁻¹))) :
      ℚˣ) : ℚ) at h1
  rw [h] at h1
  simp only [inv_one, one_mul, mul_one, Units.val_mul] at h1
  rw [h] at h1
  norm_num at h1

/-! ### A monoidal category with no braiding -/

/-- The symmetric group on three letters, as a discrete monoidal category, has no braiding:
the transpositions `(0 1)` and `(1 2)` do not commute. -/
theorem BraidedMonoidalCategory.isEmpty_discrete_perm :
    IsEmpty (BraidedMonoidalCategory (Discrete (Equiv.Perm (Fin 3)))) := by
  refine ⟨fun b => ?_⟩
  have h := Discrete.eq_of_hom
    (b.braiding (Discrete.mk (Equiv.swap 0 1)) (Discrete.mk (Equiv.swap 1 2))).hom
  change (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 at h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert h0
  decide

end CategoryTheory
