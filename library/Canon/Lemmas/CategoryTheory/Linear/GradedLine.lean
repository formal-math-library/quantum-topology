/-
The linear braided monoidal category of graded lines with the braiding `q ^ (a * b)`.
-/
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Ring

/-!
# Graded lines

Let `k` be a commutative ring and `q` a unit of `k`. The `k`-linear category `GradedLine q` has
the integers as objects; the morphisms between two objects of the same degree are the scalars,
and only zero lies between objects of different degrees. The tensor product adds the degrees and
multiplies the scalars, with the scalar one as associator and unitors, and the braiding of the
lines of degrees `a` and `b` is the scalar `q ^ (a * b)`. The square of the braiding of the line
of degree one with itself is `q ^ 2`, so the braiding is not symmetric unless `q ^ 2 = 1`.

## Main definitions

* `CategoryTheory.Linear.GradedLine`: the category, with its linear, monoidal and braided
  structures; `CategoryTheory.Linear.GradedLine.scalar`: the scalar of a morphism.
* `CategoryTheory.Linear.GradedLine.twist`: the automorphism `q ^ (a * a)` of the identity
  functor.
-/

universe w

namespace CategoryTheory.Linear

open MonoidalCategory

/-- The scalars between the degrees `a` and `b`: all of `k` when `a = b`, zero otherwise. -/
def gradedLineHom (k : Type w) [CommRing k] (a b : ℤ) : Submodule k k where
  carrier := {c | a ≠ b → c = 0}
  add_mem' := fun {c d} hc hd h => by
    change c + d = 0
    rw [hc h, hd h, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun r c hc h => by
    change r • c = 0
    rw [hc h, smul_zero]

/-- The `k`-linear category of graded lines: an object is an integer, its degree; the morphisms
between two objects of the same degree are the scalars, and there is only the zero morphism
between objects of different degrees. The unit `q` gives the braiding `q ^ (a * b)`. -/
structure GradedLine {k : Type w} [CommRing k] (q : kˣ) : Type w where
  /-- The degree of the line. -/
  deg : ℤ

namespace GradedLine

variable {k : Type w} [CommRing k] {q : kˣ}

instance : Category.{w} (GradedLine q) where
  Hom a b := gradedLineHom k a.deg b.deg
  id a := ⟨1, fun h => absurd rfl h⟩
  comp {a b c} f g := ⟨f.1 * g.1, fun h => by
    by_cases hab : a.deg = b.deg
    · rw [g.2 (hab ▸ h), mul_zero]
    · rw [f.2 hab, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism of graded lines. -/
abbrev scalar {a b : GradedLine q} (f : a ⟶ b) : k := f.1

/-- Two morphisms of graded lines with the same scalar are equal. -/
theorem hom_ext {a b : GradedLine q} {f g : a ⟶ b} (h : scalar f = scalar g) : f = g :=
  Subtype.ext h

/-- A morphism between graded lines of different degrees is zero. -/
theorem scalar_eq_zero {a b : GradedLine q} (f : a ⟶ b) (h : a.deg ≠ b.deg) : scalar f = 0 :=
  f.2 h

/-- The scalar of the identity is one. -/
@[simp] theorem scalar_id (a : GradedLine q) : scalar (𝟙 a) = 1 := rfl

/-- The scalar of a composite is the product of the scalars. -/
@[simp] theorem scalar_comp {a b c : GradedLine q} (f : a ⟶ b) (g : b ⟶ c) :
    scalar (f ≫ g) = scalar f * scalar g := rfl

instance : Preadditive (GradedLine q) where
  homGroup a b := inferInstanceAs (AddCommGroup (gradedLineHom k a.deg b.deg))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

instance : Linear k (GradedLine q) where
  homModule a b := inferInstanceAs (Module k (gradedLineHom k a.deg b.deg))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

/-- The scalar of a sum is the sum of the scalars. -/
@[simp] theorem scalar_add {a b : GradedLine q} (f g : a ⟶ b) :
    scalar (f + g) = scalar f + scalar g := rfl

/-- The scalar of a multiple is the multiple of the scalar. -/
@[simp] theorem scalar_smul {a b : GradedLine q} (r : k) (f : a ⟶ b) :
    scalar (r • f) = r * scalar f := rfl

/-- The scalar of the zero morphism is zero. -/
@[simp] theorem scalar_zero (a b : GradedLine q) : scalar (0 : a ⟶ b) = 0 := rfl

/-- The isomorphism between two lines of the same degree given by a unit. -/
def isoOfUnit (u : kˣ) {a b : GradedLine q} (h : a.deg = b.deg) : a ≅ b where
  hom := ⟨(u : k), fun h' => absurd h h'⟩
  inv := ⟨((u⁻¹ : kˣ) : k), fun h' => absurd h.symm h'⟩
  hom_inv_id := Subtype.ext u.mul_inv
  inv_hom_id := Subtype.ext u.inv_mul

/-- The scalar of the isomorphism given by a unit is the unit. -/
@[simp] theorem scalar_isoOfUnit_hom (u : kˣ) {a b : GradedLine q} (h : a.deg = b.deg) :
    scalar (isoOfUnit u h).hom = u := rfl

/-- The scalar of the inverse of the isomorphism given by a unit is the inverse of the unit. -/
@[simp] theorem scalar_isoOfUnit_inv (u : kˣ) {a b : GradedLine q} (h : a.deg = b.deg) :
    scalar (isoOfUnit u h).inv = ((u⁻¹ : kˣ) : k) := rfl

/-- The tensor product of lines adds the degrees, and the tensor product of morphisms is the
multiplication of scalars; the associator and the unitors are the scalar one. -/
instance : MonoidalCategory (GradedLine q) where
  tensorObj a b := ⟨a.deg + b.deg⟩
  whiskerLeft a {b c} f := ⟨f.1, fun h => f.2 fun e => h (congrArg (a.deg + ·) e)⟩
  whiskerRight {a b} f c := ⟨f.1, fun h => f.2 fun e => h (congrArg (· + c.deg) e)⟩
  tensorHom {a b c d} f g := ⟨f.1 * g.1, fun h => by
    by_cases hab : a.deg = b.deg
    · rw [g.2 fun e => h (by change a.deg + c.deg = b.deg + d.deg; rw [hab, e]), mul_zero]
    · rw [f.2 hab, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator a b c := isoOfUnit 1 (add_assoc a.deg b.deg c.deg)
  leftUnitor a := isoOfUnit 1 (zero_add a.deg)
  rightUnitor a := isoOfUnit 1 (add_zero a.deg)
  tensorHom_def f g := Subtype.ext rfl
  id_tensorHom_id _ _ := Subtype.ext (mul_one (1 : k))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (mul_mul_mul_comm f₁.1 f₂.1 g₁.1 g₂.1)
  whiskerLeft_id _ _ := Subtype.ext rfl
  id_whiskerRight _ _ := Subtype.ext rfl
  associator_naturality f₁ f₂ f₃ := Subtype.ext
    (show ((f₁.1 * f₂.1) * f₃.1 * ((1 : kˣ) : k) : k) = ((1 : kˣ) : k) * (f₁.1 * (f₂.1 * f₃.1)) by
      rw [Units.val_one]; ring)
  leftUnitor_naturality f := Subtype.ext
    (show (f.1 * ((1 : kˣ) : k) : k) = ((1 : kˣ) : k) * f.1 by rw [Units.val_one]; ring)
  rightUnitor_naturality f := Subtype.ext
    (show (f.1 * ((1 : kˣ) : k) : k) = ((1 : kˣ) : k) * f.1 by rw [Units.val_one]; ring)
  pentagon _ _ _ _ := Subtype.ext
    (show (((1 : kˣ) : k) * (((1 : kˣ) : k) * ((1 : kˣ) : k)) : k) =
      ((1 : kˣ) : k) * ((1 : kˣ) : k) by rw [Units.val_one]; ring)
  triangle _ _ := Subtype.ext
    (show (((1 : kˣ) : k) * ((1 : kˣ) : k) : k) = ((1 : kˣ) : k) by rw [Units.val_one]; ring)

/-- The degree of a tensor product of graded lines is the sum of the degrees. -/
@[simp] theorem tensorObj_deg (a b : GradedLine q) : (a ⊗ b).deg = a.deg + b.deg := rfl

/-- The unit of the graded lines has degree zero. -/
@[simp] theorem tensorUnit_deg : (𝟙_ (GradedLine q)).deg = 0 := rfl

/-- The scalar of a tensor product of morphisms is the product of the scalars. -/
@[simp] theorem scalar_tensorHom {a b c d : GradedLine q} (f : a ⟶ b) (g : c ⟶ d) :
    scalar (f ⊗ₘ g) = scalar f * scalar g := rfl

/-- Tensoring a morphism with a line on the left keeps its scalar. -/
@[simp] theorem scalar_whiskerLeft (a : GradedLine q) {b c : GradedLine q} (f : b ⟶ c) :
    scalar (a ◁ f) = scalar f := rfl

/-- Tensoring a morphism with a line on the right keeps its scalar. -/
@[simp] theorem scalar_whiskerRight {a b : GradedLine q} (f : a ⟶ b) (c : GradedLine q) :
    scalar (f ▷ c) = scalar f := rfl

/-- The associator of the graded lines is the scalar one. -/
@[simp] theorem scalar_associator_hom (a b c : GradedLine q) : scalar (α_ a b c).hom = 1 :=
  Units.val_one

/-- The inverse of the associator of the graded lines is the scalar one. -/
@[simp] theorem scalar_associator_inv (a b c : GradedLine q) : scalar (α_ a b c).inv = 1 := by
  change (((1 : kˣ)⁻¹ : kˣ) : k) = 1
  rw [inv_one, Units.val_one]

/-- The left unitor of the graded lines is the scalar one. -/
@[simp] theorem scalar_leftUnitor_hom (a : GradedLine q) : scalar (λ_ a).hom = 1 :=
  Units.val_one

/-- The right unitor of the graded lines is the scalar one. -/
@[simp] theorem scalar_rightUnitor_hom (a : GradedLine q) : scalar (ρ_ a).hom = 1 :=
  Units.val_one

instance : MonoidalPreadditive (GradedLine q) where
  whiskerLeft_zero := Subtype.ext rfl
  zero_whiskerRight := Subtype.ext rfl
  whiskerLeft_add _ _ := Subtype.ext rfl
  add_whiskerRight _ _ := Subtype.ext rfl

instance : MonoidalLinear k (GradedLine q) where
  whiskerLeft_smul _ _ _ _ _ := Subtype.ext rfl
  smul_whiskerRight _ _ _ _ _ := Subtype.ext rfl

/-- A morphism of graded lines commutes with scalars that depend on the degree. -/
theorem scalar_mul_comm {a b : GradedLine q} (f : a ⟶ b) (φ : ℤ → k) :
    scalar f * φ b.deg = φ a.deg * scalar f := by
  by_cases h : a.deg = b.deg
  · rw [h, mul_comm]
  · rw [scalar_eq_zero f h, zero_mul, mul_zero]

/-- The braiding of the lines of degrees `a` and `b` is the scalar `q ^ (a * b)`. -/
instance : BraidedCategory (GradedLine q) where
  braiding a b := isoOfUnit (q ^ (a.deg * b.deg)) (add_comm a.deg b.deg)
  braiding_naturality_right a {b c} f := Subtype.ext
    (scalar_mul_comm f fun n => ((q ^ (a.deg * n) : kˣ) : k))
  braiding_naturality_left {a b} f c := Subtype.ext
    (scalar_mul_comm f fun n => ((q ^ (n * c.deg) : kˣ) : k))
  hexagon_forward a b c := Subtype.ext
    (show (((1 : kˣ) : k) * (((q ^ (a.deg * (b.deg + c.deg)) : kˣ) : k) * ((1 : kˣ) : k)) : k) =
      ((q ^ (a.deg * b.deg) : kˣ) : k) * (((1 : kˣ) : k) * ((q ^ (a.deg * c.deg) : kˣ) : k)) by
      rw [Units.val_one, mul_add, zpow_add, Units.val_mul]; ring)
  hexagon_reverse a b c := Subtype.ext
    (show ((((1 : kˣ)⁻¹ : kˣ) : k) * (((q ^ ((a.deg + b.deg) * c.deg) : kˣ) : k) *
        (((1 : kˣ)⁻¹ : kˣ) : k)) : k) =
      ((q ^ (b.deg * c.deg) : kˣ) : k) * ((((1 : kˣ)⁻¹ : kˣ) : k) *
        ((q ^ (a.deg * c.deg) : kˣ) : k)) by
      rw [inv_one, Units.val_one, add_mul, zpow_add, Units.val_mul]; ring)

/-- The braiding of the lines of degrees `a` and `b` is the scalar `q ^ (a * b)`. -/
@[simp] theorem scalar_braiding_hom (a b : GradedLine q) :
    scalar (β_ a b).hom = ((q ^ (a.deg * b.deg) : kˣ) : k) := rfl

/-- The inverse of the braiding of the lines of degrees `a` and `b` is the scalar
`q ^ (-(a * b))`. -/
@[simp] theorem scalar_braiding_inv (a b : GradedLine q) :
    scalar (β_ a b).inv = ((q ^ (-(a.deg * b.deg)) : kˣ) : k) := by
  change (((q ^ (a.deg * b.deg))⁻¹ : kˣ) : k) = _
  rw [zpow_neg]

/-- The square of the braiding of the line of degree one with itself is the identity only when
`q * q = 1`: otherwise the braiding is not symmetric. -/
theorem braiding_comp_braiding_eq_id_iff :
    (β_ (⟨1⟩ : GradedLine q) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : GradedLine q) ⟨1⟩).hom = 𝟙 _ ↔ q * q = 1 := by
  have e : scalar ((β_ (⟨1⟩ : GradedLine q) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : GradedLine q) ⟨1⟩).hom) =
      ((q * q : kˣ) : k) := by
    change ((q ^ ((1 : ℤ) * 1) : kˣ) : k) * ((q ^ ((1 : ℤ) * 1) : kˣ) : k) = _
    rw [mul_one, zpow_one, Units.val_mul]
  constructor
  · intro h
    rw [h] at e
    exact Units.ext e.symm
  · intro h
    refine hom_ext (e.trans ?_)
    rw [h]
    rfl

variable (q) in
/-- The twist of the graded lines: the automorphism of the identity functor whose value at the
line of degree `a` is the scalar `q ^ (a * a)`. -/
def twist : 𝟭 (GradedLine q) ≅ 𝟭 (GradedLine q) :=
  NatIso.ofComponents (fun a => isoOfUnit (q ^ (a.deg * a.deg)) rfl)
    (fun f => Subtype.ext (scalar_mul_comm f fun n => ((q ^ (n * n) : kˣ) : k)))

end GradedLine

end CategoryTheory.Linear
