/-
A bicategory with linear categories of 1-morphisms and a dagger, in which whiskering squares
scalars.
-/
import Canon.CategoryTheory.Dagger.Basic
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Tactic.NormNum

/-!
# A bicategory in which whiskering squares scalars

The bicategory `Squaring k` has one object.  Its 1-morphisms are the natural numbers, which compose
by addition; the 2-morphisms from `m` to `n` are the scalars when `m = n`, and only zero otherwise,
and they compose by multiplication.  Whiskering a 2-morphism with the 1-morphism `n` raises it to
the power `2 ^ n`, so whiskering with `1` squares it.

The categories of 1-morphisms are linear over `k`, the star of the scalars is a dagger on them which
is additive, conjugate-linear and compatible with whiskering, and the associativity and unit
2-morphisms are unitary.  But whiskering is not additive, so horizontal composition is not linear in
each variable: the laws which speak of the vertical composition alone do not make a `*`-bicategory.

## Main results

* `ComplementaryLemmas.Squaring k`: the bicategory.
* `ComplementaryLemmas.Squaring.dagger_whiskerLeft` and the lemmas after it: the laws of the dagger.
* `ComplementaryLemmas.Squaring.whiskerLeft_add_ne`: whiskering is not additive.
-/

open CategoryTheory Bicategory

universe u

namespace ComplementaryLemmas

/-- The type with the one object of the bicategory. -/
structure Squaring (k : Type u) where
  /-- The object. -/
  point : Unit

namespace Squaring

/-- The 1-morphisms: the natural numbers. -/
@[ext]
structure Degree (k : Type u) where
  /-- The number. -/
  degree : ℕ

variable {k : Type u} [Field k]

variable (k) in
/-- The 2-morphisms from `m` to `n`, as a subspace of the scalars. -/
def cells (m n : ℕ) : Submodule k k where
  carrier := {a | a ≠ 0 → m = n}
  zero_mem' h := (h rfl).elim
  add_mem' {a b} ha hb h := by
    by_cases h0 : a = 0
    · exact hb fun hb0 => h (by rw [h0, hb0, add_zero])
    · exact ha h0
  smul_mem' c a ha h := ha fun h0 => h (by rw [h0, smul_zero])

/-- The 1-morphisms form a category, with the scalars as arrows from a number to itself. -/
instance : Category (Degree k) where
  Hom m n := cells k m.degree n.degree
  id _ := ⟨1, fun _ => rfl⟩
  comp f g := ⟨f.1 * g.1, fun h => (f.2 (left_ne_zero_of_mul h)).trans
    (g.2 (right_ne_zero_of_mul h))⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- Two 2-morphisms with the same scalar are equal. -/
theorem hom_ext {m n : Degree k} {f g : m ⟶ n} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The scalar of a composite. -/
theorem comp_val {l m n : Degree k} (f : l ⟶ m) (g : m ⟶ n) : (f ≫ g).1 = f.1 * g.1 :=
  rfl

/-- The isomorphism with scalar `1` between equal numbers. -/
def isoOfEq {m n : Degree k} (h : m.degree = n.degree) : m ≅ n where
  hom := ⟨1, fun _ => h⟩
  inv := ⟨1, fun _ => h.symm⟩
  hom_inv_id := hom_ext (one_mul 1)
  inv_hom_id := hom_ext (one_mul 1)

/-- The 2-morphism `f` raised to the power `2 ^ e`, between the shifted numbers. -/
def power (e : ℕ) {m n m' n' : Degree k} (f : m ⟶ n)
    (h : m.degree = n.degree → m'.degree = n'.degree) : m' ⟶ n' :=
  ⟨f.1 ^ 2 ^ e, fun h0 => h (f.2 fun h1 => h0 (by
    rw [h1, zero_pow (pow_ne_zero e two_ne_zero)]))⟩

/-- The bicategory: whiskering with the number `n` raises scalars to the power `2 ^ n`. -/
instance : Bicategory (Squaring k) where
  Hom _ _ := Degree k
  id _ := ⟨0⟩
  comp m n := ⟨m.degree + n.degree⟩
  homCategory _ _ := inferInstance
  whiskerLeft m _ _ f := power m.degree f fun h => congrArg (m.degree + ·) h
  whiskerRight f n := power n.degree f fun h => congrArg (· + n.degree) h
  associator l m n := isoOfEq (add_assoc l.degree m.degree n.degree)
  leftUnitor m := isoOfEq (zero_add m.degree)
  rightUnitor m := isoOfEq (add_zero m.degree)
  whiskerLeft_id _ _ := hom_ext (one_pow _)
  whiskerLeft_comp _ _ _ _ f g := hom_ext (mul_pow f.1 g.1 _)
  id_whiskerLeft f := hom_ext (by
    change f.1 ^ 2 ^ 0 = 1 * (f.1 * 1)
    rw [pow_zero, pow_one, mul_one, one_mul])
  comp_whiskerLeft m n _ _ f := hom_ext (by
    change f.1 ^ 2 ^ (m.degree + n.degree) = 1 * ((f.1 ^ 2 ^ n.degree) ^ 2 ^ m.degree * 1)
    rw [mul_one, one_mul, ← pow_mul, pow_add, mul_comm])
  id_whiskerRight _ _ := hom_ext (one_pow _)
  comp_whiskerRight f g _ := hom_ext (mul_pow f.1 g.1 _)
  whiskerRight_id f := hom_ext (by
    change f.1 ^ 2 ^ 0 = 1 * (f.1 * 1)
    rw [pow_zero, pow_one, mul_one, one_mul])
  whiskerRight_comp f m n := hom_ext (by
    change f.1 ^ 2 ^ (m.degree + n.degree) = 1 * ((f.1 ^ 2 ^ m.degree) ^ 2 ^ n.degree * 1)
    rw [mul_one, one_mul, ← pow_mul, pow_add])
  whisker_assoc m _ _ f n := hom_ext (by
    change (f.1 ^ 2 ^ m.degree) ^ 2 ^ n.degree = 1 * ((f.1 ^ 2 ^ n.degree) ^ 2 ^ m.degree * 1)
    rw [mul_one, one_mul, ← pow_mul, ← pow_mul, mul_comm])
  whisker_exchange {_ _ _ f g h i} η θ := hom_ext (by
    change θ.1 ^ 2 ^ f.degree * η.1 ^ 2 ^ i.degree = η.1 ^ 2 ^ h.degree * θ.1 ^ 2 ^ g.degree
    by_cases h1 : η.1 = 0
    · rw [h1, zero_pow (pow_ne_zero _ two_ne_zero), zero_pow (pow_ne_zero _ two_ne_zero),
        mul_zero, zero_mul]
    by_cases h2 : θ.1 = 0
    · rw [h2, zero_pow (pow_ne_zero _ two_ne_zero), zero_pow (pow_ne_zero _ two_ne_zero),
        mul_zero, zero_mul]
    exact (mul_comm _ _).trans (congrArg₂ (fun m n => η.1 ^ 2 ^ m * θ.1 ^ 2 ^ n)
      (θ.2 h2).symm (η.2 h1)))
  pentagon _ _ _ _ := hom_ext (by
    change (1 : k) ^ _ * (1 * 1 ^ _) = 1 * 1
    simp only [one_pow, mul_one])
  triangle _ _ := hom_ext (by
    change (1 : k) * 1 ^ _ = 1 ^ _
    simp only [one_pow, mul_one])

/-- The categories of 1-morphisms are preadditive. -/
instance (a b : Squaring k) : Preadditive (a ⟶ b) where
  homGroup m n := inferInstanceAs (AddCommGroup (cells k m.degree n.degree))
  add_comp _ _ _ f f' g := hom_ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := hom_ext (mul_add f.1 g.1 g'.1)

/-- The categories of 1-morphisms are linear. -/
instance (a b : Squaring k) : Linear k (a ⟶ b) where
  homModule m n := inferInstanceAs (Module k (cells k m.degree n.degree))
  smul_comp _ _ _ r f g := hom_ext (mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := hom_ext (mul_left_comm f.1 r g.1)

section Dagger

variable [StarRing k] {a b c d : Squaring k}

/-- The dagger of a 2-morphism is the star of its scalar. -/
instance (a b : Squaring k) : DaggerCategory (a ⟶ b) where
  dagger f := ⟨star f.1, fun h => (f.2 (star_ne_zero.1 h)).symm⟩
  dagger_id _ := hom_ext (star_one k)
  dagger_comp f g := hom_ext (star_mul f.1 g.1)
  dagger_dagger f := hom_ext (star_star f.1)

/-- The dagger is additive. -/
theorem dagger_add {f g : a ⟶ b} (s t : f ⟶ g) : (s + t)† = s† + t† :=
  hom_ext (star_add s.1 t.1)

/-- The dagger is conjugate-linear. -/
theorem dagger_smul {f g : a ⟶ b} (r : k) (s : f ⟶ g) : (r • s)† = star r • s† :=
  hom_ext (star_mul' r s.1)

/-- The dagger is compatible with whiskering on the left. -/
theorem dagger_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (s : g ⟶ h) : (f ◁ s)† = f ◁ s† :=
  hom_ext (star_pow s.1 _)

/-- The dagger is compatible with whiskering on the right. -/
theorem dagger_whiskerRight {f g : a ⟶ b} (s : f ⟶ g) (h : b ⟶ c) : (s ▷ h)† = s† ▷ h :=
  hom_ext (star_pow s.1 _)

/-- A 2-morphism with scalar `1` is unitary. -/
theorem isUnitary_of_val_eq_one {f g : a ⟶ b} {s : f ⟶ g} (h : s.1 = 1) : IsUnitary s where
  hom_dagger_id := hom_ext (by
    change s.1 * star s.1 = 1
    rw [h, star_one, mul_one])
  dagger_hom_id := hom_ext (by
    change star s.1 * s.1 = 1
    rw [h, star_one, mul_one])

/-- The associativity 2-morphisms are unitary. -/
theorem isUnitary_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : IsUnitary (α_ f g h).hom :=
  isUnitary_of_val_eq_one rfl

/-- The left unit 2-morphisms are unitary. -/
theorem isUnitary_leftUnitor (f : a ⟶ b) : IsUnitary (λ_ f).hom :=
  isUnitary_of_val_eq_one rfl

/-- The right unit 2-morphisms are unitary. -/
theorem isUnitary_rightUnitor (f : a ⟶ b) : IsUnitary (ρ_ f).hom :=
  isUnitary_of_val_eq_one rfl

end Dagger

/-- The 1-morphism `1`, with which whiskering squares scalars. -/
def square (k : Type u) [Field k] : (⟨()⟩ : Squaring k) ⟶ ⟨()⟩ :=
  (⟨1⟩ : Degree k)

/-- Whiskering with the 1-morphism `1` is not additive: the double of the identity goes to four
times the identity. -/
theorem whiskerLeft_add_ne [CharZero k] :
    square k ◁ (𝟙 (square k) + 𝟙 (square k)) ≠
      square k ◁ 𝟙 (square k) + square k ◁ 𝟙 (square k) := by
  intro h
  have h1 : ((1 : k) + 1) ^ 2 ^ 1 = 1 ^ 2 ^ 1 + 1 ^ 2 ^ 1 := congrArg Subtype.val h
  norm_num at h1

end Squaring

end ComplementaryLemmas
