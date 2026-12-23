import Canon.Algebra.QuadraticForm.MulQuadraticForms
import Canon.Algebra.QuadraticForm.MetricGroup
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the group of quadratic forms

* The forms are the `ℤ`-quadratic maps of Mathlib, written multiplicatively, hence the forms of
  `QuadraticMap.ofMul`; they satisfy `q (a ^ n) = q a ^ (n ^ 2)`.
* The diagonal of a bicharacter is a form; on the group with two elements the form with value a
  square root of `-1` at the generator is not one of those.
* A function that is not even, one whose polar is not multiplicative, and one with `q 1 ≠ 1`
  are no forms.
-/

namespace MulQuadraticFormsSanity

section General

variable {A M : Type*} [CommGroup A] [CommGroup M]

/-- A function is a quadratic form exactly when it is a `ℤ`-quadratic map written
multiplicatively. -/
theorem mem_iff_exists_quadraticMap (q : A → M) :
    q ∈ mulQuadraticForms A M ↔
      ∃ Q : QuadraticMap ℤ (Additive A) (Additive M),
        ∀ a, Q (Additive.ofMul a) = Additive.ofMul (q a) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨QuadraticMap.ofMul (G := Additive A) (fun a => q a.toMul) (fun a => h1 a.toMul)
      (fun a b d => h2 a.toMul b.toMul d.toMul), fun _ => rfl⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨fun a => Additive.ofMul.injective ?_, fun a b d => Additive.ofMul.injective ?_⟩
    · rw [← hQ, ← hQ, ofMul_inv, QuadraticMap.map_neg]
    · have h := QuadraticMap.polar_add_left Q (Additive.ofMul a) (Additive.ofMul b)
        (Additive.ofMul d)
      simp only [QuadraticMap.polar, ← ofMul_mul, hQ, sub_sub] at h
      simpa only [ofMul_div, ofMul_mul] using h

/-- A quadratic form satisfies `q (a ^ n) = q a ^ (n * n)`. -/
theorem map_zpow {q : A → M} (hq : q ∈ mulQuadraticForms A M) (n : ℤ) (a : A) :
    q (a ^ n) = q a ^ (n * n) := by
  obtain ⟨Q, hQ⟩ := (mem_iff_exists_quadraticMap q).1 hq
  apply Additive.ofMul.injective
  rw [← hQ, ofMul_zpow, QuadraticMap.map_smul, hQ, ofMul_zpow]

/-- A quadratic form is trivial at the identity. -/
theorem map_one {q : A → M} (hq : q ∈ mulQuadraticForms A M) : q 1 = 1 := by
  simpa using map_zpow hq 0 1

/-- The diagonal of a bicharacter is a quadratic form. -/
theorem diag_mem (B : A →* A →* M) : (fun a => B a a) ∈ mulQuadraticForms A M := by
  refine ⟨fun a => ?_, fun a b d => ?_⟩
  · simp
  · simp only [_root_.map_mul, MonoidHom.mul_apply]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

/-- A homomorphism is a quadratic form exactly when its square is trivial. -/
theorem hom_mem_iff (χ : A →* M) :
    (χ : A → M) ∈ mulQuadraticForms A M ↔ ∀ a, χ a * χ a = 1 := by
  refine ⟨fun h a => ?_, fun h => ⟨fun a => ?_, fun a b d => ?_⟩⟩
  · have := h.1 a
    rw [map_inv, inv_eq_iff_mul_eq_one] at this
    exact this
  · rw [map_inv, inv_eq_iff_mul_eq_one, h a]
  · simp

end General

section Two

/-- The generator of the group with two elements. -/
def gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The square root `2` of `-1` in the units of `ZMod 5`. -/
def imag : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The form of the semion. -/
def semion (a : Multiplicative (ZMod 2)) : (ZMod 5)ˣ := if a = gen then imag else 1

/-- The form of the semion is a quadratic form. -/
theorem semion_mem : semion ∈ mulQuadraticForms (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨by decide, by decide⟩

/-- Every value whose fourth power is one occurs at the generator. -/
theorem exists_form_gen (u : (ZMod 5)ˣ) :
    (fun a : Multiplicative (ZMod 2) => if a = gen then u else 1) ∈
      mulQuadraticForms (Multiplicative (ZMod 2)) (ZMod 5)ˣ := by
  constructor <;> · revert u; decide

/-- The form of the semion is not the diagonal of a bicharacter. -/
theorem semion_ne_diag (B : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* (ZMod 5)ˣ) :
    semion ≠ fun a => B a a := by
  intro h
  have h1 : B gen gen * B gen gen = 1 := by
    rw [← MonoidHom.mul_apply, ← B.map_mul, show gen * gen = 1 from by decide, B.map_one,
      MonoidHom.one_apply]
  rw [← congrFun h gen] at h1
  revert h1
  decide

/-- A non-trivial character of the group with four elements that takes a primitive fourth root
of unity is not a quadratic form: it is not even. -/
theorem not_mem_of_not_even :
    (fun a : Multiplicative (ZMod 4) => imag ^ a.toAdd.val) ∉
      mulQuadraticForms (Multiplicative (ZMod 4)) (ZMod 5)ˣ := fun h => by
  have h1 := h.1 (Multiplicative.ofAdd 1)
  revert h1
  decide

/-- The pullback of the semion to an element of order four is no quadratic form, although it
is even: its polar is not multiplicative. -/
theorem not_mem_of_polar :
    (fun a : Multiplicative (ZMod 4) =>
      if a = Multiplicative.ofAdd 2 then imag else (1 : (ZMod 5)ˣ)) ∉
      mulQuadraticForms (Multiplicative (ZMod 4)) (ZMod 5)ˣ := fun h => by
  have h1 := h.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  revert h1
  decide

/-- A constant function other than one is no quadratic form. -/
theorem not_mem_const :
    (fun _ : Multiplicative (ZMod 2) => imag) ∉
      mulQuadraticForms (Multiplicative (ZMod 2)) (ZMod 5)ˣ := fun h => by
  have h1 := map_one h
  revert h1
  decide

end Two

end MulQuadraticFormsSanity
